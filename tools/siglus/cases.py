"""Run planner inputs across shared, independently executed histories."""

import argparse
from contextlib import closing
import csv
from dataclasses import asdict
from itertools import combinations, permutations, islice
import json
from pathlib import Path
import subprocess
import sys
import time

from explore import Frontier, inspection, log, options, positive, signature
from journal import Journal, Session
from probe import HERE, Play, SessionError, check_assets, instruction_range
from walk import Run, campaign, match, plans, prepare


def catalog():
    return json.loads(subprocess.check_output(["node", HERE/"guide.ts", "--catalog"],
                                               cwd=HERE.parents[1]))


def generate(targets, baseline, lengths=None):
    """Find a playable input recipe, without assuming any actual outcome."""
    found, errors, statuses = {}, {}, {}
    for n in range(len(baseline)+1) if lengths is None else lengths:
        selected = [t for t in targets if lengths is not None or t["id"] not in found]
        if not selected:
            break
        courses = [baseline[:n]+[Run(t["id"], 3 if t["after"] else 1)] for t in selected]
        for t, runs, item in zip(selected, courses, plans(courses), strict=True):
            name = t["id"] if lengths is None else f"{n}/{t['id']}"
            if "error" in item:
                errors[name] = item["error"]
            else:
                found[name] = prepare(runs, item)
                statuses[name] = item["statuses"]
                errors.pop(name, None)
    return found, errors, statuses


def orders(base, count):
    """Enumerate ordered opening runs, or every single same-entry exchange."""
    if count is not None:
        first = [i for i, run in enumerate(base) if run.title == base[0].title]
        if not 1 <= count <= len(first):
            raise SessionError("Order length exceeds the number of opening routes")
        for indices in permutations(first, count):
            yield "order/"+"-".join(str(n+1) for n in indices), [base[i] for i in indices]
    else:
        for a, b in combinations(range(len(base)), 2):
            if base[a].title != base[b].title:
                continue
            other = base.copy()
            other[a], other[b] = other[b], other[a]
            yield f"exchange/{a+1}-{b+1}", other


def order_cases(base, count, window=None, *, fixed=False):
    """Replan the requested order or hold the baseline's player actions fixed."""
    if fixed:
        base = prepare(base, plans([base])[0])
    sequences = orders(base, count)
    if window:
        sequences = islice(sequences, *window)
    if fixed:
        return {"fixed/"+key: runs for key, runs in sequences}, {}, {}
    return request(sequences)


def request(sequences, batch_size=32):
    """Keep each planner invocation bounded even for long campaigns."""
    found, errors, statuses = {}, {}, {}
    it = iter(sequences)
    while batch := list(islice(it, batch_size)):
        for (name, runs), item in zip(batch, plans([runs for _, runs in batch]), strict=True):
            if "error" in item:
                errors[name] = item["error"]
            else:
                found[name] = prepare(runs, item)
                statuses[name] = item["statuses"]
    return found, errors, statuses


def requested_choices(path, include_clicked=False):
    with path.open(encoding="utf-8-sig", newline="") as file:
        answered = {}
        for row in csv.DictReader(file):
            choice = row["choice"]
            answered[choice] = answered.get(choice, False) or int(row["clicks"])>0
    return [k for k, tried in answered.items() if include_clicked or not tried]


def choice_cases(ids, base, lengths):
    """Request a typeable guide action. An equivalent pick is insufficient."""
    found, errors, statuses = {}, {}, {}
    for n in lengths:
        prefix = base[:n]
        data = dict(prefix=[r.name for r in prefix], ids=ids)
        response = json.loads(subprocess.check_output(["node", HERE/"guide.ts", "--choices"],
                              cwd=HERE.parents[1], input=json.dumps(data).encode()))
        before = prepare(prefix, dict(actions=response["initial"]))
        for choice, item in zip(ids, response["results"], strict=True):
            name = f"pick/{n}/{choice}"
            if item["choice"]!=choice:
                raise SessionError("Wrong request order from the planner")
            if "error" in item:
                errors[name] = item
                continue
            if not any(a["choice"]==choice for a in item["actions"]):
                raise SessionError(f"Requested choice missing from {name}")
            found[name] = [*before, Play(item["name"], item["actions"], 3 if item["after"] else 1)]
            statuses[name] = item["statuses"]
    return found, errors, statuses


def build_cases(args):
    base = campaign(args.baseline)
    statuses = {}
    if args.choices:
        ids = requested_choices(args.choices, args.include_clicked)
        if args.window:
            ids = ids[slice(*args.window)]
        courses, errors, statuses = choice_cases(ids, base, args.prefix or [0])
    elif args.orders or args.exchanges:
        courses, errors, statuses = order_cases(base, args.orders, args.window, fixed=args.fixed_inputs)
    elif args.only:
        courses, errors = {}, {}
    else:
        courses, errors, statuses = generate(catalog()["scenes" if args.scenes else "targets"], base, args.prefix)
    for file in args.campaign:
        runs = campaign(file)
        name = file.stem
        if name in courses:
            raise SessionError(f"Duplicate case name {name}")
        item = plans([runs])[0]
        if "error" in item:
            errors[name] = item["error"]
        else:
            courses[name] = prepare(runs, item)
            statuses[name] = item["statuses"]
    if not courses and not errors:
        raise SessionError("No test cases")
    with args.output.open("x", encoding="utf-8") as sink:
        payload = dict(cases=courses, unavailable=errors)
        if statuses:
            payload["plannerStatuses"] = statuses
        json.dump(payload, sink, ensure_ascii=False,
                  default=asdict, separators=(",", ":"))
    log(event="plans", ready=len(courses), unavailable=len(errors), file=str(args.output))


def load_cases(file):
    raw = json.loads(file.read_text(encoding="utf-8"))
    return decode_cases(raw), raw["unavailable"]


def decode_cases(raw):
    return {name: [Play(**route) for route in runs] for name, runs in raw["cases"].items()}


def instructions(plays):
    for run, play in enumerate(plays, 1):
        for step, action in enumerate([play.title, *play.actions]):
            yield run, step, action


def resolve(lookup, plays, *, matcher=match):
    """Follow strictly matched button receipts as far as the journal goes."""
    path = b""
    for item in instructions(plays):
        stop = lookup(path)
        if stop is None:
            return path, "pending", item
        try:
            action = matcher(stop, *item[1:])
        except SessionError as error:
            return path, "mismatch", (*item, str(error))
        path += bytes([action])
    return path, "pending" if lookup(path) is None else "consumed", None


def play_many(session, cases, slots, notify=log, *, frontier=None, matcher=match):
    """Fork only at *actual* different buttons. Never supply an expected state."""
    programs = {key: list(instructions(plays)) for key, plays in cases.items()}
    base = len(session.path)
    if frontier is not None:
        frontier.add(session.path, session.current["stop"])

    def visit(keys, room):
        while keys:
            depth = len(session.path)-base
            stop = session.current["stop"]
            groups = {}
            for key in keys:
                actions = programs[key]
                if len(actions) == depth:
                    notify(event="consumed", case=key, path=session.path.hex(), frame=session.current["end"],
                           kind=stop["kind"])
                    continue
                item = actions[depth]
                try:
                    action = matcher(stop, *item[1:])
                except SessionError as error:
                    notify(event="mismatch", case=key, run=item[0], step=item[1], button=item[2],
                           path=session.path.hex(), stop=stop, message=str(error))
                    continue
                groups.setdefault(action, []).append(key)
            if not groups:
                return
            if frontier is not None and stop["kind"]=="menu":
                # A discovery fork ends after one real click. No extra
                # answer can complete, repair or extend a planner case.
                lineup = signature(stop)
                for action in options(stop):
                    if (lineup, action) not in frontier.tried:
                        groups.setdefault(action, [])
            # A group containing more plans can reuse the parent's
            # slot after all smaller siblings have finished.
            paths = sorted(groups.items(), key=lambda row: len(row[1]))
            if len(paths)>1 and not room:
                # A single remaining plan can still encounter a new
                # lineup. Return via the nearest retained ancestor rather
                # than allocating another checkpoint for the extra clicks.
                prefix = session.path
                for action, subset in paths[:-1]:
                    if subset:
                        raise SessionError("Multiple plans without a checkpoint slot")
                    advance(action)
                    notify(event="discovery", path=session.path.hex(), frame=session.current["end"],
                           kind=session.current["stop"]["kind"])
                    session.checkpoint("restore")
                    for step in prefix[len(session.path):]:
                        advance(step)
            elif len(paths) > 1:
                session.checkpoint("save")
                for i, (action, subset) in enumerate(paths[:-1]):
                    if i:
                        session.checkpoint("restore")
                    advance(action)
                    if not subset:
                        notify(event="discovery", path=session.path.hex(), frame=session.current["end"],
                               kind=session.current["stop"]["kind"])
                    elif room > 1:
                        visit(subset, room-1)
                    else:
                        # No spare snapshots. Replay each suffix in turn.
                        for k, name in enumerate(subset):
                            if k:
                                session.checkpoint("restore")
                                advance(action)
                            visit([name], 0)
                session.checkpoint("restore")
                session.checkpoint("drop")
            action, keys = paths[-1]
            advance(action)

    def advance(action):
        try:
            info = session.advance(action)
        except SessionError as error:
            error.details.update(prefix=session.path.hex(), button=action)
            raise
        if frontier is not None:
            frontier.add(session.path, info["stop"])
        if len(session.path)%20 == 0 or info["stop"]["kind"] == "title":
            notify(event="progress", inputs=len(session.path), frame=info["end"],
                   kind=info["stop"]["kind"], new=session.created,
                   seconds=round(time.monotonic()-session.started, 2))

    visit(list(programs), slots)


def execute(args):
    cases, errors = load_cases(args.cases)
    if args.case:
        cases = {name: cases[name] for name in args.case}
    check_assets(args.game.resolve())
    with closing(Journal(args.journal, readonly=args.native_only)) as journal:
        if not args.replay and not args.native_only:
            stops = {}
            def lookup(path):
                if path not in stops:
                    info = journal.lookup(path)
                    stops[path] = info and info["stop"]
                return stops[path]
            cases = {key: plays for key, plays in cases.items() if resolve(lookup, plays)[1]=="pending"}
        log(event="scheduled", cases=len(cases), unavailable=len(errors))
        if not cases:
            return
        frontier = Frontier().load(journal) if args.discover else None
        with Session(args.game, journal, checkpoints=True, inspection=inspection(args.instructions)) as session:
            play_many(session, cases, args.slots, frontier=frontier)
        log(event="finish", cases=len(cases), frames=session.frames, fetches=session.fetches,
            new=session.created, seconds=round(time.monotonic()-session.started, 2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(required=True)
    plan = sub.add_parser("prepare", help="Write a local player input file")
    plan.add_argument("output", type=Path)
    plan.add_argument("--baseline", type=Path, default=HERE/"true-end.args")
    plan.add_argument("--prefix", type=int, action="append",
                      help="Test each target after exactly this many baseline runs")
    plan.add_argument("--campaign", type=Path, action="append", default=[])
    group = plan.add_mutually_exclusive_group()
    group.add_argument("--only", action="store_true", help="Only the named campaigns")
    group.add_argument("--scenes", action="store_true", help="Use the planner's extra direct scene requests")
    group.add_argument("--choices", type=Path, help="Request uncovered choice IDs from guide-choices.csv")
    plan.add_argument("--include-clicked", action="store_true",
                      help="Request each distinct choice ID even when independently exercised earlier")
    group.add_argument("--orders", type=positive, help="All ordered sequences of N distinct opening routes")
    group.add_argument("--exchanges", action="store_true", help="Exchange each pair using the same title entry")
    plan.add_argument("--fixed-inputs", action="store_true",
                      help="Reorder the baseline's existing actions and assertions without replanning")
    plan.add_argument("--window", type=int, nargs=2, metavar=("START", "STOP"),
                      help="Prepare only the half-open index range of the order or choice enumeration")
    plan.set_defaults(command=build_cases)
    run = sub.add_parser("run", help="Fill missing paired evidence. Use outcomes.py for assertions")
    run.add_argument("game", type=Path)
    run.add_argument("journal", type=Path)
    run.add_argument("cases", type=Path)
    run.add_argument("--case", action="append")
    run.add_argument("--slots", type=positive, default=4)
    run.add_argument("--native-only", action="store_true")
    run.add_argument("--instructions", type=instruction_range, metavar="SCENE:FROM-TO|banks",
                     help="Compare fetches in a line range or direct integer bank accesses with exact input histories")
    run.add_argument("--discover", action="store_true", help="Fork untried menu answers outside the planner runs")
    run.add_argument("--replay", action="store_true", help="Also replay already recorded inputs")
    run.set_defaults(command=execute)
    args = parser.parse_args()
    if args.command == build_cases and args.include_clicked and not args.choices:
        parser.error("--include-clicked requires --choices")
    if args.command == build_cases and args.fixed_inputs and not (args.orders or args.exchanges):
        parser.error("Fixed inputs require --orders or --exchanges")
    if args.command == execute and args.native_only and args.discover:
        parser.error("Discovery requires original execution")
    if args.command == execute and args.native_only and args.instructions:
        parser.error("Instruction tracing requires original execution")
    if args.command == build_cases and args.window:
        if not (args.orders or args.exchanges or args.choices):
            parser.error("Window selection requires --orders, --exchanges or --choices")
        if not 0 <= args.window[0] < args.window[1]:
            parser.error("Invalid zero-based request window")
    if args.command == build_cases and args.prefix and (args.orders or args.exchanges or args.only):
        parser.error("Prefix selection only applies to target, scene or choice requests")
    if getattr(args, "prefix", None) and not all(0<=n<=len(campaign(args.baseline)) for n in args.prefix):
        parser.error("Prefix outside the baseline")
    args.command(args)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except SessionError as error:
        log(event="error", message=str(error), **error.details)
        sys.exit(1)
