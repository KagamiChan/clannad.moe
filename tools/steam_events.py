"""Plan visits to indexed events, including prior decisions across chapters."""
from bisect import bisect_left
from collections import defaultdict, deque
from concurrent.futures import ProcessPoolExecutor
import json
import os
from pathlib import Path

from pak_search import ADD, COPY, EXIT, JUMPS, MENU, SET, SUB, TEST, TRANSFER, search, update
from steam_catalog import location
from steam_paths import contexts

ROOT = Path(__file__).resolve().parents[1] / "data" / "steam"
_WORKER_STATE = ()


def air_dead_registers(code):
    """Exact backward register liveness over the uncollapsed AIR control-flow graph.

    Unlike air_graph.compile_flow, this never eliminates reconverging tests so
    every event guard operand, COPY source, and SAVE-to-BIRD carried register
    (12001..12069) remains live.
    """
    if not code:
        return {}
    from air_graph import BIRD, SAVE

    offsets = defaultdict(list)
    for s, i in sorted(code):
        offsets[s].append(i)

    def at(s, i=0):
        return s, offsets[s][bisect_left(offsets[s], i)]

    edges = {}
    all_regs = set()
    for k, (op, arg, after) in code.items():
        s, _ = k
        if op in JUMPS:
            targets = (at(s, arg),)
        elif op == TRANSFER:
            targets = (at(arg),) if arg in offsets else ()
        elif op == EXIT:
            targets = (at(BIRD),) if k == SAVE and BIRD in offsets else ()
        elif op == TEST:
            targets = (at(s, after), at(s, arg[3]))
            all_regs.add(arg[0])
        elif op in (MENU, 1, SET, ADD, SUB):
            targets = (at(s, after),)
            all_regs.add(arg[0])
        elif op == COPY:
            targets = (at(s, after),)
            all_regs.update(arg)
        else:
            targets = ()
        edges[k] = targets

    pred = defaultdict(list)
    for k, targets in edges.items():
        for t in targets:
            pred[t].append(k)

    live = {k: set() for k in edges}
    todo = deque(edges)
    in_todo = set(edges)
    while todo:
        k = todo.pop()
        in_todo.remove(k)
        op, arg, _ = code[k]
        regs = set().union(*(live[t] for t in edges[k])) if edges[k] else set()
        if op in (TEST, ADD, SUB):
            regs.add(arg[0])
        elif op in (MENU, 1, SET):
            regs.discard(arg[0])
        elif op == COPY:
            regs.discard(arg[0])
            regs.add(arg[1])
        elif k == SAVE:
            regs.intersection_update(range(12001, 12070))
        if regs != live[k]:
            live[k] = regs
            for p in pred[k]:
                if p not in in_todo:
                    todo.append(p)
                    in_todo.add(p)

    return {
        k: tuple(sorted(all_regs - live[k]))
        for k, (op, _, _) in code.items()
        if op == MENU
    }


def _init_worker(game, code, dead):
    global _WORKER_STATE
    _WORKER_STATE = (game, code, dead)


def _verify_one(item):
    name, event = item
    game, code, dead = _WORKER_STATE
    observer = EventObserver(name, event, dead)
    search(game, code, observer=observer)
    if not observer.reached:
        raise ValueError(f"{name}: no guard witness")


def steps_for(event):
    # Track the ordered prerequisites even when several histories reduce to
    # the same future choices. A chapter boundary consumes no menu answer.
    steps = [*event.get("prior", []), (event["menu"], event["pick"])]
    if "visit" in event:
        steps.append((event["visit"], None))
    return steps


class EventObserver:
    """Product automaton tracking one event independently of VM state merging."""

    def __init__(self, name, event, dead):
        self.dead = dead
        self.name = name
        self.steps = steps_for(event)
        self.excluded = tuple(event.get("exclude", []))
        self.guard = event["guard"]
        self.reached = False

    def project(self, scene, pc, root):
        for k in self.dead.get((scene, pc), ()):
            root = update(root, k, "set", 0)
        return root

    def branch(self, status, site, passed):
        progress, hit = status
        return progress, hit or self.guard == f"{site}:{passed}"

    def pick(self, status, site, index):
        progress, hit = status
        if (site, index) == self.excluded:
            progress = -1
        elif 0 <= progress < len(self.steps):
            menu, answer = self.steps[progress]
            if menu == site and answer in (None, index):
                progress += 1
        return progress, hit

    def finish(self, status, site):
        progress, hit = status
        if hit != (progress == len(self.steps)):
            raise ValueError(f"{self.name}: guard {self.guard} and choices disagree at {site}: {status}")
        self.reached |= hit


def verify_bindings(game, code, events):
    for name, event in events.items():
        if not event.get("guard"):
            raise ValueError(f"Missing guard for {name}")
    dead = {}
    if game == "Kanon":
        from kanon_graph import compile_graph
        program, _, shifts = compile_graph(code)
        for (scene, pc, stack), (op, _, _, _, live) in program.items():
            if op == MENU:
                dead.setdefault((scene, pc), set(shifts)).difference_update(
                    k for k, bit in shifts.items() if live & (255 << bit))
        dead = {loc: tuple(sorted(regs)) for loc, regs in dead.items()}
    elif game == "AIR":
        dead = air_dead_registers(code)
    items = list(events.items())
    workers = min(os.cpu_count() or 1, len(items))
    if len(items) < 4 or workers <= 1:
        for name, event in items:
            observer = EventObserver(name, event, dead)
            search(game, code, observer=observer)
            if not observer.reached:
                raise ValueError(f"{name}: no guard witness")
        return
    with ProcessPoolExecutor(
        max_workers=workers,
        initializer=_init_worker,
        initargs=(game, code, dead),
    ) as pool:
        for _ in pool.map(_verify_one, items):
            pass


def plan(code, rows, root, event, bird=None):
    steps = steps_for(event)
    excluded = tuple(event.get("exclude", []))
    queue = deque([(root, 0, ())])
    seen = set()
    while queue:
        n, matched, path = queue.popleft()
        if (n, matched) in seen:
            continue
        seen.add((n, matched))
        key, children = rows[n]
        site = location(key)
        if code[key][0] == EXIT:
            if bird is not None and children and bird not in children:
                continue
            if matched == len(steps) and (bird is None or any(
                    site == location(rows[bird][0]) for site, _ in path)):
                return dict(witness=list(path), exit=site)
            for child in children:
                queue.appendleft((child, matched, path))
            continue
        for i, child in enumerate(children):
            if (site, i) == excluded:
                continue
            progress = matched
            if matched < len(steps):
                menu, pick = steps[matched]
                if menu == site and (pick is None or pick == i):
                    progress += 1
            queue.append((child, progress, path + ([site, i],)))


def event_plans(game):
    _, code, starts, rows, _ = contexts(game)
    events = json.loads((ROOT / game / "events.json").read_bytes())["events"]
    result = {f"{name}/{h}": {
        key: path for key, event in events.items()
        if (path := plan(code, rows, root, event)) is not None
    } for (name, h), root in starts}
    if game == "AIR":
        from air_graph import BIRD, DREAM
        from steam_goals import chapters
        roots, _ = chapters(game)
        # Identify chapter-local choices by reachability, independently of guide sections.
        pending = [roots[f"{BIRD}/{h}"] for h in range(2)]
        seen = set()
        while pending:
            n = pending.pop()
            if n not in seen:
                seen.add(n)
                pending.extend(rows[n][1])
        local = {location(rows[n][0]) for n in seen}
        for h in range(2):
            chapter = f"{BIRD}/{h}"
            bird = roots[chapter]
            result[chapter] = {}
            for key, event in events.items():
                if steps_for(event)[-1][0] not in local:
                    continue
                path = plan(code, rows, roots[f"{DREAM}/0"], event, bird)
                if path is None:
                    continue
                steps = path["witness"]
                start = next(i for i, (site, _) in enumerate(steps) if site == location(rows[bird][0]))
                before = steps[:start]
                after = steps[start:]
                required = [[site, pick] for site, pick in steps_for(event) if site in dict(before)]
                plan_data = dict(path, witness=after, dreamWitness=before, requires=required)
                if "exclude" in event and event["exclude"][0] not in local:
                    plan_data["exclude"] = event["exclude"]
                result[chapter][key] = plan_data
    return result


if __name__ == "__main__":
    for game in ("Kanon", "AIR"):
        data = json.dumps(event_plans(game), sort_keys=True, indent=2)
        (ROOT / game / "event-goals.json").write_text(data + "\n")
