"""Test guide inputs against live, independently measured input boundaries."""

import argparse
from contextlib import closing
from dataclasses import dataclass
import json
from pathlib import Path
import subprocess
import sys
import time

from journal import Journal, Session
from explore import options
import probe


@dataclass(frozen=True)
class Run:
    name: str
    title: int
    expected: str | None = None


def campaign(path):
    # Parse the same nested argument files used by probe.py, including the
    # default school inputs and the explicit April 20 control.
    parser = probe.PlayerArguments(fromfile_prefix_chars="@")
    for key in ("guide", "expect", "title", "watch"):
        parser.add_argument("--"+key, action="append", type=int if key=="title" else str)
    args = parser.parse_args(["@"+str(path)])
    if not args.guide or len(args.title or []) != len(args.guide):
        raise probe.SessionError("Every campaign route needs one title press")
    return [Run(*row) for row in zip(args.guide, args.title, args.expect or [None]*len(args.guide), strict=True)]


def plans(courses):
    data = [[entry.name for entry in runs] for runs in courses]
    raw = subprocess.check_output(["node", probe.HERE/"guide.ts", "--batch"],
                                  input=json.dumps(data).encode(), cwd=probe.HERE.parents[1])
    result = json.loads(raw)
    if len(result) != len(courses):
        raise probe.SessionError("Wrong campaign count")
    return result


def prepare(runs, record):
    if "error" in record:
        raise probe.SessionError(record["error"])
    return [probe.Play(entry.name, actions, entry.title, entry.expected)
            for entry, actions in zip(runs, record["actions"], strict=True)]


def variables(values, info):
    for row in info["variables"]:
        values[f"{row['bank']}:{row['index']}"] = row["value"]


def match(stop, step, action):
    if not step:
        if stop["kind"] != "title":
            raise probe.SessionError("Expected an actionable title")
        if action not in options(stop):
            raise probe.SessionError("Requested story entry is absent from the live title")
        return action
    if stop["kind"] != "menu":
        raise probe.SessionError("Returned to title before the guide action")
    return probe.choose(action, stop, step)


def run_campaign(session, plays, notify=None):
    history = {}
    variables(history, session.current)
    start = time.monotonic()
    routes = []
    for run, play in enumerate(plays, 1):
        before = history.copy()
        events = []
        for step, action in enumerate([play.title, *play.actions]):
            stop = session.current["stop"]
            try:
                click = match(stop, step, action)
            except probe.SessionError as error:
                raise probe.SessionError(str(error), run=run, step=step, target=play.name, action=action,
                                         stop=stop, path=session.path.hex()) from error
            info = session.advance(click)
            variables(history, info)
            events.extend(row["key"] for row in info["requests"])
            if notify and step and step % 10 == 0:
                notify(dict(event="progress", run=run, step=step, target=play.name, frame=info["end"],
                            seconds=round(time.monotonic()-start, 2)))
        result = dict(run=run, target=play.name, clicks=len(play.actions), requests=events,
                      frame=info["end"], path=session.path.hex(), orbs=history.get("G:0"))
        if info["stop"]["kind"] == "title":
            result["status"] = probe.finish(play, len(play.actions), events, before, history)
        elif play.expect or run < len(plays):
            raise probe.SessionError("Guide actions exhausted before return to title", **result, stop=info["stop"])
        else:
            result["status"] = "awaiting-choice"
        routes.append(result)
        if notify:
            notify(dict(event="route", **result))
    return routes


def log(row):
    print(json.dumps(row, ensure_ascii=False), flush=True)


def replay_buttons(session, path):
    """Replay an exact story history on a fresh, non-checkpoint device."""
    for button in path:
        if button not in options(session.current["stop"]):
            raise probe.SessionError("Button is not an enabled story action",
                                     prefix=session.path.hex(), button=button)
        session.advance(button)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path)
    parser.add_argument("journal", type=Path)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("campaign", nargs="?", type=Path)
    inputs.add_argument("--buttons", type=bytes.fromhex, help="Replay a complete hexadecimal history from startup")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--native-only", action="store_true")
    args = parser.parse_args()
    game = args.game.resolve()
    probe.check_assets(game)
    if args.campaign:
        runs = campaign(args.campaign)
        plays = prepare(runs, plans([runs])[0])
    with closing(Journal(args.journal, readonly=args.native_only)) as journal:
        with Session(game, journal) as session:
            if args.campaign:
                run_campaign(session, plays, log)
            else:
                replay_buttons(session, args.buttons)
        if args.export:
            journal.export(session.path, args.export)
        log(dict(event="session", path=session.path.hex(), frames=session.frames, fetches=session.fetches,
                 new=session.created, seconds=round(time.monotonic()-session.started, 2)))


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except probe.SessionError as error:
        log(dict(event="error", message=str(error), **error.details))
        sys.exit(1)
