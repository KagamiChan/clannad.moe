"""Perform explicit mid-scene return-to-title actions on a private input history."""

import argparse
from contextlib import ExitStack, closing
import json
from pathlib import Path
import sys
import time

from explore import inspection, log, options, positive, traverse
from journal import Journal, ReturnTimeout, Session, check_receipts
from probe import SessionError, check_assets, instruction_range


def schedule(record):
    buttons = bytes.fromhex(record["buttons"])
    returns = {}
    for at,delay in record["returns"]:
        if (type(at) is not int or not 1 <= at <= len(buttons) or buttons[:at] in returns
                or type(delay) is not int or not 4 <= delay < 1000000):
            raise SessionError("Invalid or repeated timed input")
        returns[buttons[:at]] = delay
    if not returns:
        raise SessionError("Missing return action")
    return buttons, returns


def commands(buttons, returns):
    """Both the button and the precise delay are part of a shared input."""
    return tuple((b,returns.get(buttons[:i],0)) for i,b in enumerate(buttons,1))


def verified_returns(journal, buttons):
    """A timed control is one complete schedule, including its untimed tail."""
    check_receipts(journal.db)
    controls = []
    end = -1
    for i,(path,info) in enumerate(journal.observations()):
        if i>len(buttons) or path!=buttons[:i] or info["start"]!=end+1:
            raise SessionError("Unexpected history in timed journal")
        end = info["end"]
        events = info.get("return_events",[])
        if path not in journal.returns:
            if events:
                raise SessionError("Unexpected return outside the schedule")
            continue
        delay = journal.returns[path]
        if (info["stop"]["kind"]!="title" or
                [e["stage"] for e in events]!=["return-input","return-menu","return-confirm","return-title"] or
                events[0]["frame"]!=info["start"]-1+delay or
                any(a["frame"]>=b["frame"] for a,b in zip(events,events[1:])) or events[-1]["frame"]>end):
            raise SessionError("Missing scheduled return evidence")
        controls.append(dict(position=i,delay=delay,events=events))
    if not controls or len(controls)!=len(journal.returns) or path!=buttons:
        raise SessionError("Incomplete timed schedule")
    return controls


class TimedBatch:
    """Route each real interval to the journals sharing its timed history."""
    def __init__(self, trials, rewind, *, windows=False):
        self.trials = trials
        self.active = list(trials)
        self.rewind = rewind
        self.windows = windows
        self.missed = []
        self.path = ()
        self.readonly = trials[0][2].readonly
        self.has_globals = all(j.has_globals for _,_,j in trials)
        if any(j.readonly!=self.readonly or j.has_globals!=self.has_globals for _,_,j in trials):
            raise SessionError("Mixed timed recording formats")
        if windows and (not rewind or self.readonly or any(not program[-1][1] for _,program,_ in trials)):
            raise SessionError("Window probes require paired rewind and a final timed button in every schedule")

    @property
    def current(self):
        return self.session.current

    @property
    def returns(self):
        return self.active[0][2].returns

    def accept(self, path, info, witness, seconds, method):
        return sum(j.accept(path,info,witness,seconds,method) for _,_,j in self.active)

    def checkpoint(self, command):
        self.session.checkpoint(command)
        if command=="restore":
            self.path = self.path[:len(self.session.path)]

    def advance(self, command):
        prefix = self.path+(command,)
        self.active = [t for t in self.trials if t[1][:len(prefix)]==prefix]
        button,delay = command
        if button not in options(self.current["stop"]):
            raise SessionError("Unavailable input",at=len(prefix),button=button,stop=self.current["stop"])
        if not self.active or not all(j.returns.get(self.session.path+bytes([button]),0)==delay
                                      for _,_,j in self.active):
            raise SessionError("Timed branch differs from the bound journal")
        if self.rewind and delay:
            self.session.checkpoint("save")
            try:
                self.session.advance(button)
            except ReturnTimeout as error:
                # Only an unrecorded terminal leaf may be left incomplete.
                # A failure during reconstruction or on replay is fatal.
                path = self.session.path+bytes([button])
                if not self.windows or any(program!=prefix or j.lookup(path) is not None
                                           for _,program,j in self.active):
                    raise
                self.session.checkpoint("restore")
                self.session.checkpoint("drop")
                names = [name for name,_,_ in self.active]
                self.missed.extend(names)
                log(event="missed-window",trials=names,inputs=len(prefix),delay=delay,**error.details)
                return None
            self.session.checkpoint("restore")
            self.session.checkpoint("drop")
        info = self.session.advance(button)
        self.path = prefix
        return info


def batch(args):
    check_assets(args.game.resolve())
    files = sorted(args.inputs.glob("*.json"))
    if not files:
        raise SessionError("Expected a directory of timed input files")
    if not args.native_only:
        args.journal.mkdir(parents=True,exist_ok=True)
    with ExitStack() as stack:
        trials = []
        for file in files:
            buttons, returns = schedule(json.loads(file.read_bytes()))
            db = stack.enter_context(closing(Journal(args.journal/(file.stem+".db"),
                                                     readonly=args.native_only,returns=returns)))
            trials.append((file.stem,commands(buttons,returns),db))
        group = TimedBatch(trials,args.rewind,windows=args.windows)

        def report(path, info):
            if info is None:
                return
            finished = [name for name,program,_ in group.active if program==path]
            if finished or len(path)%20==0 or info.get("return_events") or info["stop"]["kind"]=="title":
                log(event="progress",inputs=len(path),frame=info["end"],kind=info["stop"]["kind"],
                    finished=finished, active=[t[0] for t in group.active], events=info.get("return_events",[]),
                    requests=[r["key"] for r in info["requests"]],seconds=round(time.monotonic()-session.started,2))

        with Session(args.game,group,checkpoints=True) as session:
            group.session = session
            traverse(group,[t[1] for t in trials],report,args.slots)
        if group.missed:
            raise SessionError("Incomplete timed windows", missed=group.missed, trials=len(trials),
                               frames=session.frames, fetches=session.fetches, new=session.created,
                               seconds=round(time.monotonic()-session.started,2))
        log(event="finish",trials=len(trials),frames=session.frames,fetches=session.fetches,
            new=session.created,seconds=round(time.monotonic()-session.started,2))


def run(args):
    buttons, returns = schedule(json.loads(args.inputs.read_bytes()))
    check_assets(args.game.resolve())
    with closing(Journal(args.journal,readonly=args.native_only,returns=returns)) as journal:
        with Session(args.game,journal,checkpoints=not args.desktop,
                     inspection=inspection(args.instructions)) as session:
            for i,action in enumerate(buttons,1):
                stop = session.current["stop"]
                if action not in options(stop):
                    raise SessionError("Unavailable input",at=i,button=action,stop=stop)
                if args.rewind and buttons[:i] in returns:
                    session.checkpoint("save")
                    session.advance(action)
                    session.checkpoint("restore")
                    session.checkpoint("drop")
                info = session.advance(action)
                if i%20==0 or info["stop"]["kind"]=="title" or i==len(buttons):
                    log(event="progress",inputs=i,new=session.created,frame=info["end"],
                        kind=info["stop"]["kind"],events=info.get("return_events",[]),
                        requests=[r["key"] for r in info["requests"]],
                        seconds=round(time.monotonic()-session.started,2))
        log(event="finish",frames=session.frames,fetches=session.fetches,
            new=session.created,seconds=round(time.monotonic()-session.started,2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game",type=Path)
    parser.add_argument("journal",type=Path,help="Dedicated journal bound to this return schedule")
    parser.add_argument("inputs",type=Path,help="JSON with hex buttons and [one-based input, frame delay] pairs")
    parser.add_argument("--instructions",type=instruction_range)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--desktop",action="store_true")
    mode.add_argument("--rewind",action="store_true")
    parser.add_argument("--native-only",action="store_true")
    parser.add_argument("--batch",action="store_true",help="Read schedules from a folder and keep one journal per file")
    parser.add_argument("--windows",action="store_true",
                        help="Restore after a missed final right click, continue the batch and exit nonzero")
    parser.add_argument("--slots",type=positive,default=4,help="Maximum shared branch checkpoints in batch mode")
    args = parser.parse_args()
    if args.native_only and (args.instructions or args.desktop):
        parser.error("Diagnostics and the desktop device require both live hosts")
    if args.windows and (not args.batch or not args.rewind):
        parser.error("--windows needs --batch --rewind")
    if args.batch:
        if args.desktop or args.instructions:
            parser.error("Use individual timed files for desktop controls and instruction traces")
        batch(args)
    else:
        run(args)


if __name__=="__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except SessionError as error:
        log(event="error",message=str(error),**error.details)
        sys.exit(1)
