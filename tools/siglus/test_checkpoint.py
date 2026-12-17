"""Compare nested input checkpoints to independent, clean title-to-menu replays."""

import argparse
from contextlib import closing
import json
from pathlib import Path
import tempfile
import time

from journal import Journal, Session
from probe import OUT, SessionError, check_assets


def forks(game, database, left, right, paired):
    depth = 0
    while depth < min(len(left), len(right)) and left[depth] == right[depth]:
        depth += 1
    if not depth or depth == min(len(left), len(right)):
        raise SessionError("Expected two paths diverging after a common prefix")
    common = left[:depth]
    saved, restored = [], []
    with closing(Journal(database, readonly=True)) as journal:
        if not all(journal.lookup(path) for path in (left, right)):
            raise SessionError("Both clean runs must be recorded first")
        with Session(game, journal, checkpoints=True, compare_reference=paired) as session:
            def rewind(command):
                started = time.monotonic()
                session.checkpoint(command)
                (saved if command == "save" else restored).append(round(time.monotonic()-started, 4))

            rewind("save")
            session.replay(common)
            rewind("save")
            ends = []
            for path in (left, right, left):
                if ends:
                    rewind("restore")
                ends.append(session.replay(path)["end"])
            session.checkpoint("drop")
            rewind("restore")
            session.replay(common[:2])
            session.checkpoint("drop")
            if ends[0] != ends[2] or session.saved:
                raise SessionError("Inconsistent checkpoint replay")
            return dict(paired=paired, commonInputs=depth, lastFrames=ends, frames=session.frames,
                        fetches=session.fetches, saveSeconds=saved, restoreSeconds=restored,
                        elapsed=round(time.monotonic()-session.started, 3))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path)
    parser.add_argument("--journal", type=Path, help="Reuse an existing paired witness database")
    parser.add_argument("--left", type=bytes.fromhex, default="0101", help="One byte per button including the title")
    parser.add_argument("--right", type=bytes.fromhex, default="0102")
    parser.add_argument("--native-only", action="store_true", help="Use a pre-recorded journal without a Windows host")
    args = parser.parse_args()
    game = args.game.resolve()
    check_assets(game)
    if args.native_only and not args.journal:
        parser.error("--native-only requires --journal")
    if args.journal:
        result = forks(game, args.journal, args.left, args.right, not args.native_only)
    else:
        with tempfile.TemporaryDirectory(dir=OUT) as folder:
            database = Path(folder) / "baseline.db"
            with closing(Journal(database)) as journal:
                for path in (args.left, args.right):
                    with Session(game, journal) as session:
                        session.replay(path)
            result = forks(game, database, args.left, args.right, True)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
