"""Replay recorded story inputs against a frozen reference journal."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, ExitStack
from dataclasses import dataclass
from hashlib import file_digest
from itertools import groupby
import json
from os.path import commonprefix
from pathlib import Path
import sqlite3
import sys
from threading import Lock
import time

from journal import Journal, Session, valid_click, check_receipts, unpack
from probe import SessionError, check_assets, native_host, story_entries


def options(stop):
    if stop["kind"] == "menu":
        return tuple(i for i, row in enumerate(stop["options"], 1) if row["enabled"])
    return story_entries(stop["buttons"])


def signature(stop):
    if stop["kind"] == "title":
        return ("title", tuple(b[b.index("("):] for b in stop["buttons"]))
    return (stop["scene"], stop["line"], stop["pc"],
            tuple((row["enabled"], row["text"]) for row in stop["options"]))


def file_hash(path):
    with Path(path).open("rb") as source:
        return file_digest(source, "sha256").hexdigest()


class ReplayProgress:
    """Record successful native comparisons, independently of the x86 evidence."""
    def __init__(self, file, source, journal, native):
        if not journal.readonly or journal.db.execute("PRAGMA journal_mode").fetchone()!=("delete",):
            raise SessionError("Replay progress needs a standalone journal snapshot")
        # Pin the snapshot while other connections read it. A live WAL
        # database cannot be identified just by hashing its main file.
        journal.db.execute("BEGIN")
        check_receipts(journal.db)
        self.source = journal
        self.native = native
        self.identity = (file_hash(source), file_hash(native))
        self.lock = Lock()
        fresh = not file.exists()
        self.db = sqlite3.connect(file, timeout=30, isolation_level=None, check_same_thread=False)
        try:
            if fresh:
                self.db.execute("CREATE TABLE reference (snapshot TEXT, native TEXT)")
                self.db.execute("INSERT INTO reference VALUES(?,?)", self.identity)
                self.db.execute("CREATE TABLE checked (path BLOB PRIMARY KEY, digest TEXT NOT NULL) WITHOUT ROWID")
            if self.db.execute("SELECT snapshot,native FROM reference").fetchall()!=[self.identity]:
                raise SessionError("Replay progress belongs to a different snapshot or native binary")
            self.done = dict(self.db.execute("SELECT path,digest FROM checked"))
            self.initial = len(self.done)
        except BaseException:
            self.close()
            raise

    def close(self):
        self.db.close()

    def accept(self, path, info):
        with self.lock:
            if path not in self.done:
                digest = info["digest"]
                self.db.execute("INSERT INTO checked VALUES(?,?)", (path,digest))
                self.done[path] = digest

    def validate(self, path, info):
        if path in self.done and self.done[path]!=info["digest"]:
            raise SessionError(f"Replay receipt disagrees with snapshot at {path.hex()}")

    def check_paths(self, stops):
        if any(p not in stops or (p and p[:-1] not in self.done) for p in self.done):
            raise SessionError("Replay progress contains an unknown or disconnected history")

    def extend(self, prior_source, prior_file):
        """Reuse only checked, unchanged intervals under the same native build."""
        with closing(Journal(prior_source, readonly=True)) as old, closing(sqlite3.connect(
                prior_file.resolve().as_uri()+"?mode=ro", uri=True, timeout=30)) as receipts:
            if old.db.execute("PRAGMA journal_mode").fetchone()!=("delete",):
                raise SessionError("Prior reference must be a standalone snapshot")
            old.db.execute("BEGIN")
            check_receipts(old.db)
            identity = file_hash(prior_source), self.identity[1]
            receipts.execute("BEGIN")
            if receipts.execute("SELECT snapshot,native FROM reference").fetchall()!=[identity]:
                raise SessionError("Prior replay belongs to a different snapshot or native binary")
            previous = dict(receipts.execute("SELECT path,digest FROM checked ORDER BY path"))
            # The earlier native replay may still be adding receipts.
            # Release its read lock before comparing the large witnesses.
            receipts.execute("COMMIT")
            additions = {}
            for path, digest in previous.items():
                if path and path[:-1] not in previous:
                    raise SessionError(f"Disconnected prior replay at {path.hex()}")
                query = "SELECT observation,witness,frames,fetches FROM stops WHERE path=?"
                row = old.db.execute(query, (path,)).fetchone()
                if not row or unpack(row[0])["digest"]!=digest:
                    raise SessionError(f"Prior receipt disagrees with snapshot at {path.hex()}")
                current = self.source.db.execute(query, (path,)).fetchone()
                if row!=current:
                    raise SessionError(f"Original interval changed or missing at {path.hex()}")
                if path in self.done or (path and path[:-1] not in self.done and path[:-1] not in additions):
                    continue
                # A boundary with newly recorded supplemental observations
                # must be checked again, even if its dispatch digest matches.
                extra = False
                for evidence in (Journal.reductions, Journal.literals, Journal.global_changes, Journal.schedules):
                    before, now = evidence(old, path), evidence(self.source, path)
                    if before is not None and before!=now:
                        raise SessionError(f"Prior {evidence.__name__} evidence changed or missing at {path.hex()}")
                    extra |= before is None and now is not None
                if not extra:
                    additions[path] = digest
        self.db.execute("BEGIN IMMEDIATE")
        try:
            self.db.execute("CREATE TABLE IF NOT EXISTS inherited "
                            "(path BLOB PRIMARY KEY, snapshot TEXT NOT NULL) WITHOUT ROWID")
            self.db.executemany("INSERT INTO checked VALUES(?,?)", additions.items())
            self.db.executemany("INSERT INTO inherited VALUES(?,?)", ((p,identity[0]) for p in additions))
            self.db.execute("COMMIT")
        except BaseException:
            self.db.execute("ROLLBACK")
            raise
        self.done.update(additions)
        self.initial = len(self.done)
        return dict(snapshot=identity[0], available=len(previous), inherited=len(additions))


class Frontier:
    """Validate history edges and track choices already tried by cases.py."""

    def __init__(self):
        self.stops = {}
        self.tried = set()

    def add(self, path, stop):
        if path in self.stops:
            if self.stops[path] != stop:
                raise SessionError(f"Changed stop at {path.hex()}")
            return
        if path:
            parent = self.stops.get(path[:-1])
            if not parent:
                raise SessionError(f"Missing parent for {path.hex()}")
            valid_click(parent, path[-1])
            if path[-1] not in options(parent):
                raise SessionError(f"Non-story input at {path.hex()}")
            self.tried.add((signature(parent), path[-1]))
        self.stops[path] = stop

    def load(self, journal, progress=None, *, paths=None):
        if progress and paths is not None:
            raise SessionError("Replay progress needs the complete frozen journal")
        for path, info in journal.observations(paths):
            self.add(path, info["stop"])
            if progress:
                progress.validate(path, info)
        if progress:
            progress.check_paths(self.stops)
        return self


def traverse(session, paths, visit, slots=4):
    """Replay a finite set of histories, with bounded checkpoint storage.

    A subtree past the slot budget is replayed from the deepest retained
    ancestor. Chunks and work order can change the cost, never the inputs.
    """
    def advance(path):
        if path[:len(session.path)]!=session.path:
            raise SessionError("Traversal lost its common prefix")
        for action in path[len(session.path):]:
            try:
                info = session.advance(action)
            except SessionError as error:
                prefix = session.path.hex() if isinstance(session.path,bytes) else session.path
                error.details.update(prefix=prefix, button=action)
                raise
            visit(session.path, info)

    def subtree(batch, remaining):
        shared = commonprefix([batch[0], batch[-1]])
        advance(shared)
        if batch[0] == shared:
            batch = batch[1:]
        if not batch:
            return
        groups = [list(g) for _, g in groupby(batch, key=lambda p: p[len(shared)])]
        # The last child inherits its parent's checkpoint slot. Keep the
        # largest group for last, especially when walking a long route with
        # many one-input deviations.
        groups.sort(key=len)
        if remaining == 1:
            groups = [[path] for group in groups[:-1] for path in group] + groups[-1:]
        if len(groups) > 1:
            session.checkpoint("save")
        for i, group in enumerate(groups):
            if i:
                session.checkpoint("restore")
            if i == len(groups)-1 and i:
                session.checkpoint("drop")
            if len(group) == 1:
                advance(group[0])
            else:
                subtree(group, remaining - int(i < len(groups)-1))

    if slots < 1:
        raise ValueError("Need at least one checkpoint")
    if paths:
        visit(session.path, session.current)
        ordered = sorted(set(paths))
        leaves = [p for p, q in zip(ordered, ordered[1:]) if q[:len(p)]!=p] + ordered[-1:]
        subtree(leaves, slots)


def read_paths(file):
    return list(dict.fromkeys(bytes.fromhex(s) for s in file.read_text(encoding="ascii").splitlines() if s.strip()))


def replay_paths(requested, frontier):
    for path in requested:
        if path not in frontier.stops:
            raise SessionError(f"Unknown replay history {path.hex()}")
    return requested


def replay_batches(paths, workers, costs):
    """Minimize the largest estimated time among contiguous replay batches.

    Each worker starts from an empty profile. Within a sorted batch only
    the suffix after the previous common prefix needs new execution when
    there are enough checkpoint slots. Restoration and paging cost extra.
    """
    paths = sorted(set(paths))
    if not paths or workers == 1:
        return [paths] if paths else []
    full = [costs[p] for p in paths]
    added = [full[0]] + [full[i]-costs[commonprefix((q, p))]
                         for i,(q,p) in enumerate(zip(paths, paths[1:]),1)]

    def split(limit):
        start = elapsed = 0
        for i, delta in enumerate(added):
            if elapsed+delta > limit:
                yield start, i
                start, elapsed = i, full[i]
            else:
                elapsed += delta
        yield start, len(paths)

    # A later start can only reduce the union of required prefixes.
    # Greedily taking the longest fitting group thus minimizes group count.
    low, high = max(full), sum(added)
    while low < high:
        mid = (low+high)//2
        if sum(1 for _ in split(mid)) > workers:
            low = mid+1
        else:
            high = mid
    return [paths[i:j] for i, j in split(low)]


def replay_costs(journal):
    """Accumulate observed first-capture milliseconds along each prefix."""
    totals = {}
    for path, seconds in journal.db.execute("SELECT path,seconds FROM stops ORDER BY path"):
        totals[path] = (totals[path[:-1]] if path else 0) + max(1, round(seconds*1000))
    return totals


@dataclass
class Results:
    frames: int
    fetches: int
    seconds: float


def execute(game, database, paths, slots, progress):
    visits = 0
    last = None

    def record(path, info):
        nonlocal visits, last
        # Confirm the previous boundary after another successful one.
        # The final boundary waits for the hosts' clean protocol close.
        if progress:
            if last:
                progress.accept(*last)
            last = path, info
        visits += 1
        if visits % 20 == 0 or (path and info["stop"]["kind"]=="title"):
            log(event="progress", visits=visits, inputs=len(path), new=session.created,
                frame=info["end"], kind=info["stop"]["kind"], frames=session.frames,
                fetches=session.fetches, seconds=round(time.monotonic()-session.started, 3))

    if progress and file_hash(progress.native)!=progress.identity[1]:
        raise SessionError("Native binary changed before replay")
    with closing(Journal(database, readonly=True)) as journal:
        with Session(game, journal, checkpoints=True) as session:
            traverse(session, paths, record, slots)
    if progress and last:
        progress.accept(*last)
    return Results(session.frames, session.fetches,
                   time.monotonic()-session.started)


def run_batch(pool, args, paths, journal):
    groups = replay_batches(paths, args.jobs, replay_costs(journal)) if args.jobs > 1 else [paths]
    workers = [pool.submit(execute, args.game, args.journal, group, args.slots, args.progress)
               for group in groups]
    results = [job.result() for job in workers]
    return dict(requested=len(paths),
                frames=sum(r.frames for r in results), fetches=sum(r.fetches for r in results),
                workerSeconds=round(sum(r.seconds for r in results), 3))


def positive(value):
    n = int(value)
    if n <= 0:
        raise argparse.ArgumentTypeError("Expected a positive number")
    return n


def log(**message):
    print(json.dumps(message, ensure_ascii=False), flush=True)


def inspection(scope):
    if not scope:
        return None

    def trace(path, fields):
        log(event="bank-access" if scope=="banks" else "instruction", path=path.hex(), **fields)

    return scope, trace


def main():
    with ExitStack() as stack:
        run(stack)


def run(stack):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path)
    parser.add_argument("journal", type=Path)
    parser.add_argument("--replay", action="store_true", required=True)
    parser.add_argument("--native-only", action="store_true", required=True)
    parser.add_argument("--paths", type=Path, required=True, help="One recorded hex history per line")
    parser.add_argument("--jobs", type=positive, default=1, help="Concurrent native processes")
    parser.add_argument("--slots", type=positive, default=4, help="Maximum nested snapshots per process")
    parser.add_argument("--resume", type=Path, help="Record native replay progress for an immutable snapshot")
    parser.add_argument("--extend", type=Path, nargs=2, metavar=("OLD_SNAPSHOT","OLD_PROGRESS"),
                        help="Import unchanged checked prefixes from a previous frozen replay of the same binary")
    args = parser.parse_args()
    if args.extend and not args.resume:
        parser.error("--extend requires --resume")
    check_assets(args.game.resolve())
    start = time.monotonic()
    requested = read_paths(args.paths)
    if not requested:
        parser.error("Expected at least one replay path")
    journal = stack.enter_context(closing(Journal(args.journal, readonly=True)))
    args.progress = None
    if args.resume:
        args.progress = stack.enter_context(closing(ReplayProgress(args.resume, args.journal, journal, native_host())))
    frontier = Frontier().load(journal, args.progress)
    paths = replay_paths(requested, frontier)
    if args.extend:
        log(event="extend", **args.progress.extend(*args.extend))
    if args.progress:
        paths = [p for p in paths if p not in args.progress.done]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        stats = run_batch(pool, args, paths, journal) if paths else dict(requested=0)
    if args.progress:
        args.progress.check_paths(frontier.stops)
        if any(p not in args.progress.done for p in requested):
            raise SessionError("Incomplete replay progress")
        stats.update(recorded=len(args.progress.done), added=len(args.progress.done)-args.progress.initial,
                     histories=len(frontier.stops))
    log(event="replay", seconds=round(time.monotonic()-start, 3), **stats)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    try:
        main()
    except SessionError as error:
        log(event="error", message=str(error), **error.details)
        sys.exit(1)
