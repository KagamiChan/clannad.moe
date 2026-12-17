"""Record paired, independently executed intervals between real input stops."""

from contextlib import ExitStack, closing
from hashlib import sha256
from itertools import batched
import json
from pathlib import Path
import re
import sqlite3
import sys
import time
import zlib

import orjson

import probe
from probe import SessionError, fields

EPOCH = 1797420000
WATCH = tuple(f"G:{i}" for i in (*range(16), 22, *range(30, 36), 43, 55, 62, 117, 118)) + ("F:613",)
# Additional numeric fields for comparing actual first returns with the
# archived decision diagram. No model data or values enter either host.
EXTRA_GLOBALS = (20,21,23,40,41,42,44,45,50,51,52,53,54,56,57,58,59,60,61,63,
                 *range(101,117),*range(119,124),1004,1005,1006,1007,1010,1600,1601)
EXTENDED_WATCH = WATCH + tuple(f"G:{i}" for i in EXTRA_GLOBALS)
FRAME = re.compile(r"frame=(\d+) .*? fetches=(\d+) dispatch=[0-9a-f]{16} stack=")
SCHEDULE = re.compile(r"schedule frame=(\d+) units=\d+ mix=\d+ wait=\d+ click=\d+ cancel=\d+ "
                      r"phase=[0-4] repeat=\d+ x=\d+ y=\d+")
FORMAT = dict(version=1, build=probe.HASHES, epoch=EPOCH, watch=list(WATCH), dispatch=True)


class ReturnTimeout(SessionError):
    """Both hosts waited after the right click without opening the return menu."""


def pack(value):
    return zlib.compress(orjson.dumps(value, option=orjson.OPT_SORT_KEYS), 1)


def unpack(value):
    return orjson.loads(zlib.decompress(value))


def valid_click(stop, action):
    if type(action) is not int or not 1 <= action <= min(stop["count"], 255):
        raise SessionError(f"Input {action!r} outside the live {stop['kind']}")
    if stop["kind"] == "menu" and not stop["options"][action-1]["enabled"]:
        raise SessionError(f"Disabled live option {action}")


def bank_access(row):
    value = fields(row)
    op = value["opcode"]
    if op==5:
        if value["after"]!=value["before"] or "argument" in value:
            raise SessionError("Direct read changed a bank")
    elif op!=32 or "argument" not in value:
        raise SessionError("Expected a direct numeric read or write")
    if value["next"]!=value["pc"]+(1 if op==5 else 13):
        raise SessionError("Invalid bank access successor")
    return [value[key] for key in ("frame","scene","line","pc","opcode","depth","ordinal",
                                    "bank","index","before","after","next")] + (
        [value["argument"]] if op==32 else [])


def validate_literals(sites, tests):
    """Check the measured immediate operands against the observed jump and marker."""
    markers = {(s[0],s[1],s[2]):s for s in sites if s[3]==1}
    previous = -1
    for i, left, right in tests:
        if not (previous < i < len(sites) and 0 <= left <= 0xffffffff and 0 <= right <= 0xffffffff):
            raise SessionError("Invalid literal test index or values")
        previous = i
        scene, line, pc, op, target, successor, count, first, last = sites[i]
        marker = markers.get((scene,line,pc-33))
        taken = (left==right) == (op==17)
        if (op not in (17,18) or count<1 or successor!=(target if taken else pc+5) or
                not marker or marker[6]<count or marker[7]>first-4 or marker[8]<last-4):
            raise SessionError("Literal equality contradicts the executed guard or line marker")


def interval(stream, frame, previous=None, action=None, *, extended=False, return_after=None):
    """Read an entire input-to-input transition, including the echoed click."""
    start = frame
    names, sites, changes, requests, movies = {}, [], [], [], []
    reductions = []
    supplement = []
    returning = []
    logic_end = False
    literals = []
    literal_end = False
    schedule = sha256()
    scheduled = 0
    schedule_end = False
    receipt = bytearray()
    digest = sha256()
    total = 0
    closed = clicked = False
    title = None
    last_frame = None

    def take():
        try:
            row = next(stream, None)
            if row is None:
                raise SessionError(f"Missing live input boundary after frame {frame-1}")
        except SessionError as error:
            if last_frame is not None:
                error.details.update(lastFrame=last_frame, intervalStart=start)
            raise
        if scheduled > frame-start and not row.startswith("frame="):
            raise SessionError(f"Expected frame {frame} immediately after its schedule")
        # Supplemental observations have their own comparison in the
        # journal. Keep the established frame and census streams intact.
        if row.startswith(("logical ", "logical-end ", "literal ", "literal-end ", "schedule ", "schedule-end ")):
            return row
        if extended and row.startswith("variable "):
            item = fields(row)
            if item["bank"]=="G" and item["index"] in EXTRA_GLOBALS:
                if item["frame"]!=frame or closed:
                    raise SessionError("Global observation outside its frame")
                supplement.append(item)
                return None
        encoded = row.encode()
        digest.update(encoded + b"\n")
        if not row.startswith(("scene-name ", "site ", "interval ")):
            receipt.extend(sha256(encoded).digest())
        return row

    while True:
        raw = take()
        if raw is None:
            continue
        if raw.startswith("scene-name "):
            _, index, name = raw.split(" ", 2)
            if previous or index in names:
                raise SessionError("Unexpected scene mapping")
            names[index] = name
        elif raw.startswith("schedule "):
            match = SCHEDULE.fullmatch(raw)
            if (not match or int(match[1]) != frame or scheduled != frame-start or
                    schedule_end or closed):
                raise SessionError(f"Invalid schedule at frame {frame}", record=raw)
            schedule.update(raw.encode()+b"\n")
            scheduled += 1
        elif raw.startswith("schedule-end "):
            if (closed or schedule_end or not scheduled or scheduled != frame-start or
                    raw != f"schedule-end frames={scheduled}"):
                raise SessionError("Incomplete frame schedule")
            schedule_end = True
        elif raw.startswith("frame="):
            if schedule_end or (scheduled and scheduled != frame-start+1):
                raise SessionError(f"Missing schedule at frame {frame}")
            parsed = FRAME.match(raw)
            if not parsed or int(parsed[1]) != frame or closed:
                raise SessionError(f"Invalid dispatch record at frame {frame}", record=raw, closed=closed)
            last_frame = raw
            total += int(parsed[2])
            frame += 1
        elif raw.startswith("logical "):
            entry = list(map(int, raw.split()[1:]))
            if logic_end or closed or len(entry)!=10:
                raise SessionError(f"Malformed reduction {raw}")
            _, _, _, order, depth, op, left, right, result, _ = entry
            if (order <= (reductions[-1][3] if reductions else 0) or depth<2 or op not in (32,33) or
                    result != int((bool(left) and bool(right)) if op==32 else (bool(left) or bool(right)))):
                raise SessionError(f"Inconsistent logical operands {raw}")
            reductions.append(entry)
        elif raw.startswith("logical-end "):
            if (logic_end or closed or fields(raw)!=dict(count=len(reductions),fetches=total) or
                    (reductions and reductions[-1][3]>=total)):
                raise SessionError(f"Incomplete logical evidence {raw}")
            logic_end = True
        elif raw.startswith("literal "):
            entry = list(map(int, raw.split()[1:]))
            if closed or literal_end or len(entry)!=3 or entry[0]!=len(sites)-1:
                raise SessionError(f"Malformed literal test {raw}")
            literals.append(entry)
        elif raw.startswith("literal-end "):
            if closed or literal_end or fields(raw)!=dict(count=len(literals),fetches=total):
                raise SessionError("Incomplete literal evidence")
            if literals:
                validate_literals(sites, literals)
            literal_end = True
        elif raw.startswith("site "):
            entry = list(map(int, raw.split()[1:]))
            if closed or literal_end or len(entry) != 9 or entry[3] not in (1, 17, 18) or not (1 <= entry[7] <= entry[8] <= total):
                raise SessionError(f"Invalid coverage record {raw}")
            if entry[3] != 1 and entry[5] not in (entry[4], entry[2]+5):
                raise SessionError(f"Unknown conditional successor {raw}")
            sites.append(entry)
        elif raw.startswith("interval "):
            if scheduled and not schedule_end:
                raise SessionError("Missing frame schedule boundary")
            if closed or fields(raw) != dict(sites=len(sites), fetches=total):
                raise SessionError(f"Coverage and ordered trace disagree at frame {frame-1}")
            closed = True
        elif raw.startswith("variable "):
            changes.append(fields(raw))
        elif raw.startswith("achievement-request "):
            requests.append(fields(raw))
        elif raw.startswith("movie-"):
            movies.append(raw)
        elif raw.startswith("return-timeout "):
            item = fields(raw)
            if (not closed or not logic_end or not literal_end or len(returning)!=1 or
                    item["frame"]!=frame-1 or item["frame"]!=returning[0]["frame"]+901):
                raise SessionError(f"Invalid return timeout {raw}")
            raise ReturnTimeout("Timed return did not reach the title", input=returning[0],
                                timeout=item, frames=frame-start, fetches=total, digest=digest.hexdigest())
        elif raw.startswith("return-"):
            item = fields(raw)
            stage = raw.split()[0]
            phases = ("return-input","return-menu","return-confirm","return-title")
            if (return_after is None or closed or not clicked or len(returning)>=len(phases)
                    or stage!=phases[len(returning)] or item["frame"]!=frame-1
                    or (not returning and item["frame"]!=start-1+return_after)
                    or (returning and item["frame"]<=returning[-1]["frame"])):
                raise SessionError(f"Unexpected system input {raw}")
            returning.append(dict(stage=stage,**item))
        elif raw.startswith(("choose ", "title-click ")):
            kind = "menu" if raw.startswith("choose ") else "title"
            if clicked or not previous or previous["kind"] != kind or int(raw.split()[1]) != action:
                raise SessionError(f"Unexpected engine click {raw} for {action!r}")
            clicked = True
        elif raw.startswith("title "):
            title = dict(kind="title", **fields(raw), buttons=raw.split()[6:])
        elif raw == "title-ready":
            if not title or title["count"] != len(title["buttons"]) or title["step"] != frame-1:
                raise SessionError("Inconsistent title boundary")
            stop = title
            break
        elif raw.startswith("menu "):
            stop = dict(kind="menu", **probe.parse_menu(raw, iter(take, None)))
            break
        else:
            raise SessionError(f"Unexpected live record {raw!r}")
    if not closed or frame <= start or clicked != bool(previous):
        raise SessionError("Incomplete transition or missing engine click")
    if not previous and (not names or stop["kind"] != "title"):
        raise SessionError("Run must begin from an empty startup at the original title")
    info = dict(stop=stop, start=start, end=frame-1, fetches=total, variables=changes, requests=requests,
                movies=movies, sites=sites, names=names, digest=digest.hexdigest())
    if return_after is not None:
        if len(returning)!=4 or stop["kind"]!="title":
            raise SessionError("Timed input did not complete the system return", events=returning, stop=stop)
        info["return_events"] = returning
    if logic_end:
        info["reductions"] = reductions
    elif reductions:
        raise SessionError("Missing logical evidence boundary")
    if literal_end:
        info["literals"] = literals
    elif literals:
        raise SessionError("Missing literal evidence boundary")
    if schedule_end:
        info["schedules"] = schedule.hexdigest()
    if extended:
        if not previous:
            initial = [v["index"] for v in supplement if v["frame"]==0]
            if tuple(initial)!=EXTRA_GLOBALS:
                raise SessionError("Incomplete initial global observations")
        info["global_changes"] = supplement
    return info, bytes(receipt)


def check_receipts(db, *, verify_lengths=False):
    missing = db.execute("""
        SELECT path FROM stops AS s WHERE frames<1 OR length(witness)%32!=0
            OR length(witness)<32*frames OR NOT EXISTS (
                SELECT 1 FROM captures WHERE path=s.path AND method IN ('desktop','checkpoint')
            ) LIMIT 1
    """).fetchone()
    if missing:
        raise SessionError(f"Missing original records or capture method at {missing[0].hex()}")
    if not db.execute("SELECT 1 FROM stops WHERE path=x''").fetchone():
        raise SessionError("Snapshot has no recorded startup")
    if verify_lengths:
        for _ in checked_observations(db):
            pass


def observation_rows(db, paths):
    select = "SELECT path,observation,frames,fetches,length(witness) FROM stops"
    if paths is None:
        yield from db.execute(select+" ORDER BY path")
        return
    # Index only the requested histories. A missing row is a possible
    # frontier edge, never a completed replay. Keep parents before children.
    for group in batched(sorted(paths), 500):
        keys = ",".join("?" for _ in group)
        yield from db.execute(select+f" WHERE path IN ({keys}) ORDER BY path", group)


def checked_observations(db, paths=None):
    for path, raw, frames, fetches, size in observation_rows(db, paths):
        info = unpack(raw)
        if frames != info["end"]-info["start"]+1 or fetches != info["fetches"]:
            raise SessionError(f"Journal counts disagree at {path.hex()}")
        # Each event carries one SHA-256. A title has a header and a ready
        # record. Menus have a header and one row per option. The click
        # itself is present on every interval after startup.
        stop = info["stop"]
        boundary = 2 if stop["kind"]=="title" else 1+len(stop["options"])
        events = len(info["variables"])+len(info["requests"])+len(info["movies"])+len(info.get("return_events",()))
        if size != 32*(frames+bool(path)+events+boundary):
            raise SessionError(f"Wrong number of original records at {path.hex()}")
        yield path, info


class Journal:
    """A prefix is the complete sequence of button indices since startup.

    Do not coalesce different histories on a matching menu or state hash.
    Only transitions compared live against x86 may extend the journal.
    """
    def __init__(self, path, readonly=False, *, returns=None):
        path = Path(path).resolve()
        self.readonly = readonly
        self.returns = dict(returns or {})
        config = FORMAT
        if self.returns:
            config = dict(FORMAT, returns={k.hex():delay for k,delay in self.returns.items()})
        self.db = sqlite3.connect(path.as_uri() + ("?mode=ro" if readonly else "?mode=rwc"),
                                  uri=True, isolation_level=None, timeout=30)
        if not readonly:
            self.db.executescript("""
                PRAGMA journal_mode=WAL;
                CREATE TABLE IF NOT EXISTS settings(id INTEGER PRIMARY KEY, value TEXT NOT NULL);
                CREATE TABLE IF NOT EXISTS stops(
                    path BLOB PRIMARY KEY, observation BLOB NOT NULL, witness BLOB NOT NULL,
                    frames INTEGER NOT NULL, fetches INTEGER NOT NULL, seconds REAL NOT NULL
                ) WITHOUT ROWID;
                CREATE TABLE IF NOT EXISTS reductions(
                    path BLOB PRIMARY KEY REFERENCES stops(path), observation BLOB NOT NULL
                ) WITHOUT ROWID;
                CREATE TABLE IF NOT EXISTS literals(
                    path BLOB PRIMARY KEY REFERENCES stops(path), observation BLOB NOT NULL
                ) WITHOUT ROWID;
                CREATE TABLE IF NOT EXISTS global_changes(
                    path BLOB PRIMARY KEY REFERENCES stops(path), observation BLOB NOT NULL
                ) WITHOUT ROWID;
                CREATE TABLE IF NOT EXISTS schedules(
                    path BLOB PRIMARY KEY REFERENCES stops(path), observation BLOB NOT NULL
                ) WITHOUT ROWID;
                CREATE TABLE IF NOT EXISTS captures(
                    path BLOB NOT NULL REFERENCES stops(path), method TEXT NOT NULL,
                    PRIMARY KEY(path,method)
                ) WITHOUT ROWID;
            """)
            self.db.execute("INSERT OR IGNORE INTO settings VALUES(1,?)", (json.dumps(config),))
        self.has_logic = bool(self.db.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='reductions'").fetchone())
        self.has_literals = bool(self.db.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='literals'").fetchone())
        self.has_globals = bool(self.db.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='global_changes'").fetchone())
        self.has_schedules = bool(self.db.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='schedules'").fetchone())
        stored = self.db.execute("SELECT value FROM settings WHERE id=1").fetchone()
        if not stored or json.loads(stored[0]) != config:
            self.db.close()
            raise SessionError("Different witness format, build or observation settings")

    def close(self):
        self.db.close()

    def snapshot(self, output):
        """Freeze one live SQLite snapshot in a new, standalone file."""
        output = Path(output)
        output.touch(exist_ok=False)
        try:
            with closing(sqlite3.connect(output)) as target:
                self.db.execute("BEGIN")
                try:
                    self.db.execute("SELECT 1 FROM settings").fetchone()
                    self.db.backup(target, pages=2048)
                finally:
                    self.db.execute("ROLLBACK")
                mode = target.execute("PRAGMA journal_mode=DELETE").fetchone()
                integrity = target.execute("PRAGMA integrity_check").fetchall()
                if mode!=("delete",) or integrity!=[("ok",)] or target.execute("PRAGMA foreign_key_check").fetchone():
                    raise SessionError("Invalid standalone journal snapshot")
                check_receipts(target, verify_lengths=True)
        except BaseException:
            output.unlink(missing_ok=True)
            raise

    def lookup(self, path):
        row = self.db.execute("SELECT observation FROM stops WHERE path=?", (path,)).fetchone()
        return unpack(row[0]) if row else None

    def observations(self, paths=None):
        yield from checked_observations(self.db, paths)

    def reductions(self, path):
        if self.has_logic:
            row = self.db.execute("SELECT observation FROM reductions WHERE path=?", (path,)).fetchone()
            if row:
                return unpack(row[0])
        return None

    def literals(self, path):
        if self.has_literals:
            row = self.db.execute("SELECT observation FROM literals WHERE path=?", (path,)).fetchone()
            if row:
                return unpack(row[0])
        return None

    def global_changes(self, path):
        if self.has_globals:
            row = self.db.execute("SELECT observation FROM global_changes WHERE path=?", (path,)).fetchone()
            if row:
                return unpack(row[0])
        return None

    def schedules(self, path):
        if self.has_schedules:
            row = self.db.execute("SELECT observation FROM schedules WHERE path=?", (path,)).fetchone()
            if row:
                return unpack(row[0])
        return None

    def accept(self, path, info, witness, seconds, method=None):
        if not self.readonly:
            self.db.execute("BEGIN IMMEDIATE")
        try:
            info = info.copy()
            additions = []
            for table, prior, label in (("reductions", self.reductions(path), "logical operands"),
                                        ("literals", self.literals(path), "literal tests"),
                                        ("global_changes", self.global_changes(path), "global observations"),
                                        ("schedules", self.schedules(path), "frame schedules")):
                current = info.pop(table, None)
                if prior is not None and current != prior:
                    raise SessionError(f"Original {label} differ at prefix {path.hex()}")
                if current is not None and prior is None:
                    additions.append((table, current))
            fresh = self._compare(path, info, witness, seconds)
            if not self.readonly:
                for table, current in additions:
                    self.db.execute(f"INSERT INTO {table} VALUES(?,?)", (path, pack(current)))
                if method:
                    self.db.execute("INSERT OR IGNORE INTO captures VALUES(?,?)", (path, method))
                self.db.execute("COMMIT")
            return fresh
        except BaseException:
            if self.db.in_transaction and not self.readonly:
                self.db.execute("ROLLBACK")
            raise

    def _compare(self, path, info, witness, seconds):
        row = self.db.execute("SELECT observation,witness FROM stops WHERE path=?", (path,)).fetchone()
        if not row:
            if self.readonly:
                raise SessionError(f"No recorded x86 interval for {path.hex()}")
            # accept() holds BEGIN IMMEDIATE. Only compress a new interval.
            self.db.execute("INSERT INTO stops VALUES(?,?,?,?,?,?)",
                            (path, pack(info), witness, info["end"]+1-info["start"], info["fetches"], seconds))
            return True
        if witness != row[1] or unpack(row[0]) != info:
            difference = next((n//32+1 for n in range(0, max(len(witness),len(row[1])), 32)
                               if witness[n:n+32] != row[1][n:n+32]), "census")
            raise SessionError(f"Original witness differs at prefix {path.hex()}, record {difference}")
        return False

    def export(self, path, filename):
        """Reassemble the standard ordered x86 digest file, excluding census metadata."""
        records = bytearray()
        for i in range(len(path)+1):
            row = self.db.execute("SELECT witness FROM stops WHERE path=?", (path[:i],)).fetchone()
            if not row:
                raise SessionError(f"Missing prefix {path[:i].hex()}")
            records.extend(row[0])
        if self.lookup(path)["stop"]["kind"] == "menu":
            records.extend(sha256(b"awaiting choice").digest())
        probe.write_reference(Path(filename), EPOCH, False, records, dispatch=True)


class Session:
    def __init__(self, game, journal, *, checkpoints=False, compare_reference=False, inspection=None):
        self.game = Path(game).resolve()
        self.journal = journal
        self.path = b""
        self.current = None
        self.frames = self.fetches = self.created = 0
        self.checkpoints = checkpoints
        self.paired = compare_reference or not journal.readonly
        self.extended = self.paired or journal.has_globals
        if inspection and not self.paired:
            raise SessionError("A diagnostic trace needs both live hosts")
        self.inspection = inspection
        self.saved = []

    def __enter__(self):
        self.stack = ExitStack()
        self.started = time.monotonic()
        try:
            self.hosts = [self.stack.enter_context(probe.engine(
                self.game, ref, True, epoch=EPOCH, watch=EXTENDED_WATCH if self.extended else WATCH,
                dispatch=True, census=True,
                checkpoints=self.checkpoints, instructions=self.inspection and self.inspection[0]))
                for ref in ([False, True] if self.paired else [False])]
            self.stream = probe.events(self.hosts[0])
            if len(self.hosts) == 2:
                self.stream = probe.compare_events(self.stream, probe.events(self.hosts[1]))
            self.advance(None)
            return self
        except BaseException:
            self.stack.__exit__(*sys.exc_info())
            raise

    def __exit__(self, kind, error, trace):
        if kind is not None:
            return self.stack.__exit__(kind, error, trace)
        try:
            for host in self.hosts:
                host.stdin.close()
            expected = ["awaiting choice"] if self.current["stop"]["kind"] == "menu" else []
            if list(self.stream) != expected:
                raise SessionError("Unexpected events after the last input boundary")
        finally:
            self.stack.close()

    def send(self, value):
        for host in self.hosts:
            host.stdin.write(f"{value}\n")
            host.stdin.flush()

    def checkpoint(self, command):
        if not self.checkpoints or command not in ("save", "restore", "drop"):
            raise SessionError("Checkpoint command unavailable")
        if command != "save" and not self.saved:
            raise SessionError("No checkpoint")
        self.send(command)
        if command == "save":
            self.saved.append((self.path, self.current))
        elif command == "restore":
            self.path, self.current = self.saved[-1]
        else:
            self.saved.pop()
        expected = f"checkpoint {command} depth={len(self.saved)} frame={self.current['end']}"
        actual = next(self.stream, None)
        if actual != expected:
            raise SessionError(f"Expected {expected!r}, observed {actual!r}")

    def advance(self, action):
        delay = None
        if self.current:
            valid_click(self.current["stop"], action)
            start = time.monotonic()
            path = self.path + bytes([action])
            delay = self.journal.returns.get(path)
            if delay is not None:
                stop = self.current["stop"]
                story = stop["kind"]=="title" and action in probe.story_entries(stop["buttons"])
                ordinary = stop["kind"]=="menu" and "dialog" not in stop
                if not (story or ordinary) or type(delay) is not int or delay<4:
                    raise SessionError("A timed return needs a story entry or ordinary choice and at least four frames")
            self.send(action if delay is None else f"{action}@{delay}")
            frame = self.current["end"]+1
        else:
            start = self.started
            path, frame = b"", 0
        stream = self.stream
        accesses = None
        if self.inspection:
            scope, report = self.inspection
            if scope=="banks":
                accesses = []
                stream = probe.observations(stream, lambda row: accesses.append(bank_access(row)))
            else:
                stream = probe.observations(stream, lambda row: report(path, fields(row)))
        try:
            info, witness = interval(stream, frame, self.current and self.current["stop"], action,
                                     extended=self.extended, return_after=delay)
        except ReturnTimeout as error:
            # Account for work, but never create a receipt for an incomplete interval.
            self.frames += error.details["frames"]
            self.fetches += error.details["fetches"]
            raise
        method = "checkpoint" if self.checkpoints else "desktop"
        if self.current and ("schedules" in info) != ("schedules" in self.current):
            raise SessionError("Frame schedule instrumentation changed during execution")
        self.created += self.journal.accept(path, info, witness, time.monotonic()-start, method)
        if accesses is not None:
            report(path, dict(digest=info["digest"], accesses=accesses))
        self.frames += info["end"]-frame+1
        self.fetches += info["fetches"]
        self.path, self.current = path, info
        return info

    def replay(self, path):
        if not path.startswith(self.path):
            raise SessionError("Replay needs a matching full input prefix")
        for action in path[len(self.path):]:
            self.advance(action)
        return self.current
