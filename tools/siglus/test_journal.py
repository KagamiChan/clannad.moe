"""Check live trace completeness and the original witness boundary."""

from contextlib import closing
from copy import deepcopy
import json
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import unittest
import zlib

from explore import ReplayProgress
from journal import EPOCH, EXTRA_GLOBALS, EXTENDED_WATCH, Journal, bank_access, interval, pack, unpack, valid_click
from probe import SessionError, reference_header, check_events, compare_events, observations

START = [
    "scene-name 0 title",
    "frame=0 scene=0 fetches=1 dispatch=1000000000000000 stack=1234",
    "site 0 10 1 1 0 0 1 1 1",
    "interval sites=1 fetches=1",
    "title step=0 state=1 pc=0 active=-1 count=1 1(1,2,3,4)",
    "title-ready",
]
AFTER = [
    "title-click 1",
    "frame=1 scene=0 fetches=3 dispatch=2222222222222222 stack=1234",
    "site 0 11 7 18 25 12 1 1 1",
    "interval sites=1 fetches=3",
    "menu scene=0 line=20 pc=30 count=2",
    "option 1 enabled=0 disabled",
    "option 2 enabled=1 valid",
]
EQUALITY = [
    AFTER[0], AFTER[1].replace("fetches=3", "fetches=6"),
    "site 0 11 7 1 0 0 1 1 1",
    "site 0 11 40 18 87 45 1 5 5",
    "literal 1 0 0",
    "literal-end count=1 fetches=6",
    "interval sites=2 fetches=6", *AFTER[4:],
]


class JournalTests(unittest.TestCase):
    def setUp(self):
        self.initial = interval(iter(START), 0)

    def step(self, events):
        return interval(iter(events), 1, self.initial[0]["stop"], 1)

    def test_compressed_entries_keep_existing_reference_bytes(self):
        first, _ = self.initial
        second, _ = self.step(EQUALITY)
        second["stop"]["options"][0]["text"] = "据实回答"
        for entry in (first, second, second["literals"], [[-2147483648, 4294967295, 1<<48]]):
            raw = json.dumps(entry, ensure_ascii=False, separators=(",", ":"), sort_keys=True).encode()
            original = zlib.compress(raw,1)
            self.assertEqual(pack(entry), original)
            self.assertEqual(unpack(original), entry)
        with self.assertRaises(ValueError):
            unpack(zlib.compress(b"[0,1,]"))

    def test_inspected_operands_must_agree_before_removing_diagnostics(self):
        trace = "instruction frame=1 scene=0 line=11 pc=7 opcode=18 top=1"
        rows = AFTER[:1]+[trace]+AFTER[1:]
        accepted = []
        compared = compare_events(iter(rows), iter(rows))
        self.assertEqual(self.step(observations(compared, accepted.append)), self.step(AFTER))
        self.assertEqual(accepted, [trace])
        for bad in (AFTER, [r.replace("top=1","top=0") for r in rows]):
            with self.assertRaises(SessionError):
                self.step(observations(compare_events(iter(rows), iter(bad)), accepted.append))
        self.assertEqual(accepted, [trace])

    def test_all_additional_globals_are_compared_and_required_after_enrichment(self):
        self.assertEqual(len(EXTENDED_WATCH),len(set(EXTENDED_WATCH)))
        self.assertEqual(sum(k.startswith("G:") for k in EXTENDED_WATCH),76)
        changes = [f"variable frame=0 scene=0 line=1 pc=3 bank=G index={i} value=0" for i in EXTRA_GLOBALS]
        rows = [START[0],*changes,*START[1:]]
        info, witness = interval(compare_events(iter(rows),iter(rows)),0,extended=True)
        self.assertEqual(info["global_changes"][-1]["index"],1601)
        self.assertEqual(({k:v for k,v in info.items() if k!="global_changes"},witness),self.initial)
        for bad in (rows[1:2]+rows,rows[:1]+rows[2:]):
            with self.assertRaisesRegex(SessionError,"Incomplete initial"):
                interval(iter(bad),0,extended=True)
        altered = [s.replace("index=20 value=0","index=20 value=1") for s in rows]
        with self.assertRaisesRegex(SessionError,"x86 emitted"):
            interval(compare_events(iter(rows),iter(altered)),0,extended=True)
        with self.assertRaisesRegex(SessionError,"outside its frame"):
            interval(iter([changes[0].replace("frame=0","frame=1"),*rows]),0,extended=True)
        with TemporaryDirectory() as folder, closing(Journal(Path(folder)/"global.db")) as j:
            j.accept(b"",*self.initial,0.1,"checkpoint")
            self.assertIsNone(j.global_changes(b""))
            self.assertFalse(j.accept(b"",info,witness,0.2,"desktop"))
            self.assertEqual(j.global_changes(b""),info["global_changes"])
            for wrong in (self.initial[0],dict(info,global_changes=[])):
                with self.assertRaisesRegex(SessionError,"global observations"):
                    j.accept(b"",wrong,witness,0.1)

    def test_frame_schedules_are_ordered_and_mandatory_on_replay(self):
        from hashlib import sha256
        first = "schedule frame=1 units=3000 mix=36 wait=1 click=2 cancel=0 phase=0 repeat=1 x=20 y=30"
        second = first.replace("frame=1 units=3000","frame=2 units=4000")
        end = "schedule-end frames=2"
        frame2 = AFTER[1].replace("frame=1","frame=2")
        rows = [AFTER[0],first,AFTER[1],second,frame2,end,AFTER[2],
                AFTER[3].replace("fetches=3","fetches=6"),*AFTER[4:]]
        info, witness = self.step(compare_events(iter(rows),iter(rows)))
        digest = sha256(f"{first}\n{second}\n".encode()).hexdigest()
        self.assertEqual(info["schedules"],digest)
        standard = self.step([r for r in rows if not r.startswith("schedule")])
        self.assertEqual(({k:v for k,v in info.items() if k!="schedules"},witness),standard)
        for index in (1,2,3,4,5):
            with self.subTest(missing=index), self.assertRaises(SessionError):
                self.step(rows[:index]+rows[index+1:])
            with self.subTest(duplicate=index), self.assertRaises(SessionError):
                self.step(rows[:index+1]+rows[index:])
        for i, change in [(1,second),(3,first),(3,second.replace(" y=30","")),(5,"schedule-end frames=1")]:
            with self.assertRaises(SessionError):
                self.step(rows[:i]+[change]+rows[i+1:])
        changed = [r.replace("mix=36","mix=37") for r in rows]
        with self.assertRaisesRegex(SessionError, r"Schedule at frame 1 differs .*'mix': \[36, 37\]"):
            self.step(compare_events(iter(changed),iter(rows)))
        with TemporaryDirectory() as folder, closing(Journal(Path(folder)/"timeline.db")) as j:
            j.accept(b"",*self.initial,0.1,"checkpoint")
            j.accept(b"\1",*standard,0.1,"checkpoint")
            self.assertIsNone(j.schedules(b"\1"))
            self.assertFalse(j.accept(b"\1",info,witness,0.2,"desktop"))
            self.assertEqual(j.schedules(b"\1"),digest)
            for wrong in (standard,self.step(changed)):
                with self.assertRaisesRegex(SessionError,"frame schedules"):
                    j.accept(b"\1",*wrong,0.1)

    def test_direct_bank_operations_keep_both_values_and_the_successor(self):
        prefix = "instruction frame=91 scene=3 line=56 pc=124 depth=8 ordinal=27 bank=G index=7 before=-1 "
        read = prefix+"opcode=5 after=-1 next=125"
        write = prefix+"opcode=32 argument=9 after=9 next=137"
        self.assertEqual(bank_access(read), [91,3,56,124,5,8,27,"G",7,-1,-1,125])
        self.assertEqual(bank_access(write), [91,3,56,124,32,8,27,"G",7,-1,9,137,9])
        for row in (read+" argument=0", read.replace("after=-1","after=0"), write.replace("argument=9",""),
                    write.replace("137","125"), read.replace("opcode=5","opcode=8")):
            with self.subTest(row=row), self.assertRaises(SessionError):
                bank_access(row)
        with self.assertRaisesRegex(SessionError, "after="):
            list(compare_events([write], [write.replace("after=9","after=8")]))

    def test_missing_fetch_coverage_and_witnesses(self):
        for i in range(len(START)):
            with self.subTest(i=i), self.assertRaises(SessionError):
                interval(iter(START[:i]+START[i+1:]), 0)
        for i in range(len(AFTER)):
            with self.subTest(i=i), self.assertRaises(SessionError):
                self.step(AFTER[:i]+AFTER[i+1:])

    def test_literal_test_requires_both_hosts_marker_operands_and_successor(self):
        ordinary = EQUALITY[:4]+EQUALITY[6:]
        info, witness = self.step(EQUALITY)
        self.assertEqual(info["literals"], [[1,0,0]])
        self.assertEqual(self.step(ordinary), ({k:v for k,v in info.items() if k!="literals"}, witness))
        for i, value in ((2,"site 0 11 8 1 0 0 1 1 1"), (3,"site 0 11 40 18 87 87 1 5 5"),
                         (4,"literal 1 1 0"), (4,"literal 0 0 0"), (4,"literal 1 -1 -1"),
                         (5,"literal-end count=0 fetches=6"), (5,None)):
            events = EQUALITY[:i]+([value] if value else [])+EQUALITY[i+1:]
            with self.subTest(value=value), self.assertRaises(SessionError):
                self.step(events)
        with self.assertRaises(SessionError):
            self.step(compare_events(iter(EQUALITY),iter(ordinary)))
        with TemporaryDirectory() as folder, closing(Journal(Path(folder)/"study.db")) as j:
            j.accept(b"\1", *self.step(ordinary), 0.1)
            j.accept(b"\1", info, witness, 0.1)
            self.assertEqual(j.literals(b"\1"), [[1,0,0]])
            with self.assertRaisesRegex(SessionError,"literal tests"):
                j.accept(b"\1", *self.step(ordinary), 0.1)
            with self.assertRaisesRegex(SessionError,"literal tests"):
                j.accept(b"\1", dict(info,literals=[[1,1,1]]), witness, 0.1)

    def test_reject_wrong_click_target_or_frame(self):
        for i, old, new in ((0, "1", "2"), (1, "frame=1", "frame=0"), (2, "25 12", "25 11"),
                            (3, "fetches=3", "fetches=2")):
            events = list(AFTER)
            events[i] = events[i].replace(old, new)
            with self.assertRaises(SessionError):
                self.step(events)
        menu = self.step(AFTER)[0]["stop"]
        valid_click(menu, 2)
        for invalid in (True, 0, 1, 3, None):
            with self.assertRaises(SessionError):
                valid_click(menu, invalid)

    def test_dispatch_failure_retains_the_malformed_frame(self):
        rows = AFTER.copy()
        rows[1] = rows[1].replace("dispatch=", "dispat")
        with self.assertRaisesRegex(SessionError, "at frame 1") as failure:
            self.step(rows)
        self.assertEqual(failure.exception.details, {"record": rows[1], "closed": False})

    def test_interrupted_host_keeps_the_last_completed_frame_and_original_error(self):
        def stopped():
            yield from AFTER[:2]
            raise SessionError("Host stopped", code=3)
        with self.assertRaisesRegex(SessionError, "Host stopped") as failure:
            self.step(stopped())
        self.assertEqual(failure.exception.details, dict(lastFrame=AFTER[1], intervalStart=1, code=3))
        with self.assertRaisesRegex(SessionError, "Missing live input boundary") as failure:
            self.step(AFTER[:2])
        self.assertEqual(failure.exception.details, dict(lastFrame=AFTER[1], intervalStart=1))

    def test_selected_observations_keep_order_and_validate_lengths_across_batches(self):
        with TemporaryDirectory() as folder, closing(Journal(Path(folder)/"paths.db")) as j:
            paths = {b"\1"*n for n in range(505)}
            for path in paths:
                j.accept(path, *(self.step(AFTER) if path else self.initial), 0.1)
            wanted = paths-{b"\1"*504}
            self.assertEqual([p for p, _ in j.observations(wanted|{b"\2"})], sorted(wanted))
            j.db.execute("UPDATE stops SET frames=99 WHERE path=?", (b"\1"*502,))
            with self.assertRaisesRegex(SessionError, "counts disagree"):
                list(j.observations(wanted))

    def test_logical_operands_are_complementary_and_mandatory_on_replay(self):
        events = AFTER.copy()
        events.insert(1, "logical 0 11 27 1 4 33 1 0 1 18")
        events.insert(3, "logical-end count=1 fetches=3")
        info, witness = self.step(events)
        self.assertEqual(info["reductions"], [[0,11,27,1,4,33,1,0,1,18]])
        previous, receipt = self.step(AFTER)
        self.assertEqual(previous["digest"], info["digest"])
        self.assertEqual(receipt, witness)
        with TemporaryDirectory() as folder:
            path = Path(folder)/"logic.db"
            with closing(Journal(path)) as j:
                self.assertTrue(j.accept(b"\1", previous, receipt, 0.1))
                self.assertFalse(j.accept(b"\1", info, witness, 0.1))
                self.assertEqual(j.reductions(b"\1"), info["reductions"])
                with self.assertRaisesRegex(SessionError, "logical operands"):
                    j.accept(b"\1", previous, receipt, 0.1)
            with closing(Journal(path, True)) as reader:
                changed = deepcopy(info)
                changed["reductions"][0][7] = 1
                with self.assertRaisesRegex(SessionError, "logical operands"):
                    reader.accept(b"\1", changed, witness, 0.1)
                self.assertFalse(reader.accept(b"\1", info, witness, 0.1))
        for old, new in [("33 1 0 1", "32 1 0 1"), ("count=1","count=2"),
                         ("27 1 4","27 3 4"), ("27 1 4","27 1 1")]:
            with self.assertRaises(SessionError):
                self.step([e.replace(old,new) for e in events])
        with self.assertRaisesRegex(SessionError, "Missing logical"):
            self.step([e for e in events if not e.startswith("logical-end ")])

    def test_progress_extension_checks_full_witness_binary_and_supplemental_coverage(self):
        with TemporaryDirectory() as folder:
            root = Path(folder)
            program, old, log = root/"native", root/"prior.db", root/"prior-progress.db"
            program.write_bytes(b"same build")
            with closing(Journal(root/"live.db")) as live:
                live.accept(b"", *self.initial, 0.1, "desktop")
                info, witness = self.step(AFTER)
                live.accept(b"\1", info, witness, 0.1, "checkpoint")
                live.snapshot(old)
                with closing(Journal(old, True)) as reader, closing(ReplayProgress(log,old,reader,program)) as prior:
                    prior.accept(b"", self.initial[0])
                    prior.accept(b"\1", info)

                def extend(label):
                    snapshot, receipt = root/(label+".db"), root/(label+"-log.db")
                    live.snapshot(snapshot)
                    with closing(Journal(snapshot, True)) as source, closing(
                            ReplayProgress(receipt,snapshot,source,program)) as progress:
                        result = progress.extend(old,log)
                        self.assertEqual(result["inherited"],len(progress.done))
                        paths = {p for p, in progress.db.execute("SELECT path FROM inherited")}
                        self.assertEqual(paths, set(progress.done))
                        self.assertEqual(progress.extend(old,log)["inherited"],0)
                        return paths

                live.accept(b"\1", info, witness, 0.2, "desktop")
                self.assertEqual(extend("more-provenance"), {b"",b"\1"})
                program.write_bytes(b"new build")
                with self.assertRaisesRegex(SessionError,"different snapshot or native binary"):
                    extend("different")
                program.write_bytes(b"same build")
                live.accept(b"\1", dict(info, schedules="a"*64), witness, 0.2)
                self.assertEqual(extend("new-schedules"), {b""})
                live.db.execute("DELETE FROM schedules")
                live.accept(b"\1", dict(info, literals=[]), witness, 0.2)
                self.assertEqual(extend("new-probes"), {b""})
                live.db.execute("DELETE FROM literals")
                live.accept(b"\1", dict(info, global_changes=[]), witness, 0.2)
                self.assertEqual(extend("new-globals"), {b""})
                live.accept(b"", dict(self.initial[0], reductions=[]), self.initial[1], 0.1)
                self.assertEqual(extend("new-root"), set())
                live.db.execute("UPDATE stops SET witness=zeroblob(length(witness)) WHERE path=x'01'")
                with self.assertRaisesRegex(SessionError,"Original interval changed"):
                    extend("changed-frame")
                with closing(sqlite3.connect(log)) as receipts:
                    receipts.execute("DELETE FROM checked WHERE path=x''")
                    receipts.commit()
                with self.assertRaisesRegex(SessionError,"Disconnected prior replay"):
                    extend("missing-root")

    def test_snapshot_is_standalone_and_progress_is_bound_to_binary_and_receipts(self):
        with TemporaryDirectory() as folder:
            db, frozen, log, program = [Path(folder)/name for name in ("a.db","b.db","replay.db","program")]
            program.write_bytes(b"native build")
            with closing(Journal(db)) as live:
                live.accept(b"", *self.initial, 0.1, "desktop")
                live.accept(b"\1", *self.step(AFTER), 0.1, "checkpoint")
                with closing(Journal(db, True)) as reader:
                    with self.assertRaisesRegex(SessionError,"standalone"):
                        ReplayProgress(log,db,reader,program)
                    reader.snapshot(frozen)
                    with self.assertRaises(FileExistsError):
                        reader.snapshot(frozen)
                live.db.execute("DELETE FROM stops")
                with closing(Journal(frozen, True)) as reader:
                    with closing(ReplayProgress(log,frozen,reader,program)) as progress:
                        self.assertFalse(progress.done)
                        progress.accept(b"", reader.lookup(b""))
                        progress.accept(b"\1", reader.lookup(b"\1"))
                with closing(Journal(frozen, True)) as reader:
                    with closing(ReplayProgress(log,frozen,reader,program)) as progress:
                        self.assertEqual(progress.initial,2)
                        progress.validate(b"", reader.lookup(b""))
                        with self.assertRaisesRegex(SessionError,"disagrees"):
                            progress.validate(b"", reader.lookup(b"\1"))
                        with self.assertRaisesRegex(SessionError,"disconnected"):
                            progress.check_paths({b""})
                program.write_bytes(b"other build")
                with closing(Journal(frozen, True)) as reader, self.assertRaisesRegex(SessionError,"different"):
                    ReplayProgress(log,frozen,reader,program)
                program.write_bytes(b"native build")
                import sqlite3
                with closing(sqlite3.connect(frozen)) as connection:
                    connection.execute("UPDATE stops SET seconds=2")
                    connection.commit()
                with closing(Journal(frozen, True)) as reader, self.assertRaisesRegex(SessionError,"different"):
                    ReplayProgress(log,frozen,reader,program)

    def test_snapshot_rejects_unknown_origin_or_truncated_witness(self):
        with TemporaryDirectory() as folder, closing(Journal(Path(folder)/"live.db")) as db:
            frozen = Path(folder)/"frozen.db"
            db.accept(b"", *self.initial, 0.1)
            with self.assertRaisesRegex(SessionError,"capture method"):
                db.snapshot(frozen)
            self.assertFalse(frozen.exists())
            db.accept(b"", *self.initial, 0.1, "desktop")
            # A missing title-ready record is still a whole number of
            # digests and still longer than the frame stream.
            db.db.execute("UPDATE stops SET witness=substr(witness,1,length(witness)-32)")
            with self.assertRaisesRegex(SessionError,"original records"):
                db.snapshot(frozen)
            self.assertFalse(frozen.exists())
            db.db.execute("UPDATE stops SET witness=x'01'")
            with self.assertRaisesRegex(SessionError,"original records"):
                db.snapshot(frozen)
            self.assertFalse(frozen.exists())

    def test_standard_witness_and_fresh_replay(self):
        after = self.step(AFTER)
        with TemporaryDirectory() as folder:
            path = Path(folder) / "paired.db"
            file = Path(folder) / "branch.sigref"
            with closing(Journal(path)) as journal:
                self.assertTrue(journal.accept(b"", *self.initial, 0.1))
                self.assertTrue(journal.accept(b"\x01", *after, 0.1))
                self.assertFalse(journal.accept(b"\x01", *after, 0.2))
                journal.export(b"\x01", file)
                with file.open("rb") as source:
                    _, count = reference_header(source, EPOCH, False, True)
                    expected = [e for e in START+AFTER if not e.startswith(("site ", "interval ", "scene-name "))]
                    expected.append("awaiting choice")
                    self.assertEqual(list(check_events(iter(expected), source, count)), expected)
            with closing(Journal(path, readonly=True)) as reader:
                self.assertFalse(reader.accept(b"\x01", *after, 0.1))
                other = deepcopy(after[0])
                other["sites"][0][5] = 25
                with self.assertRaisesRegex(SessionError, "census"):
                    reader.accept(b"\x01", other, after[1], 0.1)
                with self.assertRaisesRegex(SessionError, "record 1"):
                    reader.accept(b"\x01", after[0], b"bad", 0.1)
                with self.assertRaisesRegex(SessionError, "No recorded"):
                    reader.accept(b"\x02", *after, 0.1)


if __name__ == "__main__":
    unittest.main()
