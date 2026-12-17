"""Run the real menu, both first inputs and media lifecycle with local assets."""

import argparse
from contextlib import ExitStack, closing
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from probe import EXE, HERE, OUT, SessionError, check_assets, compare_events, engine, events, host_dir, native_host

GAME = None
COMPARE = []


class EngineTests(unittest.TestCase):
    def setUp(self):
        if GAME is None:
            self.skipTest("Run test_engine.py with the local CLANNAD directory to exercise the engine")

    def launch(self, *options, text="", success=True):
        command = [sys.executable, "-B", HERE / "probe.py", GAME, "--epoch", "1797420000", "--json", *options]
        result = subprocess.run(command, input=text, text=True, encoding="utf-8", capture_output=True, timeout=240)
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        self.assertTrue(rows, result.stderr)
        self.assertEqual(result.returncode == 0, success, f"{rows[-1]} {result.stderr}")
        self.assertEqual(rows[-1]["event"], "session" if success else "error", result.stderr)
        return rows

    def test_dispatch(self):
        native = native_host()
        result = subprocess.check_output([native, EXE], cwd=GAME, text=True, timeout=30)
        # Observed from build 6751983 executing the synthetic programs.
        self.assertIn("transfers=3 cases=27", result.splitlines())
        self.assertIn("unary=3 cases=39 digest=3f28e099d4093c38", result.splitlines())
        self.assertIn("operators=19 cases=3183 digest=fdff563dc03870a3", result.splitlines())
        if COMPARE:
            original = subprocess.check_output([host_dir() / "dispatch_probe.exe", GAME / EXE],
                                               text=True, timeout=30)
            self.assertEqual(result, original)

    @unittest.skipUnless(sys.platform=="win32", "Requires a Windows job")
    def test_invalid_job_refuses_to_load(self):
        hosts = [native_host()]
        if COMPARE:
            hosts.append(host_dir() / "dispatch_probe.exe")
        env = dict(os.environ, SIGLUS_BATCH_JOB=rf"Local\SiglusMissingJob{os.getpid()}")
        for host in hosts:
            with self.subTest(host=host):
                run = subprocess.run([host, "unused"], cwd=GAME, env=env, capture_output=True,
                                     timeout=10, text=True)
                self.assertEqual(run.returncode, 3)
                self.assertIn("Cannot join the verification job", run.stderr)
                self.assertFalse(run.stdout)

    def test_changed_seed_rejected_on_first_frame(self):
        if not COMPARE:
            self.skipTest("Negative control needs the original reference")
        from journal import EPOCH
        check_assets(GAME)
        with self.assertRaisesRegex(SessionError, rf"Frame 0 differs .*'rng': \[{EPOCH}, {EPOCH+1}\]"):
            with ExitStack() as stack:
                streams = []
                for reference, epoch in [(False, EPOCH+1), (True, EPOCH)]:
                    host = stack.enter_context(engine(GAME,reference,True,epoch=epoch,dispatch=True,
                                                      census=True,checkpoints=True))
                    host.stdin.close()
                    streams.append(events(host))
                list(compare_events(*streams))

    def test_nested_resource_checkpoints(self):
        if not COMPARE:
            self.skipTest("Rewind needs the original reference for independent confirmation")
        from contextlib import closing
        from journal import Journal, Session
        check_assets(GAME)
        with tempfile.TemporaryDirectory(dir=OUT) as folder, closing(Journal(Path(folder)/"chain.db")) as db:
            with Session(GAME, db, checkpoints=True) as session:
                # The number of open resources changes at several stops.
                for _ in range(6):
                    session.checkpoint("save")
                    session.advance(1)
                self.assertEqual(session.created, 7)
                self.assertEqual(db.db.execute("SELECT count(*) FROM schedules").fetchone(), (7,))
                for length in reversed(range(6)):
                    session.checkpoint("restore")
                    self.assertEqual(session.path, b"\x01"*length)
                    session.checkpoint("drop")
                    session.advance(1)
                self.assertEqual(session.created, 7)
                self.assertEqual((session.frames,session.fetches), (747,2506876))
                self.assertFalse(session.saved)
                directory = os.environ.get("SIGLUS_CHECKPOINT_DIR")
                if directory:
                    for host in session.hosts:
                        self.assertFalse(any(Path(directory).glob(f"siglus-{host.pid}-*.tmp")))

    def test_direct_bank_access_survives_rewind(self):
        if not COMPARE:
            self.skipTest("Bank evidence needs both live hosts")
        from contextlib import closing
        from journal import Journal, Session
        check_assets(GAME)
        seen = {}
        def record(path, info):
            if path in seen:
                self.assertEqual(info, seen[path])
            seen[path] = info

        with tempfile.TemporaryDirectory(dir=OUT) as folder, closing(Journal(Path(folder)/"banks.db")) as db:
            with Session(GAME, db, checkpoints=True, inspection=("banks", record)) as session:
                session.advance(1)
                session.checkpoint("save")
                for action in (2, 1, 2):
                    session.checkpoint("restore")
                    interval = session.advance(action)
                    observed = seen[bytes([1, action])]
                    self.assertEqual(observed["digest"], interval["digest"])
                    accesses = observed["accesses"]
                    self.assertTrue(all(0<row[6]<interval["fetches"] for row in accesses))
                    self.assertTrue(all(a[6]<b[6] for a,b in zip(accesses, accesses[1:])))
                    first = next(row for row in accesses if row[1:4]==[17,697,90107])
                    self.assertEqual(first[7:], ["F",1089,0,action-1,90120,action-1])
                    read = next(row for row in accesses if row[1:4]==[17,701,90154])
                    self.assertEqual(read[7:], ["F",1089,action-1,action-1,90155])
                session.checkpoint("drop")

    @unittest.skipUnless(sys.platform=="win32", "Requires Windows file mappings")
    def test_missing_checkpoint_directory_is_fatal(self):
        from unittest.mock import patch
        # A missing store must not silently switch the job to private memory.
        with tempfile.TemporaryDirectory(dir=OUT) as root:
            for reference in ([False, True] if COMPARE else [False]):
                with self.subTest(reference=reference), patch.dict(
                        os.environ, SIGLUS_CHECKPOINT_DIR=str(Path(root)/"missing")):
                    with self.assertRaisesRegex(SessionError, "stopped with code 0x3"):
                        with engine(GAME, reference, False, epoch=1797420000, checkpoints=True) as host:
                            host.stdin.write("save\n")
                            host.stdin.close()
                            list(events(host))

    def test_panel_reentry(self):
        if not COMPARE:
            self.skipTest("Re-entry needs the original reference for independent confirmation")
        from contextlib import closing
        from journal import Journal, Session
        path = bytes.fromhex("01020102010202010102020101010201020101010201010201010201010201020101020101020201020202010201010201010101010101010202020101")
        check_assets(GAME)
        with tempfile.TemporaryDirectory(dir=OUT) as folder, closing(Journal(Path(folder)/"panel.db")) as db:
            with Session(GAME, db, checkpoints=True) as session:
                first = session.replay(path)
                self.assertEqual(first["end"], 3955)
                self.assertEqual(first["stop"]["panel"], 1)
                session.checkpoint("save")
                for frame in (3961, 3967):
                    same = session.advance(1)
                    self.assertEqual(same["end"], frame)
                    self.assertEqual(same["stop"], first["stop"])
                    positions = [s[1] for s in same["sites"] if s[0]==37 and s[3]==1]
                    self.assertEqual(positions[-3:], [95, 83, 84])
                self.assertEqual(session.advance(2)["stop"]["line"], 1344)
                session.checkpoint("restore")
                session.checkpoint("drop")
                self.assertEqual(session.advance(3)["end"], 4042)

    def test_two_live_choices(self):
        with tempfile.TemporaryDirectory(dir=OUT) as folder:
            filename = Path(folder) / "first.sigref"
            recording = ["--record-reference", filename] if COMPARE else []
            first = self.launch(*COMPARE, "--interactive", "--trace", "--dispatch", "--instructions", "17:696-708",
                                *recording, text="1\n")
            menus = [r for r in first if r["event"] == "menu"]
            self.assertEqual(len(menus), 2)
            self.assertEqual([menus[0][k] for k in ("scene", "line", "pc", "count")], [17, 697, 90107, 2])
            self.assertTrue(all(item["enabled"] and item["text"] for item in menus[0]["options"]))
            self.assertEqual(next(r["serial"] for r in first if r["event"] == "prompt"), 301)
            fetches = [r for r in first if r["event"] == "instruction"]
            self.assertEqual(first[-1]["instructionSource"], "paired" if COMPARE else "native")
            self.assertEqual(first[-1]["instructionCount"], len(fetches))
            self.assertEqual(len(fetches), 185)
            self.assertEqual(first[-1]["instructionSha256"],
                             "a9555cf7f5d3d540eacf9354a55437d94edbbf79e5ceeb665713a272da7b4957")
            self.assertEqual(first[-1]["tracedFetches"], 599324)
            self.assertEqual(sum(r["fetches"] for r in first if r["event"] == "frame"), 599324)
            self.assertTrue(any(r["opcode"] == 0x22 and "operator" in r for r in fetches))
            self.assertTrue(any(r["opcode"] == 2 and "integer" in r for r in fetches))
            self.assertTrue(any(r["opcode"] in (0x11, 0x12) and "target" in r for r in fetches))
            second = self.launch(*COMPARE, "--interactive", "--trace", text=menus[0]["options"][1]["text"]+"\n")
            for rows, branch, next_menu in [(first, (17, 708, 91639), 231), (second, (1, 167, 19698), 230)]:
                frame = next(r for r in rows if r["event"] == "frame" and r["frame"] == 178)
                self.assertEqual(tuple(frame[k] for k in ("scene", "line", "pc")), branch)
                self.assertEqual(rows[-1]["status"], "awaiting-choice")
                self.assertEqual(rows[-1]["lastFrame"], next_menu)
                self.assertEqual(rows[-1]["tracedFrames"], next_menu+1)
            self.assertNotEqual(first[-1]["sha256"], second[-1]["sha256"])
            if COMPARE:
                checked = self.launch("--check-reference", filename, "--dispatch", "--interactive", text="1\n")
                self.assertEqual(checked[-1]["sha256"], first[-1]["sha256"])
                invalid = self.launch("--check-reference", filename, "--dispatch", "--interactive", text="2\n", success=False)
                self.assertIn("reference differs", invalid[-1]["message"])

    def test_absent_live_choice(self):
        error = self.launch(*COMPARE, "--interactive", text="__absent__\n", success=False)[-1]
        self.assertEqual((error["run"], error["step"], error["frame"]), (1, 1, 175))
        self.assertEqual(error["menu"]["pc"], 90107)
        self.assertEqual(error["action"], {"labels": ["__absent__"]})
        self.assertEqual(error["prefix"]["compared"], bool(COMPARE))
        self.assertEqual(error["prefix"]["tracedFrames"], 176 if COMPARE else 0)

    def test_system_return_then_reentry(self):
        if not COMPARE:
            self.skipTest("Timed returns require a live reference to make the initial recording")
        check_assets(GAME)
        # Releasing fast-forward on the second path enters the voice decoder.
        for path, delay in (("0101", 38), ("010101", 12), ("010201", 15)):
            with self.subTest(path=path, delay=delay):
                self.check_system_return(path, delay)

    def check_system_return(self, path, delay):
        from journal import Journal, Session, check_receipts
        from timed import schedule
        buttons, returns = schedule(dict(buttons=path, returns=[[len(path)//2-1, delay]]))
        prefix, action, entry = buttons[:-2], buttons[-2], buttons[-1]
        with tempfile.TemporaryDirectory(dir=OUT) as directory:
            file = Path(directory)/"timed.db"
            for rewind, native in [(True, False), (False, False), (True, True)]:
                with closing(Journal(file, readonly=native, returns=returns)) as journal:
                    with Session(GAME, journal, checkpoints=rewind) as session:
                        for button in prefix:
                            session.advance(button)
                        if rewind:
                            session.checkpoint("save")
                            session.advance(action)
                            session.checkpoint("restore")
                            session.checkpoint("drop")
                        returned = session.advance(action)
                        self.assertEqual(returned["stop"]["kind"], "title")
                        self.assertEqual([e["stage"] for e in returned["return_events"]],
                                         ["return-input", "return-menu", "return-confirm", "return-title"])
                        next_stop = session.advance(entry)["stop"]
                        self.assertEqual((next_stop["kind"], next_stop["scene"], next_stop["line"]),
                                         ("menu", 17, 697))
                    check_receipts(journal.db, verify_lengths=True)
                    self.assertEqual(session.created, len(buttons)+1 if rewind and not native else 0)

    def test_media(self):
        result = self.launch(*COMPARE, "--media-check")
        self.assertEqual(result[-1]["status"], "media-tested")
        self.assertIn("movie-length 152818", result[-1]["events"])
        self.assertEqual(result[-1]["decodedFrames"], 7200)
        self.assertEqual(result[-1]["frameSha256"],
                         "108645604a811179014e69bd42a4b4864d0e9e5ac18aad0c7969573d3b21f622")

    def test_movie_rewind(self):
        if not COMPARE:
            self.skipTest("Reopening the desktop player after restore requires --compare")
        check_assets(GAME)
        with engine(GAME, True, False, media_check=True, epoch=1797420000, checkpoints=True) as process:
            observed = list(events(process))
        playback = ["movie-marker created", "movie-state 2", "movie-length 152818", "movie-marker removed"]
        self.assertEqual(observed, ["checkpoint save depth=1 frame=0", *playback,
                                    "checkpoint restore depth=1 frame=0", *playback,
                                    "checkpoint restore depth=1 frame=0", *playback,
                                    "checkpoint drop depth=0 frame=0"])

    def test_persistent_native_snapshot_matches_continuous_run_and_rejects_corruption(self):
        check_assets(GAME)
        with tempfile.TemporaryDirectory(dir=OUT) as directory:
            snap = Path(directory) / "menu2.sigsnap"
            # Continuous run across two menus with fixed epoch and dispatch tracing.
            full = self.launch("--epoch", "1797420000", "--dispatch", "1", "2")
            self.assertEqual(full[-1]["status"], "awaiting-choice")
            self.assertEqual(full[-1]["inputs"], 2)
            # Save a persistent disk snapshot at the first menu, exit, then resume in a fresh process.
            saved = self.launch("--epoch", "1797420000", "--save-state", str(snap))
            self.assertEqual(saved[-1]["status"], "awaiting-choice")
            self.assertTrue(snap.is_file() and snap.stat().st_size > 1024)
            resumed = self.launch("--load-state", str(snap), "--dispatch", "1", "2")
            self.assertEqual(resumed[-1]["status"], "awaiting-choice")
            self.assertEqual(resumed[-1]["lastFrame"], full[-1]["lastFrame"])
            # Compare every traced frame after the saved boundary bit-for-bit.
            saved_frame = saved[-1]["lastFrame"]
            full_tail = [row for row in full if row.get("event") == "frame" and row["frame"] > saved_frame]
            resumed_tail = [row for row in resumed if row.get("event") == "frame"]
            self.assertTrue(full_tail)
            self.assertEqual(resumed_tail, full_tail)
            # Negative control: corrupting a single byte in the snapshot must fail integrity check.
            corrupt = bytearray(snap.read_bytes())
            corrupt[len(corrupt) // 2] ^= 0xff
            snap.write_bytes(corrupt)
            bad = subprocess.run(
                [sys.executable, "-B", HERE / "probe.py", GAME, "--load-state", str(snap), "--json"],
                capture_output=True, text=True, encoding="utf-8",
            )
            self.assertNotEqual(bad.returncode, 0)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("game", type=Path)
    parser.add_argument("--compare", action="store_true", help="Check the Windows x86 image on the same inputs")
    args = parser.parse_args()
    GAME = args.game.resolve()
    COMPARE = ["--compare"] if args.compare else []
    unittest.main(argv=[sys.argv[0]])
