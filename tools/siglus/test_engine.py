"""Run the real menu, both first inputs and media lifecycle with local assets."""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from probe import EXE, HERE, OUT, SessionError, check_assets, compare_events, engine, events, fields, host_dir, native_host

EPOCH = 1797420000
GAME = None
COMPARE = []


def menu(rows):
    return next(fields(row) for row in rows if row.startswith("menu "))


def end(rows):
    return next(fields(row)["frame"] for row in reversed(rows) if row.startswith("frame="))


class EngineTests(unittest.TestCase):
    def setUp(self):
        if GAME is None:
            self.skipTest("Run test_engine.py with the local CLANNAD directory to exercise the engine")

    def launch(self, *options, text="", success=True, game=None):
        command = [sys.executable, "-B", HERE / "probe.py", game or GAME, "--epoch", "1797420000", "--json", *options]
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

    def replay(self, commands, *, banks=False, checkpoints=True):
        """Collect complete event sequences between successive input boundaries."""
        check_assets(GAME)
        with ExitStack() as stack:
            hosts = [stack.enter_context(engine(
                GAME, ref, True, epoch=EPOCH, dispatch=True, census=True,
                checkpoints=checkpoints, instructions="banks" if banks else None,
            )) for ref in ([False, True] if COMPARE else [False])]
            for host in hosts:
                host.stdin.writelines(f"{cmd}\n" for cmd in commands)
                host.stdin.close()
            stream = events(hosts[0])
            if COMPARE:
                stream = compare_events(stream, events(hosts[1]))
            stops, saved = [], []
            frame = None
            for cmd in [None, *commands]:
                if cmd in ("save", "restore", "drop"):
                    if cmd == "save":
                        saved.append(frame)
                    elif cmd == "restore":
                        frame = saved[-1]
                    else:
                        saved.pop()
                    self.assertEqual(next(stream), f"checkpoint {cmd} depth={len(saved)} frame={frame}")
                    continue
                rows = []
                for row in stream:
                    rows.append(row)
                    if row.startswith("frame="):
                        frame = fields(row)["frame"]
                    elif row.startswith("menu "):
                        for i in range(fields(row)["count"]):
                            option = next(stream)
                            self.assertTrue(option.startswith(f"option {i+1} enabled="))
                            rows.append(option)
                        break
                    elif row == "title-ready":
                        self.assertEqual(fields(rows[-2])["step"], frame)
                        break
                else:
                    self.fail(f"Missing input boundary after {cmd}")
                stops.append(rows)
            self.assertFalse(saved)
            self.assertEqual(list(stream), [] if rows[-1] == "title-ready" else ["awaiting choice"])
            directory = os.environ.get("SIGLUS_CHECKPOINT_DIR")
            if directory:
                for host in hosts:
                    self.assertFalse(any(Path(directory).glob(f"siglus-{host.pid}-*.tmp")))
            return stops

    def test_nested_resource_checkpoints(self):
        stops = self.replay(["save", 1]*6 + ["restore", "drop", 1]*6)
        self.assertEqual(stops[7:], stops[6:0:-1])
        frames = [fields(row) for stop in stops for row in stop if row.startswith("frame=")]
        self.assertEqual((len(frames), sum(f["fetches"] for f in frames)), (747, 2506876))
        for stop in stops:
            schedules = [fields(row)["frame"] for row in stop if row.startswith("schedule ")]
            self.assertEqual(schedules, [fields(row)["frame"] for row in stop if row.startswith("frame=")])

    def test_checkpoint_aba_rewind(self):
        _, _, first, second, repeated = self.replay([1, "save", 1, "restore", 2, "restore", 1, "drop"])
        self.assertNotEqual(first, second)
        self.assertEqual(first, repeated)

    def test_direct_bank_access_survives_rewind(self):
        stops = self.replay([1, "save", "restore", 2, "restore", 1, "restore", 2, "drop"], banks=True)
        self.assertEqual(stops[2], stops[4])
        for action, rows in zip((2, 1, 2), stops[2:]):
            fetches = sum(fields(row)["fetches"] for row in rows if row.startswith("frame="))
            accesses = [fields(row) for row in rows if row.startswith("instruction ")]
            previous = 0
            for item in accesses:
                self.assertLess(previous, item["ordinal"])
                previous = item["ordinal"]
                self.assertIn(item["opcode"], (5, 32))
                write = item["opcode"] == 32
                self.assertEqual(item["next"], item["pc"] + (13 if write else 1))
                self.assertEqual("argument" in item, write)
                if not write:
                    self.assertEqual(item["before"], item["after"])
            self.assertLess(previous, fetches)
            for line, pc, before in [(697, 90107, 0), (701, 90154, action-1)]:
                item = next(a for a in accesses if (a["scene"], a["line"], a["pc"]) == (17, line, pc))
                self.assertEqual((item["bank"], item["index"], item["before"], item["after"]),
                                 ("F", 1089, before, action-1))
                self.assertEqual(item.get("argument"), action-1 if line == 697 else None)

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
        path = bytes.fromhex("01020102010202010102020101010201020101010201010201010201010201020101020101020201020202010201010201010101010101010202020101")
        stops = self.replay([*path, "save", 1, 1, 2, "restore", "drop", 3])
        first, *reentries, exit_menu, alternate = stops[-5:]
        self.assertEqual(end(first), 3955)
        self.assertEqual(menu(first)["panel"], 1)
        for rows, frame in zip(reentries, (3961, 3967)):
            self.assertEqual(end(rows), frame)
            self.assertEqual(menu(rows), menu(first))
            sites = [row.split() for row in rows if row.startswith("site ")]
            self.assertEqual([int(r[2]) for r in sites if r[1] == "37" and r[4] == "1"][-3:], [95, 83, 84])
        self.assertEqual(menu(exit_menu)["line"], 1344)
        self.assertEqual(end(alternate), 4042)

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
        # Releasing fast-forward on the second path enters the voice decoder.
        for path, delay in (("0101", 38), ("010101", 12), ("010201", 15)):
            with self.subTest(path=path, delay=delay):
                *prefix, button, entry = bytes.fromhex(path)
                timed = f"{button}@{delay}"
                stops = self.replay([*prefix, "save", timed, "restore", "drop", timed, entry])
                before, first, returned, reentry = stops[-4:]
                self.assertEqual(first, returned)
                self.assertEqual(returned[-1], "title-ready")
                stages = [row for row in returned if row.startswith("return-")]
                self.assertEqual([row.split()[0] for row in stages],
                                 ["return-input", "return-menu", "return-confirm", "return-title"])
                frames = [fields(row)["frame"] for row in stages]
                self.assertEqual(frames[0], end(before) + delay)
                self.assertTrue(all(a < b for a, b in zip(frames, frames[1:])))
                self.assertEqual((menu(reentry)["scene"], menu(reentry)["line"]), (17, 697))
                clean = self.replay([*prefix, timed, entry], checkpoints=False)
                self.assertEqual(clean[-2:], [returned, reentry])

    def test_minimal_assets(self):
        def menus(rows):
            return [row for row in rows if row["event"] == "menu"]

        with tempfile.TemporaryDirectory(dir=OUT) as folder:
            root = Path(folder)
            game = root / "game"
            shutil.copytree(GAME / "dat", game / "dat")
            for name in (EXE, "SceneZH.pck", "GameexeZH.dat"):
                shutil.copyfile(GAME / name, game / name)

            snap = root / "menu.sigsnap"
            saved = self.launch("--save-state", snap, game=game)
            resumed = self.launch("--load-state", snap, "1", game=game)
            full = menus(self.launch("1"))
            self.assertEqual(len(full), 2)
            self.assertEqual([menus(saved)[0], menus(resumed)[-1]], full)

            # Neither explicit media checks nor a partial installation may use placeholders.
            self.launch("--media-check", game=game, success=False)
            (game / "g00").mkdir()
            self.launch(game=game, success=False)
            (game / "g00").rmdir()
            (game / "dat/config_table.dbs").unlink()
            self.launch(game=game, success=False)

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
