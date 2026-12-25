"""Flow mode, checkpoint, snapshot, and interactive handoff tests for probe.py."""

from contextlib import contextmanager, redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import probe
from probe import Emitter, Play, SessionError, compare_events, drive
from probe_test_helpers import ACTION, END, FULL, FakeProc, MENU, START, make_args, make_launch_args


class FlowAndSnapshotTests(unittest.TestCase):
    def test_flow_mode_emits_concise_audit_events_with_scene_names_and_variable_diffs(self):
        stream = [
            "scene-name 15 _system_title",
            "scene-name 23 seen0414",
            "scene-name 16 seen0415",
            "variable frame=0 scene=15 line=1 pc=0 bank=G index=0 value=0",
            "frame=0 scene=15 line=1 pc=0 calls=1 state=1 ctrl=1 wipe=-1",
            "title step=1 state=1 pc=0 active=-1 count=1 0(896,410,1120,456)",
            "title-ready",
            "frame=2 scene=23 line=10 pc=5 calls=1 state=1 ctrl=1 wipe=-1",
            "frame=3 scene=23 line=12 pc=8 calls=1 state=1 ctrl=1 wipe=-1",
            "prompt scene=23 line=53 messageScene=23 serial=100 What should I do?",
            *MENU,
            "choose 1 at 100,200",
            "frame=4 scene=16 line=1 pc=0 calls=1 state=1 ctrl=1 wipe=-1",
            "variable frame=5 scene=16 line=4 pc=3 bank=G index=0 value=1",
            *END,
        ]
        output = StringIO()
        sent = []
        with redirect_stdout(output):
            result = drive(iter(stream), sent.append, [FULL], make_args(guide=True, flow=True), Emitter(json=True))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(sent, [1, 1, None])
        rows = [json.loads(row) for row in output.getvalue().splitlines()]
        kinds = [r["event"] for r in rows]
        self.assertNotIn("frame", kinds)
        self.assertNotIn("choose", kinds)
        self.assertNotIn("prompt", kinds)
        menus = [r for r in rows if r["event"] == "menu"]
        self.assertEqual(len(menus), 1)
        self.assertEqual(menus[0]["sceneName"], "seen0414")
        self.assertEqual(menus[0]["prompt"], "What should I do?")
        picks = [r for r in rows if r["event"] == "pick"]
        self.assertEqual(picks[0], dict(event="pick", step=1, index=1, text="First", choice="example"))
        changes = [r for r in rows if r["event"] == "variable"]
        self.assertEqual(len(changes), 1)
        self.assertEqual((changes[0]["previous"], changes[0]["value"], changes[0]["sceneName"]), (0, 1, "seen0415"))
        scenes = [r["sceneName"] for r in rows if r["event"] == "scene"]
        self.assertEqual(scenes, ["_system_title", "seen0414", "seen0415", "_system_title"])

    def test_interactive_save_restore_drop_and_negative_controls(self):
        stream = [
            *START,
            *MENU,
            "checkpoint save depth=1 frame=1",
            "achievement-request scene=16 line=5 pc=9 key=ach_branch_a",
            "menu scene=24 line=99 pc=12 count=2",
            "option 1 enabled=1 BranchA1",
            "option 2 enabled=1 BranchA2",
            "checkpoint restore depth=1 frame=1",
            "checkpoint drop depth=0 frame=1",
            *END,
        ]
        sent = []
        output = StringIO()
        args = make_args(interactive=True, flow=True, checkpoints=True)
        with patch("builtins.input", side_effect=["save", "1", "restore", "drop", "2"]), redirect_stdout(output):
            result = drive(iter(stream), sent.append, [Play("manual", [], expect="ach_example")], args,
                           Emitter(json=True))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(sent, [1, "save", 1, "restore", "drop", 2, None])
        routes = [json.loads(r) for r in output.getvalue().splitlines() if '"event": "route"' in r]
        self.assertEqual(routes[0]["requests"], ["ach_example"])
        # Restore without an active checkpoint must fail.
        with patch("probe.sys.stdin.isatty", return_value=False), \
                patch("builtins.input", side_effect=["restore"]), redirect_stdout(StringIO()), \
                self.assertRaisesRegex(SessionError, "No active checkpoint"):
            drive(iter(START + MENU), lambda _: None, [Play("manual", [])],
                  make_args(interactive=True, checkpoints=True))

    def test_trace_rewinds_frame_position_but_counts_both_branches(self):
        args = make_args(trace=True, interactive=True, checkpoints=True)
        frame = START[0] + " stack=abcd"
        prefix = [frame, START[1].replace("step=1", "step=0"), "title-ready", *MENU,
                  "checkpoint save depth=1 frame=0", frame.replace("frame=0", "frame=1"), *MENU,
                  "checkpoint restore depth=1 frame=0", "checkpoint drop depth=0 frame=0"]

        def replay(number):
            rows = [*prefix, frame.replace("frame=0", f"frame={number}"), *MENU, "awaiting choice"]
            with redirect_stdout(StringIO()), \
                    patch("builtins.input", side_effect=["save", "1", "restore", "drop", "2", ""]):
                return drive(iter(rows), lambda _: None, [Play("manual", [])], args)

        self.assertEqual(replay(1)["tracedFrames"], 3)
        with self.assertRaisesRegex(SessionError, "Missing traced frame 1"):
            replay(2)

    def test_save_state_and_load_state_from_menu(self):
        with TemporaryDirectory() as root:
            snap = Path(root) / "mid.sigsnap"
            sent = []
            stream_save = [*START, *MENU, "checkpoint save-file depth=0 frame=1", "awaiting choice"]
            with redirect_stdout(StringIO()):
                res = drive(iter(stream_save), sent.append, [Play("manual", [])], make_args(save_state=snap))
            self.assertEqual(res["status"], "awaiting-choice")
            self.assertEqual(sent, [1, f"save-file {snap.resolve()}", None])
            # Loading a snapshot saved at a menu resumes without a preceding title-ready.
            sent_load = []
            with redirect_stdout(StringIO()):
                res2 = drive(iter([*MENU, *END]), sent_load.append,
                             [Play("manual", [2], expect="ach_example")], make_args(load_state=snap))
            self.assertEqual(res2["status"], "verified")
            self.assertEqual(sent_load, [2, None])

    def test_compare_forwards_scene_names_and_checkpoints_to_reference_host(self):
        calls = []

        @contextmanager
        def fake_engine(*args, **kwargs):
            calls.append((args, kwargs))
            rows = [
                "scene-name 15 _system_title",
                START[0] + " stack=abcd",
                START[1].replace("step=1", "step=0"),
                "title-ready",
                *MENU,
                "awaiting choice",
            ]
            yield FakeProc([f"{row}\n" for row in rows])

        with TemporaryDirectory() as root_dir:
            args = make_launch_args(Path(root_dir), checkpoints=True, compare=True)
            with patch("sys.platform", "win32"), \
                    patch.object(probe, "check_assets"), \
                    patch.object(probe, "engine", side_effect=fake_engine), \
                    redirect_stdout(StringIO()):
                probe.launch(args, Emitter())
        self.assertEqual(len(calls), 2)
        self.assertEqual([args[1] for args, _ in calls], [False, True])
        for _, kwargs in calls:
            self.assertTrue(kwargs["scene_names"])
            self.assertTrue(kwargs["checkpoints"])

    def test_interactive_timed_return_timeout_restores_checkpoint_without_deadlock(self):
        stream = [
            *START, *MENU,
            "checkpoint save depth=1 frame=1",
            "return-timeout scene=23 line=60 pc=9",
            "checkpoint restore depth=1 frame=1",
            *END,
        ]
        sent = []
        args = make_args(interactive=True, flow=True, checkpoints=True)
        with patch("builtins.input", side_effect=["save", "1@4", "2", ""]), redirect_stdout(StringIO()):
            result = drive(iter(stream), sent.append, [Play("manual", [], expect="ach_example")], args,
                           Emitter(json=True))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(sent, [1, "save", "1@4", "restore", 2, None])

    def test_flow_keeps_default_watches_when_explicit_watch_is_passed(self):
        captured = []

        @contextmanager
        def fake_engine(*args, **kwargs):
            captured.append(kwargs["watch"])
            yield FakeProc([f"{row}\n" for row in [*START, *MENU, "awaiting choice"]])

        with TemporaryDirectory() as root_dir:
            args = make_launch_args(Path(root_dir), watch=["F:128", "G:0"])
            with patch.object(probe, "check_assets"), \
                    patch.object(probe, "engine", side_effect=fake_engine), \
                    redirect_stdout(StringIO()):
                probe.launch(args, Emitter())
        self.assertEqual(len(captured), 1)
        self.assertIn("G:0", captured[0])
        self.assertIn("F:128", captured[0])
        self.assertEqual(captured[0].count("G:0"), 1)

    def test_until_stops_final_guide_run_at_menu_and_saves_snapshot(self):
        with TemporaryDirectory() as root:
            snap = Path(root) / "entry.sigsnap"
            sent = []
            args = make_args(guide=True, until="tomoyo_0020", save_state=snap)
            stream = [*START, *MENU, "checkpoint save-file depth=0 frame=1", "awaiting choice"]
            with redirect_stdout(StringIO()):
                res = drive(iter(stream), sent.append, [Play("tomoyo_0950", [])], args)
            self.assertEqual(res["status"], "awaiting-choice")
            self.assertEqual(sent, [1, f"save-file {snap.resolve()}", None])

    def test_interactive_final_title_allows_checkpoint_restore(self):
        stream = [
            *START, *MENU,
            "checkpoint save depth=1 frame=1",
            *END,
            "checkpoint restore depth=1 frame=1",
            *END,
        ]
        sent = []
        args = make_args(interactive=True, flow=True, checkpoints=True)
        with patch("builtins.input", side_effect=["save", "1", "restore", "2", ""]), redirect_stdout(StringIO()):
            res = drive(iter(stream), sent.append, [Play("manual", [])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, "save", 1, "restore", 2, None])

    def test_until_rejects_reaching_title_without_stopping_at_menu(self):
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "Reached title before --until"):
            drive(iter([*START, *MENU, *END]), lambda _: None, [Play("tomoyo_0950", [ACTION])],
                  make_args(guide=True, until="tomoyo_0950"))

    def test_guide_until_hands_off_to_interactive_at_target_menu(self):
        stream = [*START, *MENU, *MENU, "checkpoint save depth=1 frame=1", *END,
                  "checkpoint restore depth=1 frame=1", *END]
        sent = []
        args = make_args(guide=True, interactive=True, flow=True, checkpoints=True, until="target_menu")
        with patch("builtins.input", side_effect=["save", "1", "restore", "2", ""]), redirect_stdout(StringIO()):
            res = drive(iter(stream), sent.append, [Play("route", [ACTION])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, 1, "save", 1, "restore", 2, None])

    def test_guide_until_interactive_without_flow_accepts_number_and_label(self):
        stream = [*START, *MENU, *MENU, *MENU, *END]
        sent = []
        args = make_args(guide=True, interactive=True, flow=False, checkpoints=False, until="target_menu")
        with patch("builtins.input", side_effect=["2", "First"]), redirect_stdout(StringIO()):
            res = drive(iter(stream), sent.append, [Play("route", [ACTION])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, 1, 2, 1, None])

    def test_tty_interactive_reprompts_on_invalid_menu_and_title_input(self):
        stream = [*START, *MENU, "checkpoint save depth=1 frame=1", *END,
                  "checkpoint restore depth=1 frame=1", *END]
        sent = []
        out = StringIO()
        args = make_args(interactive=True, flow=True, checkpoints=True)
        with patch("sys.stdin.isatty", return_value=True), \
                patch("builtins.input", side_effect=["save", "9", "bad-label", "1", "bad-title", "restore", "2", ""]), \
                redirect_stdout(out):
            res = drive(iter(stream), sent.append, [Play("manual", [])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, "save", 1, "restore", 2, None])
        errors = [json.loads(r) for r in out.getvalue().splitlines() if '"event": "input-error"' in r]
        self.assertEqual(len(errors), 3)

    def test_tty_interactive_propagates_comparison_mismatch_during_checkpoint(self):
        traced_start = [START[0] + " stack=abcd", START[1].replace("step=1", "step=0"), "title-ready"]
        primary = [*traced_start, *MENU, "checkpoint save depth=1 frame=0"]
        reference = [*traced_start, *MENU, "checkpoint save depth=1 frame=1"]
        args = make_args(compare=True, interactive=True, flow=False, checkpoints=True)
        with patch("sys.stdin.isatty", return_value=True), \
                patch("builtins.input", side_effect=["save", ""]), \
                redirect_stdout(StringIO()), \
                self.assertRaisesRegex(SessionError, "x86 emitted"):
            drive(compare_events(primary, reference), lambda _: None, [Play("manual", [])], args)


if __name__ == "__main__":
    unittest.main()
