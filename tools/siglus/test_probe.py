"""Protocol tests, independent of the executable. Use --compare for engine tests."""

from contextlib import contextmanager, redirect_stdout
import json
from unittest.mock import patch
from pathlib import Path
from io import BytesIO, StringIO
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest

import probe
from probe import (
    Play, SessionError, PlayerArguments, compare_events, drive, Emitter, media_result, read_plays,
    check_events, record_events, reference_header, write_reference, host_dir, OUT,
)

START = [
    "frame=0 scene=15 line=1 pc=0 calls=1 state=1 ctrl=1 wipe=-1",
    "title step=1 state=1 pc=0 active=-1 count=1 0(896,410,1120,456)",
    "title-ready",
]
MENU = [
    "menu scene=23 line=54 pc=7 count=2",
    "option 1 enabled=1 First",
    "option 2 enabled=1 Second",
]
DIALOG = [
    "menu scene=8 line=139 pc=1846 count=2 dialog=6 control0=7(0,0,0,0) "
    "control1=14(484,490,624,530) control2=9(652,490,792,530) control3=8(0,0,0,0)",
    "option 1 enabled=1 dialog-left",
    "option 2 enabled=1 dialog-right",
]
END = ["achievement-request scene=16 line=5 pc=9 key=ach_example", *START]
ACTION = {"labels": ["First"], "choice": "example"}
FULL = Play("example", [ACTION], expect="ach_example")


class HistoryAndLanguageTests(unittest.TestCase):
    def play(self, stream, commands=(), **kwargs):
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                               interactive=bool(commands), flow=True, **kwargs)
        sent, output = [], StringIO()
        with patch("sys.stdin.isatty", return_value=False), patch("builtins.input", side_effect=commands), \
                redirect_stdout(output):
            drive(iter(stream), sent.append, [Play("manual", [])], args, Emitter(json=True))
        return sent, [json.loads(line) for line in output.getvalue().splitlines()]

    def test_history_at_stop_and_interactive_title(self):
        rows = ["history 23 51 A B\tExample one\t", "history 23 52 \tExample two\t", "history-end"]
        stream = ["scene-name 23 example", *START, *MENU, *rows]
        sent, events = self.play(stream, history=2)
        self.assertEqual(sent, [1, "history 2", None])
        history = [event for event in events if event["event"] == "history"]
        self.assertEqual(history[0], dict(event="history", scene=23, sceneName="example", line=51,
                                          speaker="A B", text="Example one", textLang="zh"))
        self.assertNotIn("speaker", history[1])
        sent, _ = self.play([*stream, *END, *rows, *rows], ["history", "1", "history 1000", ""], history=2)
        self.assertEqual(sent, [1, "history 20", 1, "history 2", "history 1000", None])

    def test_history_rejects_invalid_input_and_protocol(self):
        for command in ("history 0", "history 1001", "history -1", "history foo", "history 1 2"):
            with self.subTest(command=command), self.assertRaises(probe.InputError):
                self.play(START+MENU, [command])
        for response in ([], ["history 1 2 missing delimiter"], ["history 1 2 \ta\t"]*2):
            with self.assertRaises(SessionError):
                self.play(START+MENU+response, history=1)
        with self.assertRaises(SessionError):
            list(compare_events(["history 1 2 \ta\t"], ["history 1 2 \tb\t"]))

    def test_history_cli_conflicts(self):
        for flags in ("0", "1001", "2 --summary", "2 --record-reference a", "2 --check-reference a",
                      "2 --media-check", "2 --lang xx", "2 --english-dir a"):
            with self.subTest(flags=flags), patch("sys.argv", ["probe", ".", "--history", *flags.split()]), \
                    patch("sys.stderr", StringIO()), self.assertRaises(SystemExit) as error:
                probe.main()
            self.assertEqual(error.exception.code, 2)

    def test_localized_label_selects_live_index_and_keeps_rank(self):
        menu = [MENU[0]+" panel=1", MENU[1]+" Lv2", MENU[2]+" Master"]
        catalog = [dict(scene="example.ss", line=54, serial=str(i), zh=zh, text="Display"+str(i))
                   for i, zh in enumerate(("First", "Second"), 1)]
        start = ["scene-name 23 example", *START, *menu]
        with patch("probe.subprocess.check_output", return_value=json.dumps(catalog)):
            sent, events = self.play(start+END, ["Display2 Master"], lang="en")
            self.assertEqual(sent, [1, 2, None])
            self.assertEqual(next(e for e in events if e["event"] == "menu")["source"], "guide")
            pairs = ["japanese First\tLive1", "japanese Second\tLive2"]
            sent, _ = self.play(start+pairs+END, ["Live1 Lv2"], lang="ja")
            self.assertEqual(sent, [1, "japanese 1", "japanese 2", 1, None])
            with self.assertRaisesRegex(SessionError, "alignment"):
                self.play(start+pairs[::-1], lang="ja")

    def test_japanese_prompt_and_history_fallback(self):
        prompt = ["prompt scene=23 line=53 messageScene=23 serial=3 original"]
        rows = ["history 23 53 \toriginal\tlocalized", "history-end"]
        with patch("probe.subprocess.check_output", return_value="[]"):
            _, events = self.play(START+prompt+MENU+rows+["history 23 53 \toriginal\t", "history-end"],
                                  lang="ja", history=1)
        menu = next(e for e in events if e["event"] == "menu")
        self.assertEqual((menu["prompt"], menu["promptLang"]), ("localized", "ja"))
        self.assertEqual(events[-1]["textLang"], "zh")

    def test_english_script_checks_site_and_definition(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root/"english").mkdir()
            (root/"english/SEEN0001.org").write_text("select('A', 'B')\nselect_s('\\s{strS[4]}')", encoding="utf8")
            (root/"english/SEEN9070.org").write_text("strS[4] = 'C'", encoding="utf8")
            sites = dict(literal={"1": ["0001", 1, 1]}, dynamic={"0001": [42, 2, [["2", 1]]]})
            item = dict(scene="seen0001.ss", serial="1", index=0, line=10, text="B")
            self.assertEqual(probe.english_choice(root, sites, item), "B")
            item.update(serial="2", line=42, text="C")
            self.assertEqual(probe.english_choice(root, sites, item), "C")
            (root/"english/SEEN9070.org").write_text("strS[3] = 'C'", encoding="utf8")
            with self.assertRaisesRegex(SessionError, "mismatch"):
                probe.english_choice(root, sites, item)


class PlayerTests(unittest.TestCase):
    def test_isolated_build_stays_in_private_output(self):
        with patch.dict("os.environ", SIGLUS_BUILD="test-2"):
            self.assertEqual(host_dir(), OUT/"test-2")
        for value in ("..", "/tmp", "../x", "local/bin", "C:"):
            with patch.dict("os.environ", SIGLUS_BUILD=value), self.assertRaises(SessionError):
                host_dir()

    def replay(self, lines, plays=(FULL,), guide=True):
        sent = []
        args = SimpleNamespace(guide=guide, compare=False, dispatch=False, trace=False, interactive=False)
        with redirect_stdout(StringIO()):
            result = drive(iter(lines), sent.append, plays, args)
        return sent, result

    def test_correct_and_consecutive(self):
        sent, result = self.replay(START+MENU+END+MENU+END, (FULL, FULL))
        self.assertEqual(sent, [1, 1, 1, 1, None])
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["runs"], 2)
        self.assertEqual(result["inputs"], 2)

    def test_summary_retains_outcomes_without_menu_text(self):
        output = StringIO()
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False, interactive=False)
        with redirect_stdout(output):
            result = drive(iter(START+MENU+END), lambda _: None, [FULL], args, Emitter(json=True, summary=True))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(result["inputs"], 1)
        self.assertNotIn("First", output.getvalue())
        self.assertIn("ach_example", output.getvalue())

    def test_sparse_output_uses_actionable_title_frame(self):
        end = [END[0], "frame=91 scene=15 line=1 pc=0 calls=1 state=1 ctrl=1 wipe=-1",
               "title step=101 state=1 pc=0 active=-1 count=1 0(0,0,1,1)", "title-ready"]
        _, result = self.replay(START+MENU+end)
        self.assertEqual(result["lastFrame"], 101)

    def test_trace_must_include_actionable_title_frame(self):
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=True, interactive=False)
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "current traced frame"):
            drive(iter([START[0]+" stack=abcd", *START[1:]]), lambda _: None, [FULL], args)

    def test_title_click_is_never_a_guide_choice(self):
        with self.assertRaisesRegex(SessionError, "Title button 2 is absent"):
            self.replay(START, (Play("missing", [ACTION], title=2),))

    def test_locked_after_story_never_clicks_the_replacement_button(self):
        locked = [START[0], "title step=1 state=1 pc=0 active=-1 count=3 "
                  "12(896,410,1120,456) 13(952,464,1072,510) 11(912,518,1104,564)", "title-ready"]
        play = Play("after", [ACTION], title=3)
        with self.assertRaisesRegex(SessionError, "story entry is absent") as failed:
            self.replay(locked, (play,))
        self.assertEqual(failed.exception.details["step"], 0)
        unlocked = [locked[0], locked[1].replace("912,518,1104", "864,518,1160"), locked[2]]
        self.assertEqual(self.replay(unlocked+MENU+END, (play,))[0], [3,1,None])

    def test_interactive_exact_label_and_end_of_input(self):
        sent = []
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False, interactive=True)
        with patch("builtins.input", side_effect=["Second", EOFError]), redirect_stdout(StringIO()):
            result = drive(iter(START+MENU+MENU+["awaiting choice"]), sent.append, [Play("manual", [])], args)
        self.assertEqual(sent, [1, 2, None])
        self.assertEqual(result["status"], "awaiting-choice")

    def test_interactive_player_can_continue_from_the_same_title(self):
        sent = []
        args = SimpleNamespace(guide=False, choices=[], compare=False, dispatch=False, trace=False, interactive=True,
                               title=[1, 1], expect=["ach_example", "ach_example"])
        with patch("builtins.input", side_effect=["Second", "1"]), redirect_stdout(StringIO()):
            result = drive(iter(START+MENU+END+MENU+END), sent.append, read_plays(args), args)
        self.assertEqual(sent, [1, 2, 1, 1, None])
        self.assertEqual(result["runs"], 2)
        self.assertEqual(result["status"], "verified")

    def test_choice_failure_exposes_the_current_menu_and_player_action(self):
        action = {"labels": ["Absent"], "choice": "missing"}
        with self.assertRaises(SessionError) as error:
            self.replay(START+MENU+END+MENU, (FULL, Play("bad", [action])))
        details = error.exception.details
        self.assertEqual([details[k] for k in ("name", "run", "step")], ["bad", 2, 1])
        self.assertEqual(details["action"], action)
        self.assertEqual(details["menu"]["pc"], 7)
        self.assertEqual(details["prefix"]["records"], len(START+MENU+END+MENU))
        self.assertFalse(details["prefix"]["compared"])
        self.assertEqual(details["menu"]["options"][0]["text"], "First")

    def test_prompt_text_is_never_a_choice_or_protocol_data(self):
        prompt = "prompt scene=6 line=12 messageScene=6 serial=9 Words with spaces and a=b"
        output = StringIO()
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False, interactive=False)
        sent = []
        with redirect_stdout(output):
            drive(iter(START+[prompt]+MENU+END), sent.append, [FULL], args, Emitter(json=True))
        observed = [json.loads(s) for s in output.getvalue().splitlines()]
        item = next(row for row in observed if row["event"] == "prompt")
        self.assertEqual(item["text"], "Words with spaces and a=b")
        self.assertEqual(item["serial"], 9)
        self.assertEqual(sent, [1, 1, None])

    def test_json_lines(self):
        output = StringIO()
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False, interactive=False)
        with redirect_stdout(output):
            drive(iter(START+MENU+END), lambda _: None, [FULL], args, Emitter(json=True))
        events = [json.loads(row) for row in output.getvalue().splitlines()]
        self.assertEqual([e["event"] for e in events if e["event"] in ("menu", "guide", "route")],
                         ["menu", "guide", "route"])
        self.assertEqual(next(e for e in events if e["event"] == "menu")["options"][0]["text"], "First")

    def test_run_file_preserves_order_and_assertions(self):
        parser = PlayerArguments(fromfile_prefix_chars="@")
        for key in ("guide", "title", "expect"):
            parser.add_argument("--"+key, action="append", type=int if key=="title" else str)
        parser.set_defaults(choices=[], interactive=False)
        args = parser.parse_args(["@"+str(Path(__file__).with_name("school.args"))])
        plans = [[ACTION] for _ in args.guide]
        with patch("probe.subprocess.check_output", return_value=json.dumps(plans)):
            plays = read_plays(args)
        self.assertEqual([p.name for p in plays], args.guide)
        self.assertEqual([p.expect for p in plays], args.expect)
        self.assertTrue(all(p.expect and p.title>0 for p in plays))

    def test_previous_achievement_cannot_satisfy_next_run(self):
        with self.assertRaisesRegex(SessionError, "expected ach_example"):
            self.replay(START+MENU+END+MENU+START, (FULL, FULL))

    def test_live_variable_must_change_this_run_and_persist_to_title(self):
        zero = "variable frame=0 scene=1 line=3 pc=4 bank=G index=6 value=0"
        one = "variable frame=5 scene=1 line=3 pc=6 bank=G index=6 value=1"
        play = Play("example", [ACTION], expect="G:6=1")
        _, result = self.replay([zero]+START+MENU+[one]+START, (play,))
        self.assertEqual(result["status"], "verified")
        for lines in ([one]+START+MENU+START, [zero]+START+MENU+[one, zero]+START,
                      START+MENU+[one]+START, [zero]+START+MENU+START):
            with self.subTest(lines=lines), self.assertRaisesRegex(SessionError, "expected a transition"):
                self.replay(lines, (play,))
        with self.assertRaisesRegex(SessionError, "expected a transition"):
            self.replay([zero]+START+MENU+[one]+START+MENU+START, (play, play))

    def test_all_requested_outcomes_must_occur_in_the_same_run(self):
        zero = "variable frame=0 scene=1 line=3 pc=4 bank=G index=6 value=0"
        one = "variable frame=5 scene=1 line=3 pc=6 bank=G index=6 value=1"
        play = Play("both", [ACTION], expect="ach_example+G:6=1")
        _, result = self.replay([zero]+START+MENU+[one]+END, (play,))
        self.assertEqual(result["status"], "verified")
        with self.assertRaisesRegex(SessionError, "expected ach_example"):
            self.replay([zero]+START+MENU+[one]+START, (play,))
        with self.assertRaisesRegex(SessionError, "expected a transition"):
            self.replay([zero]+START+MENU+END, (play,))
        with self.assertRaisesRegex(SessionError, "Expected an achievement"):
            self.replay([zero]+START+MENU+END, (Play("bad", [ACTION], expect="ach_example+"),))

    def test_guide_exhausted_at_live_menu(self):
        with self.assertRaisesRegex(SessionError, "exhausted"):
            self.replay(START+MENU+MENU)

    def test_story_confirmation_requires_a_distinct_player_action(self):
        sent = []
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False, interactive=False)
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "exhausted") as error:
            drive(iter(START+MENU+DIALOG+END), sent.append, [FULL], args)
        self.assertEqual(sent, [1, 1])
        self.assertEqual(error.exception.details["menu"]["dialog"], 6)
        self.assertEqual(error.exception.details["step"], 2)
        for i, button in enumerate(("dialog-left", "dialog-right"), 1):
            answer = {"labels": [button], "choice": button}
            play = Play("confirm", [ACTION, answer], expect="ach_example")
            self.assertEqual(self.replay(START+MENU+DIALOG+END, (play,))[0], [1, 1, i, None])
        with self.assertRaisesRegex(SessionError, "enabled matches"):
            self.replay(START+DIALOG+END)

    def test_dialog_comparison_includes_control_identity_and_rectangles(self):
        for change in (DIALOG[0].replace("14(", "11("), DIALOG[0].replace("624,", "623,")):
            with self.assertRaisesRegex(SessionError, "control1"):
                list(compare_events(DIALOG, [change, *DIALOG[1:]]))

    def test_unconsumed_actions(self):
        with self.assertRaisesRegex(SessionError, "0/1 inputs"):
            self.replay(START+END)

    def test_missing_title_even_if_request_was_observed(self):
        with self.assertRaisesRegex(SessionError, "before the next"):
            self.replay(START+MENU+END[:1])

    def test_partial_manual_input_is_not_a_completed_route(self):
        sent, result = self.replay(START+MENU+["awaiting choice"], (Play("manual", []),), False)
        self.assertEqual(sent, [1, None])
        self.assertEqual(result["status"], "awaiting-choice")

    def test_generic_return_to_title_is_not_verification(self):
        _, result = self.replay(START+MENU+START, (Play("no-assertion", [ACTION]),))
        self.assertEqual(result["status"], "returned-to-title")

    def test_missing_ambiguous_and_disabled(self):
        for values in [["Missing", "Second"], ["First", "First"], ["First", "Second"]]:
            rows = [MENU[0], f"option 1 enabled={int(values[0] == values[1])} {values[0]}",
                    f"option 2 enabled=1 {values[1]}"]
            with self.subTest(values=values), self.assertRaisesRegex(SessionError, "enabled matches"):
                self.replay(START+rows+END)

    def test_disabled_number(self):
        with self.assertRaisesRegex(SessionError, "disabled choice"):
            self.replay(START+MENU[:2]+["option 2 enabled=0 Second"], (Play("manual", [2]),), False)

    def test_live_ranks_only_qualify_a_unique_enabled_panel_action(self):
        panel = [MENU[0]+" panel=1", MENU[1]+" Lv2", MENU[2]+" Lv1"]
        self.assertEqual(self.replay(START+panel+END)[0], [1, 1, None])
        master = [panel[0], MENU[1]+" Master", panel[2]]
        self.assertEqual(self.replay(START+master+END)[0], [1, 1, None])
        for rows in ([MENU[0], *panel[1:]], [panel[0], panel[1]+" other", panel[2]],
                     [MENU[0], *master[1:]], [panel[0], master[1]+"y", panel[2]],
                     [*master[:2], "option 2 enabled=1 First Lv2"],
                     [panel[0], "option 1 enabled=0 First Lv2", panel[2]],
                     [*panel[:2], "option 2 enabled=1 First Lv3"]):
            with self.subTest(rows=rows), self.assertRaisesRegex(SessionError, "enabled matches"):
                self.replay(START+rows+END)
        with self.assertRaisesRegex(SessionError, "Lv2"):
            list(compare_events(iter(panel), iter([panel[0], MENU[1]+" Lv3", panel[2]])))

    def test_media_rejects_short_and_duplicated_frames(self):
        row = "movie-omv frame=0 frames=7200 duration=240000 digest=0123456789abcdef"
        with self.assertRaisesRegex(SessionError, "Expected 7200 OMV frames, got 1"):
            media_result([row], False)
        with self.assertRaisesRegex(SessionError, "Expected OMV frame 1"):
            media_result([row, row], False)

    def test_comparison_rejects_a_changed_fetch_even_at_the_same_final_pc(self):
        trace = "frame=0 pc=30 stack=abcd fetches=3 dispatch="
        with self.assertRaisesRegex(SessionError, "dispatch"):
            list(compare_events([trace+"1111"], [trace+"2222"]))
        with self.assertRaisesRegex(SessionError, "instruction"):
            list(compare_events(["instruction pc=22", trace+"1111"], ["instruction pc=23", trace+"1111"]))

    def test_missing_dispatch_data_cannot_satisfy_a_fetch_comparison(self):
        args = SimpleNamespace(guide=False, compare=False, dispatch=True, trace=False, interactive=False)
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "Missing dispatcher trace"):
            drive(iter([START[0]+" stack=abcd", *START[1:]]), lambda _: None, [FULL], args)

    def test_differential_rejects_divergent_value_and_truncated_stream(self):
        for a, b in [(["frame=0 A=1"], ["frame=0 A=2"]), (START, START[:-1])]:
            with self.subTest(a=a), self.assertRaises(SessionError):
                list(compare_events(iter(a), iter(b)))


class ReferenceTests(unittest.TestCase):
    def setUp(self):
        self.rows = ["frame=0 A=1", "option 1 enabled=1 Unique label", "frame=1 A=2"]
        self.digests = bytearray()
        self.assertEqual(list(record_events(self.rows, self.digests)), self.rows)

    def test_round_trip_does_not_record_text_or_overwrite(self):
        with TemporaryDirectory() as root:
            file = Path(root) / "session.sigref"
            write_reference(file, 123, False, self.digests)
            with self.assertRaises(FileExistsError):
                write_reference(file, 456, True, self.digests)
            data = file.read_bytes()
        self.assertNotIn(b"Unique label", data)
        source = BytesIO(data)
        self.assertEqual(reference_header(source, None, False), (123, 3, ()))
        self.assertEqual(list(check_events(self.rows, source, 3)), self.rows)
        for epoch, prompt in ((124, False), (None, True)):
            with self.assertRaises(SessionError):
                reference_header(BytesIO(data), epoch, prompt)

    def test_watch_list_round_trips_and_v1_references_remain_readable(self):
        with TemporaryDirectory() as root:
            file = Path(root) / "watched.sigref"
            write_reference(file, 123, False, self.digests, dispatch=True, watch=("F:613", "G:35"))
            data = file.read_bytes()
        source = BytesIO(data)
        self.assertEqual(reference_header(source, None, False, True), (123, 3, ("F:613", "G:35")))
        self.assertEqual(list(check_events(self.rows, source, 3)), self.rows)
        # Legacy SL6751v1 files without embedded watch metadata still validate.
        import struct
        v1 = struct.pack("<8sIBI", b"SL6751v1", 123, 2, 3) + bytes(self.digests)
        v1_source = BytesIO(v1)
        self.assertEqual(reference_header(v1_source, None, False, True), (123, 3, None))
        self.assertEqual(list(check_events(self.rows, v1_source, 3)), self.rows)
        # Corrupt or invalid watch entries are rejected.
        bad = struct.pack("<8sIBIH", b"SL6751v2", 123, 0, 3, 5) + b"BAD:!" + bytes(self.digests)
        with self.assertRaisesRegex(SessionError, "watch list"):
            reference_header(BytesIO(bad), None, False)

    def test_dispatch_witness_requires_the_same_fetch_coverage(self):
        with TemporaryDirectory() as root:
            file = Path(root) / "session.sigref"
            write_reference(file, 123, False, self.digests, dispatch=True)
            data = file.read_bytes()
        self.assertEqual(reference_header(BytesIO(data), None, False, True), (123, len(self.rows), ()))
        with self.assertRaisesRegex(SessionError, "dispatch"):
            reference_header(BytesIO(data), None, False)

    def test_wrong_branch_and_changed_menu_are_rejected(self):
        for index in (0, 1, 2):
            changed = self.rows.copy()
            changed[index] += "!"
            with self.subTest(index=index), self.assertRaisesRegex(SessionError, f"record #{index+1}"):
                list(check_events(changed, BytesIO(self.digests), 3))

    def test_truncated_and_extra_records_fail(self):
        for data, count in ((self.digests[:-1], 3), (self.digests+b"!", 3),
                            (self.digests, 4), (self.digests, 2)):
            with self.subTest(length=len(data), count=count), self.assertRaises(SessionError):
                list(check_events(self.rows, BytesIO(data), count))
        for data in (b"", bytes(32)):
            with self.assertRaises(SessionError):
                reference_header(BytesIO(data), None, False)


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
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False,
                               interactive=False, flow=True)
        with redirect_stdout(output):
            result = drive(iter(stream), sent.append, [FULL], args, Emitter(json=True))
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
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                               interactive=True, flow=True, checkpoints=True)
        with patch("builtins.input", side_effect=["save", "1", "restore", "drop", "2"]), \
                redirect_stdout(output):
            result = drive(iter(stream), sent.append, [Play("manual", [], expect="ach_example")], args, Emitter(json=True))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(sent, [1, "save", 1, "restore", "drop", 2, None])
        routes = [json.loads(r) for r in output.getvalue().splitlines() if '"event": "route"' in r]
        self.assertEqual(routes[0]["requests"], ["ach_example"])
        # Restore without an active checkpoint must fail.
        args_bad = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                                   interactive=True, checkpoints=True)
        with patch("probe.sys.stdin.isatty", return_value=False), \
                patch("builtins.input", side_effect=["restore"]), redirect_stdout(StringIO()), \
                self.assertRaisesRegex(SessionError, "No active checkpoint"):
            drive(iter(START + MENU), lambda _: None, [Play("manual", [])], args_bad)

    def test_trace_rewinds_frame_position_but_counts_both_branches(self):
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=True,
                               interactive=True, checkpoints=True)
        frame = START[0] + " stack=abcd"
        prefix = [frame, START[1].replace("step=1", "step=0"), "title-ready", *MENU,
                  "checkpoint save depth=1 frame=0", frame.replace("frame=0", "frame=1"), *MENU,
                  "checkpoint restore depth=1 frame=0", "checkpoint drop depth=0 frame=0"]

        def replay(number):
            rows = [*prefix, frame.replace("frame=0", f"frame={number}"), *MENU, "awaiting choice"]
            with redirect_stdout(StringIO()), patch("builtins.input", side_effect=["save", "1", "restore", "drop", "2", ""]):
                return drive(iter(rows), lambda _: None, [Play("manual", [])], args)

        self.assertEqual(replay(1)["tracedFrames"], 3)
        with self.assertRaisesRegex(SessionError, "Missing traced frame 1"):
            replay(2)

    def test_save_state_and_load_state_from_menu(self):
        with TemporaryDirectory() as root:
            snap = Path(root) / "mid.sigsnap"
            sent = []
            args_save = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                                        interactive=False, save_state=snap)
            stream_save = [*START, *MENU, "checkpoint save-file depth=0 frame=1", "awaiting choice"]
            with redirect_stdout(StringIO()):
                res = drive(iter(stream_save), sent.append, [Play("manual", [])], args_save)
            self.assertEqual(res["status"], "awaiting-choice")
            self.assertEqual(sent, [1, f"save-file {snap.resolve()}", None])
            # Loading a snapshot saved at a menu resumes without a preceding title-ready.
            sent_load = []
            args_load = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                                        interactive=False, load_state=snap)
            stream_load = [*MENU, *END]
            with redirect_stdout(StringIO()):
                res2 = drive(iter(stream_load), sent_load.append, [Play("manual", [2], expect="ach_example")], args_load)
            self.assertEqual(res2["status"], "verified")
            self.assertEqual(sent_load, [2, None])

    def test_compare_forwards_scene_names_and_checkpoints_to_reference_host(self):
        calls = []

        class FakeProc:
            def __init__(self, lines):
                self.stdout = iter(lines)
                self.stdin = StringIO()

            def wait(self, timeout=None):
                return 0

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
            args = SimpleNamespace(
                game=Path(root_dir), choices=[], title=None, guide=None, expect=None,
                interactive=False, prompt=False, flow=True, checkpoints=True,
                save_state=None, load_state=None, summary=False, json=False,
                instructions=None, watch=[], dispatch=False, trace=False, epoch=1,
                media_check=False, reference=False, compare=True,
                record_reference=None, check_reference=None,
            )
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
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                               interactive=True, flow=True, checkpoints=True)
        with patch("builtins.input", side_effect=["save", "1@4", "2", ""]), redirect_stdout(StringIO()):
            result = drive(iter(stream), sent.append, [Play("manual", [], expect="ach_example")], args, Emitter(json=True))
        self.assertEqual(result["status"], "verified")
        self.assertEqual(sent, [1, "save", "1@4", "restore", 2, None])

    def test_flow_keeps_default_watches_when_explicit_watch_is_passed(self):
        captured = []

        class FakeProc:
            def __init__(self, lines):
                self.stdout = iter(lines)
                self.stdin = StringIO()

            def wait(self, timeout=None):
                return 0

        @contextmanager
        def fake_engine(*args, **kwargs):
            captured.append(kwargs["watch"])
            yield FakeProc([f"{row}\n" for row in [*START, *MENU, "awaiting choice"]])

        with TemporaryDirectory() as root_dir:
            args = SimpleNamespace(
                game=Path(root_dir), choices=[], title=None, guide=None, expect=None,
                interactive=False, prompt=False, flow=True, checkpoints=False,
                save_state=None, load_state=None, summary=False, json=False,
                instructions=None, watch=["F:128", "G:0"], dispatch=False, trace=False, epoch=1,
                media_check=False, reference=False, compare=False,
                record_reference=None, check_reference=None,
            )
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
            args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False,
                                   interactive=False, until="tomoyo_0020", save_state=snap)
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
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                               interactive=True, flow=True, checkpoints=True)
        with patch("builtins.input", side_effect=["save", "1", "restore", "2", ""]), redirect_stdout(StringIO()):
            res = drive(iter(stream), sent.append, [Play("manual", [])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, "save", 1, "restore", 2, None])

    def test_until_rejects_reaching_title_without_stopping_at_menu(self):
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False,
                               interactive=False, until="tomoyo_0950")
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "Reached title before --until"):
            drive(iter([*START, *MENU, *END]), lambda _: None, [Play("tomoyo_0950", [ACTION])], args)

    def test_guide_until_hands_off_to_interactive_at_target_menu(self):
        stream = [*START, *MENU, *MENU, "checkpoint save depth=1 frame=1", *END,
                  "checkpoint restore depth=1 frame=1", *END]
        sent = []
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False,
                               interactive=True, flow=True, checkpoints=True, until="target_menu")
        with patch("builtins.input", side_effect=["save", "1", "restore", "2", ""]), redirect_stdout(StringIO()):
            res = drive(iter(stream), sent.append, [Play("route", [ACTION])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, 1, "save", 1, "restore", 2, None])

    def test_guide_until_interactive_without_flow_accepts_number_and_label(self):
        stream = [*START, *MENU, *MENU, *MENU, *END]
        sent = []
        args = SimpleNamespace(guide=True, compare=False, dispatch=False, trace=False,
                               interactive=True, flow=False, checkpoints=False, until="target_menu")
        with patch("builtins.input", side_effect=["2", "First"]), redirect_stdout(StringIO()):
            res = drive(iter(stream), sent.append, [Play("route", [ACTION])], args, Emitter(json=True))
        self.assertEqual(res["status"], "returned-to-title")
        self.assertEqual(sent, [1, 1, 2, 1, None])

    def test_tty_interactive_reprompts_on_invalid_menu_and_title_input(self):
        stream = [*START, *MENU, "checkpoint save depth=1 frame=1", *END,
                  "checkpoint restore depth=1 frame=1", *END]
        sent = []
        out = StringIO()
        args = SimpleNamespace(guide=False, compare=False, dispatch=False, trace=False,
                               interactive=True, flow=True, checkpoints=True)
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
        args = SimpleNamespace(guide=False, compare=True, dispatch=False, trace=False,
                               interactive=True, flow=False, checkpoints=True)
        with patch("sys.stdin.isatty", return_value=True), \
                patch("builtins.input", side_effect=["save", ""]), \
                redirect_stdout(StringIO()), \
                self.assertRaisesRegex(SessionError, "x86 emitted"):
            drive(compare_events(primary, reference), lambda _: None, [Play("manual", [])], args)


if __name__ == "__main__":
    unittest.main()
