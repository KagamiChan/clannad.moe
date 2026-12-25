"""Player driver, choice matching, and differential comparison tests for probe.py."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
import unittest
from unittest.mock import patch

from probe import (
    OUT, Emitter, Play, PlayerArguments, SessionError, compare_events, drive, host_dir, media_result, read_plays,
)
from probe_test_helpers import ACTION, DIALOG, END, FULL, MENU, START, make_args


class PlayerTests(unittest.TestCase):
    def test_isolated_build_stays_in_private_output(self):
        with patch.dict("os.environ", SIGLUS_BUILD="test-2"):
            self.assertEqual(host_dir(), OUT/"test-2")
        for value in ("..", "/tmp", "../x", "local/bin", "C:"):
            with patch.dict("os.environ", SIGLUS_BUILD=value), self.assertRaises(SessionError):
                host_dir()

    def replay(self, lines, plays=(FULL,), guide=True):
        sent = []
        args = make_args(guide=guide)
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
        with redirect_stdout(output):
            result = drive(iter(START+MENU+END), lambda _: None, [FULL], make_args(guide=True),
                           Emitter(json=True, summary=True))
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
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "current traced frame"):
            drive(iter([START[0]+" stack=abcd", *START[1:]]), lambda _: None, [FULL],
                  make_args(guide=True, trace=True))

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
        self.assertEqual(self.replay(unlocked+MENU+END, (play,))[0], [3, 1, None])

    def test_interactive_exact_label_and_end_of_input(self):
        sent = []
        with patch("builtins.input", side_effect=["Second", EOFError]), redirect_stdout(StringIO()):
            result = drive(iter(START+MENU+MENU+["awaiting choice"]), sent.append, [Play("manual", [])],
                           make_args(interactive=True))
        self.assertEqual(sent, [1, 2, None])
        self.assertEqual(result["status"], "awaiting-choice")

    def test_interactive_player_can_continue_from_the_same_title(self):
        sent = []
        args = make_args(choices=[], interactive=True, title=[1, 1], expect=["ach_example", "ach_example"])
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
        sent = []
        with redirect_stdout(output):
            drive(iter(START+[prompt]+MENU+END), sent.append, [FULL], make_args(guide=True), Emitter(json=True))
        observed = [json.loads(s) for s in output.getvalue().splitlines()]
        item = next(row for row in observed if row["event"] == "prompt")
        self.assertEqual(item["text"], "Words with spaces and a=b")
        self.assertEqual(item["serial"], 9)
        self.assertEqual(sent, [1, 1, None])

    def test_json_lines(self):
        output = StringIO()
        with redirect_stdout(output):
            drive(iter(START+MENU+END), lambda _: None, [FULL], make_args(guide=True), Emitter(json=True))
        events = [json.loads(row) for row in output.getvalue().splitlines()]
        self.assertEqual([e["event"] for e in events if e["event"] in ("menu", "guide", "route")],
                         ["menu", "guide", "route"])
        self.assertEqual(next(e for e in events if e["event"] == "menu")["options"][0]["text"], "First")

    def test_run_file_preserves_order_and_assertions(self):
        parser = PlayerArguments(fromfile_prefix_chars="@")
        for key in ("guide", "title", "expect"):
            parser.add_argument("--"+key, action="append", type=int if key == "title" else str)
        parser.set_defaults(choices=[], interactive=False)
        args = parser.parse_args(["@"+str(Path(__file__).with_name("school.args"))])
        plans = [[ACTION] for _ in args.guide]
        with patch("probe.subprocess.check_output", return_value=json.dumps(plans)):
            plays = read_plays(args)
        self.assertEqual([p.name for p in plays], args.guide)
        self.assertEqual([p.expect for p in plays], args.expect)
        self.assertTrue(all(p.expect and p.title > 0 for p in plays))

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
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "exhausted") as error:
            drive(iter(START+MENU+DIALOG+END), sent.append, [FULL], make_args(guide=True))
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
        with redirect_stdout(StringIO()), self.assertRaisesRegex(SessionError, "Missing dispatcher trace"):
            drive(iter([START[0]+" stack=abcd", *START[1:]]), lambda _: None, [FULL], make_args(dispatch=True))

    def test_differential_rejects_divergent_value_and_truncated_stream(self):
        for a, b in [(["frame=0 A=1"], ["frame=0 A=2"]), (START, START[:-1])]:
            with self.subTest(a=a), self.assertRaises(SessionError):
                list(compare_events(iter(a), iter(b)))


if __name__ == "__main__":
    unittest.main()
