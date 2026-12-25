"""History and language localization protocol tests for probe.py."""

from contextlib import redirect_stdout
from io import StringIO
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import probe
from probe import Emitter, Play, SessionError, compare_events, drive
from probe_test_helpers import END, MENU, START, make_args


class HistoryAndLanguageTests(unittest.TestCase):
    def play(self, stream, commands=(), **kwargs):
        args = make_args(interactive=bool(commands), flow=True, **kwargs)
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


if __name__ == "__main__":
    unittest.main()
