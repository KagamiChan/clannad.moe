"""Event conditions must cover unseen alternatives, even at a merge."""
import json
import unittest

from pak_search import EXIT, MENU, SET, TEST
from steam_events import ROOT, verify_bindings


class EventClosureTests(unittest.TestCase):
    def test_hidden_counterexample(self):
        code = {("seen050", 0): (MENU, [1, 2], 1),
                ("seen050", 1): (MENU, [2, 2], 2),
                ("seen050", 2): (TEST, [1, "==", 1, 4], 3),
                ("seen050", 3): (TEST, [2, "==", 1, 4], 4),
                ("seen050", 4): (EXIT, None, 5)}
        claim = dict(menu="seen050+1", pick=1, guard="seen050+3:True")
        with self.assertRaisesRegex(ValueError, "hidden"):
            verify_bindings("Kanon", code, {"hidden": claim})
        claim["prior"] = [["seen050+0", 1]]
        verify_bindings("Kanon", code, {"hidden": claim})
        code["seen050", 0] = (SET, [1, 0], 1)
        with self.assertRaisesRegex(ValueError, "hidden"):
            verify_bindings("Kanon", code, {"hidden": claim})

    def test_no_unsupported_event(self):
        with self.assertRaisesRegex(ValueError, "Missing guard"):
            verify_bindings("AIR", {}, {"event": {"menu": "seen170+0", "pick": 1}})

    def test_indexed_events(self):
        for game in ("Kanon", "AIR"):
            model = json.loads((ROOT.parents[1] / "formal" / "Steam" / f"{game}.json").read_bytes())
            code = {(s, pc): (op, arg, after) for s, pc, op, arg, after in model["program"]}
            events = json.loads((ROOT / game / "events.json").read_bytes())["events"]
            verify_bindings(game, code, events)

    def test_false_dependencies_hidden_by_the_shortest_examples(self):
        for game, event, change in (
            ("Kanon", "portrait", {"prior": [["seen050+14070", 0]]}),
            ("AIR", "kitchen", {"exclude": ["seen170+28458", 1]}),
        ):
            model = json.loads((ROOT.parents[1] / "formal" / "Steam" / f"{game}.json").read_bytes())
            code = {(s, pc): (op, arg, after) for s, pc, op, arg, after in model["program"]}
            claim = json.loads((ROOT / game / "events.json").read_bytes())["events"][event]
            with self.assertRaisesRegex(ValueError, event):
                verify_bindings(game, code, {event: claim | change})
