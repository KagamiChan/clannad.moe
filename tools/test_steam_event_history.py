"""Test history-sensitive event witnesses at reconvergence."""
import json
import unittest

from pak_search import EXIT, JUMPS, MENU, TEST
from steam_events import ROOT, event_plans, plan


class EventHistoryTests(unittest.TestCase):
    def test_declining_initial_offer_does_not_skip_shared_scene(self):
        notes = json.loads((ROOT / "Kanon/notes.json").read_bytes())
        nodes = json.loads((ROOT / "Kanon/graph.json").read_bytes())["nodes"]
        program = json.loads((ROOT.parents[1] / "formal/Steam/Kanon.json").read_bytes())["program"]
        code = {(scene, pc): (op, arg, after) for scene, pc, op, arg, after in program}
        # Both branches meet before the cooking sequence in seen410 and
        # before the post-snowball conversation in seen420.
        for menu, jump, join in (
            ("seen410+65986", 67578, 70756),
            ("seen420+30192", 32606, 36660),
        ):
            scene, pc = menu.split("+")
            op, target, other = code[scene, jump]
            self.assertIn(op, JUMPS)
            self.assertEqual(target, join)
            self.assertFalse(any(s == scene and other <= i < join for s, i in code))
            self.assertIn((scene, int(pc)), code)
            note = notes[menu]
            self.assertEqual(len(note["title"]), 3)
            self.assertEqual(len(note["summary"]), 3)
            self.assertTrue(all(isinstance(t, str) and t.strip() for t in note["title"]))
            self.assertTrue(all(isinstance(t, str) and t.strip() for t in note["summary"]))
            self.assertEqual(len(note["options"]), len(nodes[menu]["options"]))
            for option in note["options"]:
                self.assertEqual(len(option), 3)
                self.assertTrue(all(isinstance(t, str) and t.strip() for t in option))

    def test_kanon_event_evidence_and_history_coverage(self):
        events = json.loads((ROOT / "Kanon/events.json").read_bytes())["events"]
        model = json.loads((ROOT.parents[1] / "formal/Steam/Kanon.json").read_bytes())
        plans = event_plans("Kanon")
        self.assertEqual(plans, json.loads((ROOT / "Kanon/event-goals.json").read_bytes()))
        self.assertIn("books-and-buns", events)
        self.assertIn("cake-recalled", events)
        self.assertIn("training-embrace", events)
        reachable = {f"{s}+{pc}:{arm}" for s, pc, op, _, _ in model["program"]
                     if op == TEST for arm in (True, False)} - set(model["with_carry"]["missing_guard_arms"])
        for name, e in events.items():
            self.assertIn(e["guard"], reachable, name)
            allowed = {1, 3} if name == "makoto-breakfast" else {2, 3} if name == "sayuri-past" else set(range(4))
            self.assertEqual({i for i in range(4) if name in plans[f"seen050/{i}"]}, allowed, name)

    def test_ordered_picks_and_path_exclusion(self):
        rows = [(("start", 1), [1, 1]), (("start", 2), [2, 2]),
                (("start", 3), [3, 3]), (("start", 4), [4, 4]), (("end", 0), [])]
        code = {key: (MENU if children else EXIT, None, 0) for key, children in rows}
        event = dict(menu="start+4", pick=0, prior=[["start+1", 1], ["start+3", 1]],
                     exclude=["start+2", 0])
        self.assertEqual(plan(code, rows, 0, event)["witness"],
                         [["start+1", 1], ["start+2", 1], ["start+3", 1], ["start+4", 0]])
        self.assertIsNone(plan(code, rows, 0, dict(event, prior=event["prior"][::-1])))
        self.assertIsNone(plan(code, rows, 0, dict(event, exclude=["start+1", 1])))

    def test_delayed_kanon_scenes(self):
        events = json.loads((ROOT / "Kanon/events.json").read_bytes())["events"]
        expected = {
            "quiet-prank-week": ("seen140+302966:True", {
                "seen090+267412": 1, "seen110+206122": 1, "seen120+252090": 0, "seen140+183112": 1}),
            "jam-at-breakfast": ("seen411+72082:False", {"seen130+8942": 1}),
            "landscape": ("seen420+117082:False", {"seen420+57856": 0}),
            "portrait": ("seen420+126274:False", {"seen420+57856": 1}),
            "second-taiyaki": ("seen080+156652:True", {"seen050+162444": 1, "seen080+156498": 0}),
        }
        for name, (arm, _) in expected.items():
            self.assertEqual(events[name]["guard"], arm)
        for plans in json.loads((ROOT / "Kanon/event-goals.json").read_bytes()).values():
            for name, (_, needed) in expected.items():
                picks = dict(plans[name]["witness"])
                self.assertTrue(needed.items() <= picks.items(), name)
                if name == "jam-at-breakfast":
                    self.assertIn("seen411+126388", picks)
            self.assertEqual(dict(plans["petition"]["witness"])["seen198+178342"], 1)
            self.assertIn("seen198+182060", dict(plans["petition"]["witness"]))
