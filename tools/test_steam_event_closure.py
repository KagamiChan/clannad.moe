"""Event conditions must cover unseen alternatives, even at a merge."""
import json
import unittest

from pak_search import COPY, EXIT, MENU, SET, TEST, TRANSFER
from steam_events import ROOT, air_dead_registers, verify_bindings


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

    def test_air_liveness_preserves_reconverging_guards_copy_sources_and_carry(self):
        from air_graph import SAVE
        stop = (EXIT, None, 0)
        # Reconverging TEST at seen163+1 (both arms go to seen163+2) reads reg 19,
        # copied from carried reg 12019 which was copied from reg 19 in seen170.
        code = {
            ("seen170", 0): (MENU, (19, 2), 1),
            ("seen170", 1): (MENU, (50, 2), 2),
            ("seen170", 2): (COPY, (12019, 19), 3),
            ("seen170", 3): (TRANSFER, "seen241", 4),
            SAVE: stop,
            ("seen163", 0): (COPY, (19, 12019), 1),
            ("seen163", 1): (TEST, (19, "==", 1, 2), 2),
            ("seen163", 2): (MENU, (6001, 2), 3),
            ("seen163", 3): stop,
            ("seen700", 0): stop,
            ("seen800", 0): stop,
        }
        dead = air_dead_registers(code)
        # At seen170+1, reg 19 is live (read by COPY -> 12019 -> SAVE -> BIRD -> COPY -> TEST),
        # while reg 50 is dead (overwritten by seen170+1 itself and never read).
        self.assertNotIn(19, dead["seen170", 1])
        self.assertIn(50, dead["seen170", 1])

        # Both picks at seen163+2 hit the guard, so visit (any pick) matches the guard.
        valid = dict(menu="seen170+0", pick=1, visit="seen163+2", guard="seen163+1:True")
        verify_bindings("AIR", code, {"carry-guard": valid})
        wrong = dict(menu="seen170+1", pick=1, visit="seen163+2", guard="seen163+1:True")
        with self.assertRaisesRegex(ValueError, "carry-guard"):
            verify_bindings("AIR", code, {"carry-guard": wrong})
