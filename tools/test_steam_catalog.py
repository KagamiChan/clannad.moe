"""The publication graph must agree with all reachable model contexts."""
import json
from pathlib import Path
import unittest

from steam_catalog import verify_graph

ROOT = Path(__file__).resolve().parents[1]


def catalog(game):
    return json.loads((ROOT / "data" / "steam" / game / "graph.json").read_bytes())


class GraphTests(unittest.TestCase):
    def test_graphs(self):
        for game, counts in (("AIR", (123, 264, 15)), ("Kanon", (163, 330, 11))):
            with self.subTest(game=game):
                self.assertEqual(verify_graph(game, catalog(game)), counts)

    def test_inverted_gate(self):
        graph = catalog("AIR")
        node = graph["nodes"]["gate/seen203+1384/0"]
        node["yes"], node["no"] = node["no"], node["yes"]
        with self.assertRaisesRegex(ValueError, "Wrong condition"):
            verify_graph("AIR", graph)

    def test_shortcut(self):
        graph = catalog("AIR")
        graph["nodes"]["seen163+9072"]["options"][0] = "seen800+115280"
        with self.assertRaises(ValueError):
            verify_graph("AIR", graph)

    def test_wrong_exit(self):
        graph = catalog("AIR")
        graph["nodes"]["seen800+115280"]["marker"] = 4
        with self.assertRaisesRegex(ValueError, "Wrong terminal"):
            verify_graph("AIR", graph)

    def test_missing_prior_choice(self):
        graph = catalog("AIR")
        graph["nodes"]["gate/seen203+1384/0"]["test"] = ["not", ["picked", "seen190+183028", 1]]
        with self.assertRaises(ValueError):
            verify_graph("AIR", graph)

    def test_invalid_history_reference(self):
        graph = catalog("AIR")
        gate = graph["nodes"]["gate/seen203+1384/0"]
        gate["test"] = ["or", gate["test"], ["picked", "seen999+0", 0]]
        with self.assertRaisesRegex(ValueError, "Unknown menu"):
            verify_graph("AIR", graph)

    def test_direct_bird_gate(self):
        from steam_catalog import passes
        test = catalog("AIR")["nodes"]["gate/seen203+1384/0"]["test"]
        self.assertIs(passes(test, {}, 0, 1), True)
        self.assertIs(passes(test, {}, 0, 0), False)
        self.assertIsNone(passes(test, {}, 0, None))
        self.assertIs(passes(test, {"seen190+183028": 0}, 0, None), True)
        self.assertIs(passes(test, {"seen190+183028": 1}, 0, None), False)

    def test_standalone_bird_plans(self):
        from steam_catalog import passes
        graph = catalog("AIR")
        for filename in ("goals.json", "event-goals.json"):
            plans = json.loads((ROOT / "data/steam/AIR" / filename).read_bytes())
            for history in (0, 1):
                for target, plan in plans[f"seen163/{history}"].items():
                    picks = {}
                    at = graph["entries"]["seen163"]
                    for menu, option in [*plan["witness"], (plan.get("exit", target), None)]:
                        while "test" in (gate := graph["nodes"][at]):
                            arm = passes(gate["test"], picks, 0, history)
                            self.assertIsNotNone(arm)
                            at = gate["yes" if arm else "no"]
                        self.assertEqual(at, menu, (target, history))
                        if option is None:
                            break
                        picks[menu] = option
                        at = graph["nodes"][menu]["options"][option]
                    self.assertEqual(at, plan.get("exit", target))

    def test_unknown_history_propagates_until_an_arm_is_decided(self):
        from steam_catalog import passes
        lock = ["clear", 12002]
        current = ["picked", "present", 0]
        self.assertIsNone(passes(["not", lock], {}, 0, None))
        self.assertIsNone(passes(["or", current, lock], {}, 0, None))
        self.assertIs(passes(["and", current, lock], {}, 0, None), False)
        self.assertIs(passes(["or", current, lock], {"present": 0}, 0, None), True)
