"""A route can disappear in one history and survive in another."""
import json
from pathlib import Path
import unittest

from steam_opportunities import opportunities, from_game


class OpportunityTests(unittest.TestCase):
    def test_history_dependent_loss(self):
        rows = [("menu", [2,3]), ("menu", [3,2]), ("A", []), ("B", [])]
        goals = {"A": "a", "B": "b"}
        self.assertEqual(opportunities(rows, goals)["menu"], [{"lose": [], "risk": ["a","b"]}]*2)
        self.assertEqual(opportunities(
            [("menu",[1,2]),("A",[]),("B",[])],goals)["menu"],
            [{"lose":["b"],"risk":[]},{"lose":["a"],"risk":[]}])

    def test_published(self):
        for game,count in (("Kanon",45),("AIR",18)):
            result = from_game(game)
            self.assertEqual(len(result),count)
            path = Path(__file__).resolve().parents[1]/"data"/"steam"/game/"opportunities.json"
            self.assertEqual(result,json.loads(path.read_bytes()))
