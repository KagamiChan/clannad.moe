"""A witness alone cannot establish a required answer."""
import unittest

from steam_goals import plans


class PlanTests(unittest.TestCase):
    def test_scores_survive_a_merge(self):
        from steam_witnesses import with_scores
        rows = [dict(site="s+10", children=[1, 1]), dict(site="s+20", children=[])]
        states, roots, scores = with_scores(rows, {"s/0": 0}, {"s+10": [1, 0]})
        self.assertEqual([scores[i] for i in states[roots["s/0"]]["children"]], [1, 0])

    def test_reconvergence(self):
        rows = [(("intro", 0), [1, 2]), (("left", 10), [3]), (("right", 20), [3]),
                (("gate", 30), [4, 5]), (("end", 40), []), (("end", 50), [])]
        result = plans(rows, [0], {("end", 40), ("end", 50)})[0]
        self.assertEqual(result["end+40"]["required"], [["gate+30", 0]])
        self.assertEqual(result["end+50"]["required"], [["gate+30", 1]])
        self.assertEqual(result["end+40"]["witness"], [["intro+0", 0], ["left+10", 0], ["gate+30", 0]])

    def test_bird_history(self):
        from steam_goals import goals
        paths = goals("AIR")
        self.assertEqual(set(paths["seen163/0"]), set(paths["seen163/1"]))
        self.assertTrue(all("seen203+72298" not in dict(p["witness"]) for p in paths["seen163/0"].values()))
        self.assertTrue(any("seen203+72298" in dict(p["witness"]) for p in paths["seen163/1"].values()))

    def test_published_plans(self):
        from steam_goals import published
        for game, count in (("Kanon", 42), ("AIR", 18)):
            self.assertEqual(len(list(published(game))), count)

    def test_event_history_and_actual_visit(self):
        from steam_events import event_plans
        kanon = event_plans("Kanon")
        for h in range(4):
            plans = kanon[f"seen050/{h}"]
            self.assertEqual("makoto-breakfast" in plans, bool(h & 1))
            self.assertEqual("sayuri-past" in plans, bool(h & 2))
            self.assertIn("seen166+129518", dict(plans["bathroom-door"]["witness"]))
            self.assertIn("seen120+117788", dict(plans["club-followup"]["witness"]))
        air = event_plans("AIR")["seen170/0"]
        self.assertEqual(dict(air["cards"]["witness"])["seen230+96480"], 0)
        self.assertEqual(dict(air["kitchen"]["witness"])["seen230+93886"], 0)
        self.assertIn("seen203+72298", dict(air["alley"]["witness"]))

    def test_bird_start_needs_no_implicit_dream_prefix(self):
        from steam_events import event_plans
        plans = event_plans("AIR")
        self.assertNotIn("alley", plans["seen163/0"])
        self.assertIn("alley", plans["seen163/1"])
        for h in range(2):
            bird = plans[f"seen163/{h}"]
            self.assertIn("fight-again", bird)
            self.assertIn("kitchen", bird)
            self.assertEqual(bird["kitchen"]["requires"], [["seen230+93886", 0]])
            self.assertTrue(all(p["witness"][0][0] == "seen163+9072" for p in bird.values()))
            for plan in bird.values():
                self.assertEqual(dict(plan["dreamWitness"]).get("seen190+183028") == 0, bool(h))
