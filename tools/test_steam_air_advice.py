"""Check whether a recommended AIR save still permits the advertised alternatives."""
from functools import cache
import json
import unittest

from steam_catalog import location
from steam_events import ROOT
from steam_paths import contexts


class AirAdviceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.notes = json.loads((ROOT / "AIR/notes.json").read_bytes())
        cls.events = json.loads((ROOT / "AIR/events.json").read_bytes())
        _, _, _, cls.rows, _ = contexts("AIR")

    @cache
    def exits(self, i):
        site, children = self.rows[i]
        if not children or site == ("seen241", 415282):
            return {location(site)}
        return set().union(*(self.exits(j) for j in children))

    def alternatives(self, site, target):
        return {tuple(target in self.exits(child) for child in children)
                for menu, children in self.rows if location(menu) == site}

    def test_stars_can_close_minagi_before_the_bridge_or_the_meal(self):
        for site in ("seen220+239686", "seen240+47128", "seen240+252110"):
            outcomes = self.alternatives(site, "seen607+261632")
            open_route = (True, False) if site == "seen240+252110" else (False, True)
            self.assertEqual(outcomes, {(False, False), open_route})
        for lines in (self.notes["seen220+239686"]["options"][1],
                      self.notes["seen240+47128"]["summary"],
                      self.events["sections"]["late"]["summary"]):
            for text, term in zip(lines, ("星星", "stars", "星"), strict=True):
                self.assertIn(term, text)
                self.assertIn("22", text)

    def test_dream_save_may_already_be_too_late_for_bird_variants(self):
        for site in ("seen190+180382", "seen230+11592", "seen230+93886"):
            options = self.alternatives(site, "seen241+415282")
            self.assertTrue(any(all(picks) for picks in options))
            self.assertTrue(any(not any(picks) for picks in options))
        for site, terms in (
            ("seen190+180382", ("作业", "homework", "宿題")),
            ("seen230+11592", ("桥", "bridge", "橋")),
            ("seen230+93886", ("桥", "bridge", "橋")),
        ):
            for text, term in zip(self.notes[site]["summary"], terms, strict=True):
                self.assertIn(term, text)
        for text in self.events["sections"]["d23"]["summary"]:
            for date in ("21", "22", "26", "27"):
                self.assertIn(date, text)

    def test_late_saves_distinguish_the_decision_from_its_prerequisites(self):
        for site, target, reminders in (
            ("seen501+292662", "seen501+483426",
             (("司机", "神社"), ("driver", "shrine"), ("運転手", "神社"))),
            ("seen607+1908", "seen607+261632", (("27", "29"),) * 3),
        ):
            options = self.alternatives(site, target)
            self.assertTrue(any(not any(picks) for picks in options))
            self.assertTrue(any(any(picks) for picks in options))
            for text, terms in zip(self.notes[site]["summary"], reminders, strict=True):
                for term in terms:
                    self.assertIn(term, text)

    def test_dinner_and_last_answer_only_split_valid_transfer_histories(self):
        for site in ("seen241+131190", "seen241+205452"):
            self.assertEqual(self.alternatives(site, "seen241+415282"),
                             {(True, False), (False, False)})
            for text in self.notes[site]["summary"]:
                for date in ("21", "22"):
                    self.assertIn(date, text)
        for text in self.notes["seen241+205452"]["summary"]:
            self.assertIn("26", text)

    def test_early_bird_choices_need_a_valid_dream_transfer(self):
        for site in ("seen170+112668", "seen190+52190", "seen190+102110", "seen200+21408",
                     "seen200+116674", "seen200+229806"):
            for text, term in zip(self.notes[site]["summary"], ("继承", "carry", "引き継"), strict=True):
                self.assertIn(term, text)
        for text in self.events["sections"]["d22"]["summary"]:
            for date in ("18", "19", "20", "21"):
                self.assertIn(date, text)
