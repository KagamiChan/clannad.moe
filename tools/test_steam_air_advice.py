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
        cls.nodes = json.loads((ROOT / "AIR/graph.json").read_bytes())["nodes"]
        _, _, _, cls.rows, _ = contexts("AIR")

    def assertTrilingual(self, values, label):
        self.assertIsInstance(values, list, label)
        self.assertEqual(len(values), 3, f"{label} must have zh/en/ja entries")
        for locale, text in enumerate(values):
            self.assertIsInstance(text, str, f"{label}[{locale}] must be a string")
            self.assertTrue(text.strip(), f"{label}[{locale}] must be non-empty")

    def assertNoteMatchesGraph(self, site):
        self.assertIn(site, self.notes)
        self.assertIn(site, self.nodes)
        note = self.notes[site]
        self.assertTrilingual(note["title"], f"AIR note {site} title")
        self.assertTrilingual(note["summary"], f"AIR note {site} summary")
        self.assertEqual(len(note["options"]), len(self.nodes[site]["options"]), f"AIR note {site} option count")
        for idx, option in enumerate(note["options"]):
            self.assertTrilingual(option, f"AIR note {site} options[{idx}]")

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
            self.assertNoteMatchesGraph(site)
        self.assertTrilingual(self.events["sections"]["late"]["summary"], "AIR section late summary")

    def test_dream_save_may_already_be_too_late_for_bird_variants(self):
        for site in ("seen190+180382", "seen230+11592", "seen230+93886"):
            options = self.alternatives(site, "seen241+415282")
            self.assertTrue(any(all(picks) for picks in options))
            self.assertTrue(any(not any(picks) for picks in options))
            self.assertNoteMatchesGraph(site)
        self.assertTrilingual(self.events["sections"]["d23"]["summary"], "AIR section d23 summary")

    def test_late_saves_distinguish_the_decision_from_its_prerequisites(self):
        for site, target in (
            ("seen501+292662", "seen501+483426"),
            ("seen607+1908", "seen607+261632"),
        ):
            options = self.alternatives(site, target)
            self.assertTrue(any(not any(picks) for picks in options))
            self.assertTrue(any(any(picks) for picks in options))
            self.assertNoteMatchesGraph(site)

    def test_dinner_and_last_answer_only_split_valid_transfer_histories(self):
        for site in ("seen241+131190", "seen241+205452"):
            self.assertEqual(self.alternatives(site, "seen241+415282"),
                             {(True, False), (False, False)})
            self.assertNoteMatchesGraph(site)

    def test_early_bird_choices_need_a_valid_dream_transfer(self):
        reachable_sites = {location(menu) for menu, _ in self.rows}
        for site in ("seen170+112668", "seen190+52190", "seen190+102110", "seen200+21408",
                     "seen200+116674", "seen200+229806"):
            self.assertIn(site, reachable_sites)
            self.assertNoteMatchesGraph(site)
        self.assertTrilingual(self.events["sections"]["d22"]["summary"], "AIR section d22 summary")
