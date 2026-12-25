"""Check Kanon save and recovery hints against the published branches."""
import json
from pathlib import Path
import unittest

from steam_catalog import passes


ROOT = Path(__file__).resolve().parents[1] / "data/steam/Kanon"
NOTES = json.loads((ROOT / "notes.json").read_bytes())
EVENTS = json.loads((ROOT / "events.json").read_bytes())
NODES = json.loads((ROOT / "graph.json").read_bytes())["nodes"]


def follow(site, choices, score=0, history=0):
    while True:
        node = NODES[site]
        if "test" in node:
            site = node["yes" if passes(node["test"], choices, score, history) else "no"]
        elif site in choices:
            pick = choices[site]
            score += node.get("score", [0] * len(node["options"]))[pick]
            site = node["options"][pick]
        else:
            return site, score


class AdviceTests(unittest.TestCase):
    def assertTrilingual(self, values, label):
        self.assertIsInstance(values, list, label)
        self.assertEqual(len(values), 3, f"{label} must have zh/en/ja entries")
        for locale, text in enumerate(values):
            self.assertIsInstance(text, str, f"{label}[{locale}] must be a string")
            self.assertTrue(text.strip(), f"{label}[{locale}] must be non-empty")

    def assertNoteMatchesGraph(self, site):
        self.assertIn(site, NOTES)
        self.assertIn(site, NODES)
        note = NOTES[site]
        self.assertTrilingual(note["title"], f"Kanon note {site} title")
        self.assertTrilingual(note["summary"], f"Kanon note {site} summary")
        self.assertEqual(len(note["options"]), len(NODES[site]["options"]), f"Kanon note {site} option count")
        for idx, option in enumerate(note["options"]):
            self.assertTrilingual(option, f"Kanon note {site} options[{idx}]")

    def test_shared_notebook_save_needs_the_earlier_conversation(self):
        shortcut, wait, talk = "seen110+17372", "seen110+49486", "seen110+62772"
        notebook, morning = "seen110+173686", "seen120+18118"
        self.assertEqual(follow(shortcut, {shortcut: 0, wait: 1})[0], talk)
        for reply in (0, 1):
            for pick, target in enumerate(("seen120+81382", "seen120+29808")):
                self.assertEqual(follow(morning, {talk: reply, notebook: pick, morning: 0})[0], target)
        self.assertEqual(follow(morning, {notebook: 1, morning: 0})[0], "seen120+116064")
        self.assertNoteMatchesGraph(notebook)

    def test_sunday_meeting_and_route_have_different_thresholds(self):
        sunday, invite = "seen160+210736", "seen160+213314"
        picks = {"seen130+158864": 1, "seen180+141946": 0, "seen180+150326": 0, "seen180+183238": 0}
        for score, target in ((14, "seen166+37308"), (15, "seen180+229770"),
                              (16, "seen180+229770"), (17, "seen410+16002")):
            for reply in ({sunday: 1}, {sunday: 0, invite: 0}):
                self.assertEqual(follow("gate/jan17-entry", picks | reply, score)[0], target)
        self.assertEqual(follow("gate/jan17-entry", picks | {sunday: 0, invite: 1}, 19)[0],
                         "seen180+229770")
        self.assertNoteMatchesGraph(sunday)
        self.assertNoteMatchesGraph("seen166+37308")

    def test_makoto_stays_open_while_sayuri_requires_mai(self):
        for history in range(4):
            for choice in (0, 1):
                breakfast = "seen166+86984" if history & 1 else "seen166+94086"
                past = "seen248+107036" if history & 2 else "seen248+262496"
                self.assertEqual(follow("seen166+37308", {"seen166+37308": 1}, history=history)[0], breakfast)
                self.assertEqual(follow("seen248+95380", {"seen248+95380": choice}, history=history)[0], past)
        for site in ("seen401+340446", "seen288+385918"):
            terminal = EVENTS["terminals"][site]
            self.assertTrilingual(terminal["title"], f"Kanon terminal {site} title")
            self.assertTrilingual(terminal["retry"], f"Kanon terminal {site} retry")
            for locale, (title, retry) in enumerate(zip(terminal["title"], terminal["retry"], strict=True)):
                self.assertNotEqual(title.strip(), retry.strip(), f"Kanon terminal {site} retry[{locale}]")

    def test_makoto_recovery_skips_all_three_sunday_overrides(self):
        sunday, shiori, mai = "seen160+210736", "seen160+116530", "seen160+192752"
        for seen in (shiori, mai):
            for reply in (0, 1):
                self.assertEqual(follow("gate/jan17-entry", {seen: reply})[0], sunday)
        for score in (14, 15, 19):
            self.assertEqual(follow("gate/jan17-entry", {"seen130+147994": 0}, score)[0],
                             "seen166+37308")
        self.assertNoteMatchesGraph("seen130+147994")

    def test_kanon_catalog_trilingual_field_completeness(self):
        for site, note in NOTES.items():
            self.assertNoteMatchesGraph(site)
            if "outcome" in note:
                self.assertTrilingual(note["outcome"], f"Kanon note {site} outcome")
                for locale, (summary, outcome) in enumerate(zip(note["summary"], note["outcome"], strict=True)):
                    self.assertNotEqual(summary.strip(), outcome.strip(), f"Kanon note {site} outcome[{locale}]")
                    self.assertNotIn(outcome.strip(), summary, f"Kanon note {site} spoiler leak[{locale}]")
        for key, section in EVENTS["sections"].items():
            self.assertTrilingual(section["title"], f"Kanon section {key} title")
            self.assertTrilingual(section["summary"], f"Kanon section {key} summary")
        for key, event in EVENTS["events"].items():
            self.assertTrilingual(event["title"], f"Kanon event {key} title")
            self.assertTrilingual(event["hint"], f"Kanon event {key} hint")
        for key, terminal in EVENTS["terminals"].items():
            self.assertTrilingual(terminal["title"], f"Kanon terminal {key} title")
            self.assertTrilingual(terminal["retry"], f"Kanon terminal {key} retry")
