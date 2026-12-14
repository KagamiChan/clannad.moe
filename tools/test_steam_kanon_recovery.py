"""Check recovery advice and spoiler boundaries against the Kanon guide."""
from itertools import product
import json
from pathlib import Path
import unittest

from steam_catalog import passes

ROOT = Path(__file__).resolve().parents[1] / "data/steam/Kanon"
COMMON = "seen259+8348"


class KanonRecoveryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.nodes = json.loads((ROOT / "graph.json").read_bytes())["nodes"]
        cls.notes = json.loads((ROOT / "notes.json").read_bytes())
        cls.content = json.loads((ROOT / "events.json").read_bytes())
        cls.common = cls.content["terminals"][COMMON]

    def check_recovery(self, start, failed, expected, target):
        def follow(site, choices, stop):
            while site != stop:
                node = self.nodes[site]
                if "test" in node:
                    key = "yes" if passes(node["test"], choices, 0, 0) else "no"
                    next_site = node[key]
                else:
                    next_site = node["options"][choices[site]]
                source, site = site, next_site
            return source

        source = follow(start, failed, COMMON)
        matching = [case for case in self.common["retryBySource"][source]
                    if "when" not in case or passes(case["when"], failed, 0, 0)]
        self.assertEqual(len(matching), 1, (source, failed))
        case, = matching
        self.assertEqual(case["steps"], expected)
        self.assertEqual(len(case["hint"]), 3)
        self.assertTrue(all(s.strip() for s in case["hint"]))
        self.assertNotEqual(failed[expected[0][0]], expected[0][1])
        follow(expected[0][0], failed | dict(expected), target)

    def test_all_incoming_edges(self):
        incoming = {key for key, node in self.nodes.items()
                    if COMMON in node.get("options", [node.get("yes"), node.get("no")])}
        self.assertEqual(len(incoming), 9)
        self.assertEqual(self.common["retryBySource"].keys(), incoming)
        for menu, target in (("seen198+151766", "seen198+176092"), ("seen401+140088", "seen401+196278"),
                             ("seen420+107992", "seen420+152696"), ("seen420+285014", "seen422+36618")):
            self.check_recovery(menu, {menu: 1}, [[menu, 0]], target)
        for classroom in (0, 1):
            invitation = "seen180+141946"
            self.check_recovery(invitation, {invitation: 1, "seen180+150326": classroom},
                                [[invitation, 0]], "gate/seen180+150326/0t")

    def test_mai_shouting_can_mask_an_earlier_failure(self):
        burden, noise, stop = "seen180+126268", "seen288+64960", "seen288+128970"
        for push, alone, shout in product((0, 1), repeat=3):
            blocked = push == 1 and alone == 0
            if shout or blocked:
                steps = [[noise, 1], [stop, 0]] if blocked else [[stop, 0]]
                self.check_recovery(noise, {burden: push, noise: alone, stop: shout},
                                    steps, "gate/seen288+128970/0f")

    def test_failed_study_nights_use_latest_effective_save(self):
        progress, first, second, third = "seen401+39282", "seen401+40910", "seen401+94478", "seen401+140088"
        correct = [[progress, 0], [first, 1], [second, 0], [third, 0]]
        for i in range(3):
            site, pick = correct[i]
            for birthday in (0, 1):
                choices = dict(correct[:i]) | {site: 1 - pick, "seen401+74122": 0, "seen401+120402": birthday}
                self.check_recovery(progress, choices, correct[i:], "seen401+196278")

    def test_shiori_missed_and_declined_second_lunch_are_distinct(self):
        first, second = "seen420+166492", "seen420+187914"
        for monday in (0, 1):
            self.check_recovery(first, {first: 0, "seen420+209758": monday},
                                [[first, 1], [second, 1]], "seen420+285014")
            self.check_recovery(first, {first: 1, second: 0, "seen420+209758": monday},
                                [[second, 1]], "seen420+285014")

    def test_options_name_the_canonical_terminal_in_all_locales(self):
        affected = {
            "seen180+141946": [1], "seen198+151766": [1], "seen288+64960": [0, 1], "seen288+128970": [1],
            "seen401+39282": [1], "seen401+40910": [0], "seen401+94478": [1], "seen401+140088": [1],
            "seen420+107992": [1], "seen420+166492": [0], "seen420+187914": [0], "seen420+285014": [1],
        }
        self.assertEqual(self.common["title"], ["公共 Bad Ending", "Common Bad Ending", "共通バッドエンド"])
        for site, choices in affected.items():
            for choice in choices:
                for line, name in zip(self.notes[site]["options"][choice], self.common["title"], strict=True):
                    self.assertIn(name, line, site)
        for site, ends in (("seen236+165626", ["seen236+228286", "seen236+346060"]),
                           ("seen288+225202", ["seen288+225194", "seen288+385918"]),
                           ("seen412+107102", ["seen412+300626", "seen412+307348"])):
            for option, end in zip(self.notes[site]["options"], ends, strict=True):
                for line, name in zip(option, self.content["terminals"][end]["title"], strict=True):
                    self.assertIn(name, line, site)

    def test_visible_context_keeps_resolutions_behind_outcomes(self):
        self.assertEqual(self.content["sections"]["common"]["title"], ["公共路线", "Common Route", "共通ルート"])
        for records, field in ((self.notes, "summary"), (self.content["sections"], "summary"),
                               (self.content["events"], "hint")):
            for site, entry in records.items():
                for text in entry[field]:
                    self.assertNotRegex(text, r"结局|バッドエンド|グッドエンド|結末|(?i:\bending[s]?\b)", site)
                if "outcome" in entry:
                    self.assertEqual(len(entry["outcome"]), 3, site)
                    for text, visible in zip(entry["outcome"], entry[field], strict=True):
                        self.assertTrue(text.strip(), site)
                        self.assertNotEqual(text, visible, site)
        for key in ("seen401+275512", "seen410+65986", "seen420+30192", "seen422+236812"):
            self.assertIn("outcome", self.notes[key])
        for key in ("sayuri-past", "nayuki-door", "ayu-kitchen", "snowball-fight", "second-knock"):
            self.assertIn("outcome", self.content["events"][key])
