"""Test diagram boundaries independently of the story grouping."""
import json
from pathlib import Path
import unittest

from steam_diagram import diagram

ROOT = Path(__file__).resolve().parents[1] / "data/steam"


def read(game, name):
    return json.loads((ROOT / game / f"{name}.json").read_bytes())


class DiagramTests(unittest.TestCase):
    def test_all_display_edges_and_entrances(self):
        for game in ("Kanon", "AIR"):
            graph = read(game, "graph")
            view = diagram(graph)
            self.assertEqual(view, read(game, "diagram"))
            nodes = graph["nodes"]
            owners = {}
            incoming = {start: set() for start in view["groups"]}
            for start, members in view["groups"].items():
                self.assertGreater(len(members), 1)
                self.assertIn(start, members)
                for key in members:
                    self.assertNotIn(key, owners)
                    owners[key] = start
            self.assertEqual(set(owners), {k for k,v in nodes.items() if "marker" not in v})
            for start, members in view["groups"].items():
                for site, links in members.items():
                    node = nodes[site]
                    actual = [view["hidden"].get(link, link) for link in links]
                    expected = node["options"] if "options" in node else [node["yes"],node["no"]]
                    self.assertEqual(actual, expected)
                    for dst in actual:
                        if dst in owners and owners[dst] != start:
                            incoming[owners[dst]].add(dst)
            for dst in graph["entries"].values():
                if dst in owners:
                    incoming[owners[dst]].add(dst)
            for start, entries in incoming.items():
                self.assertEqual(entries, {start})

    def test_breakfast_skip_stays_distinct(self):
        view = diagram(read("AIR", "graph"))
        first = view["groups"]["seen170+28458"]
        self.assertIn("seen190+5614",first)
        self.assertIn("seen190+44446",first)
        self.assertEqual(first["seen170+259766"], ["join/seen190+5614","join/seen190+44446"])
        self.assertEqual(first["seen190+5614"], ["join/seen190+44446"] * 2)

    def test_shared_link_retains_both_option_positions(self):
        graph = read("Kanon","graph")
        view = diagram(graph)
        start = view["groups"]["seen050+14070"]
        self.assertEqual(start["seen050+162444"], ["join/seen080+8574"] * 2)
        self.assertEqual(graph["nodes"]["seen050+162444"]["score"], [1,0])
        self.assertIn("seen180+229770", view["groups"]["seen180+141946"])

    def test_no_menu_chapters_keep_their_own_exits(self):
        graph = read("AIR","graph")
        groups = diagram(graph)["groups"]
        for scene in ("seen700","seen800"):
            root = graph["entries"][scene]
            self.assertIn("marker",graph["nodes"][root])
            self.assertNotIn(root,groups)
