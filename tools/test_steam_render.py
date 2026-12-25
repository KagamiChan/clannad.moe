"""Inspect the drawing input without installing Graphviz on CI."""
import re
import unittest
from unittest.mock import patch

import steam_render


NODE_RE = re.compile(r'^"([^"]+)" \[label=<(.*)>\];$')
EDGE_RE = re.compile(r'^"([^"]+)" -> "([^"]+)"')


class DrawingTests(unittest.TestCase):
    def pages(self, game):
        pages = {}

        def capture(path, title, lines):
            nodes = {}
            edges = []
            for line in lines:
                node_match = NODE_RE.match(line)
                if node_match:
                    nodes[node_match.group(1)] = node_match.group(2)
                    continue
                edge_match = EDGE_RE.match(line)
                if edge_match:
                    edges.append((edge_match.group(1), edge_match.group(2), line))
            pages[path.stem] = {"title": title, "nodes": nodes, "edges": edges, "dot": "\n".join(lines)}

        with patch.object(steam_render, "draw", capture), patch.object(steam_render.subprocess, "run"):
            steam_render.render(game)
        return pages

    def test_conditional_and_recovery_detail(self):
        kanon = self.pages("Kanon")
        for stem in ("00-overview", "01-jan7", "11-jan17", "13-jan19", "15-mai", "16-shiori"):
            self.assertIn(stem, kanon)
            self.assertTrue(kanon[stem]["title"].startswith("Kanon"))

        # Route-specific conditional gates stay on their respective route pages.
        self.assertIn("gate/seen248+95380/0", kanon["15-mai"]["nodes"])
        self.assertNotIn("gate/seen248+95380/0", kanon["16-shiori"]["nodes"])
        self.assertIn("gate/seen420+209758/0", kanon["16-shiori"]["nodes"])

        # Conditional gate cards use the orange border and emit outgoing branch edges.
        for stem, gate in (
            ("11-jan17", "gate/jan17-entry"),
            ("13-jan19", "gate/seen180+150326/0"),
        ):
            page = kanon[stem]
            self.assertIn(gate, page["nodes"])
            self.assertIn(f'COLOR="{steam_render.ORANGE}"', page["nodes"][gate])
            gate_edges = [edge for edge in page["edges"] if edge[0] == gate]
            self.assertGreaterEqual(len(gate_edges), 1, f"{stem} gate {gate} must have outgoing edges")
            self.assertTrue(any(f'color="{steam_render.TEAL}"' in edge[2] for edge in gate_edges))

        # Overview includes legend and route entry nodes.
        self.assertIn("legend", kanon["00-overview"]["nodes"])
        self.assertGreater(len(kanon["00-overview"]["edges"]), 0)
        self.assertIn("seen050+14070", kanon["01-jan7"]["nodes"])

        # AIR pages include expected conditional gates, carried/DREAM nodes, and overview terminals.
        air = self.pages("AIR")
        for stem in ("00-overview", "04-d22", "10-air"):
            self.assertIn(stem, air)
            self.assertTrue(air[stem]["title"].startswith("AIR"))
        self.assertIn("gate/seen210+187066/0", air["04-d22"]["nodes"])
        self.assertIn(f'COLOR="{steam_render.ORANGE}"', air["04-d22"]["nodes"]["gate/seen210+187066/0"])
        self.assertIn("gate/seen203+1384/0", air["10-air"]["nodes"])
        self.assertIn("legend", air["00-overview"]["nodes"])
        self.assertTrue(any(f'COLOR="{steam_render.ROSE}"' in body for body in air["00-overview"]["nodes"].values()))

    def test_line_wrapping_preserves_numeric_tokens_and_html_structure(self):
        wrapped = steam_render.line("abcd17分ef", width=5)
        self.assertIn("17分", wrapped)
        self.assertIn('<BR ALIGN="LEFT"/>', wrapped)

        bold_escaped = steam_render.line("a<b>&c", bold=True, width=20)
        self.assertIn("<B>a&lt;b&gt;&amp;c</B>", bold_escaped)
