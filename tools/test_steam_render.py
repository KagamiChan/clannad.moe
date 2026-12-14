"""Inspect the drawing input without installing Graphviz on CI."""
import unittest
from unittest.mock import patch

import steam_render


class DrawingTests(unittest.TestCase):
    def pages(self,game):
        pages = {}
        def capture(path,title,lines):
            pages[path.stem] = "\n".join(lines)
        with patch.object(steam_render,'draw',capture), patch.object(steam_render.subprocess,'run'):
            steam_render.render(game)
        return pages

    def test_conditional_and_recovery_detail(self):
        kanon = self.pages("Kanon")
        self.assertIn("先问舞的意见",kanon["15-mai"])
        self.assertNotIn("先问舞的意见",kanon["16-shiori"])
        self.assertIn("亚由至少",kanon["13-jan19"])
        self.assertIn("亚由的手艺",kanon["11-jan17"])
        self.assertIn("约会后跳过此判定", kanon["11-jan17"])
        self.assertIn("17分", steam_render.line("至少要17分", width=4))
        self.assertIn("可能错过",kanon["01-jan7"])
        air = self.pages("AIR")
        self.assertIn("07-18",air["04-d22"])
        self.assertIn("07-20",air["04-d22"])
        self.assertIn("跳过或未选第", air["04-d22"])
        self.assertIn("继承",air["10-air"])
        self.assertIn("无选项",air["00-overview"])
