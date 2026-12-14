"""Focused checks for AIR route reduction."""
import unittest

from air_graph import SAVE, graph, replay
from steam_routes import routes
from pak_search import COPY, EXIT, MENU, SET, TEST


class AirTests(unittest.TestCase):
    def test_reference_needs_history_and_exact_endpoint(self):
        menu = ("seen163", 1)
        end = ("seen163", 2)
        early = ("seen163", 3)
        code = {
            ("seen163", 0): (TEST, (12019, "==", 1, 3), 1),
            menu: (MENU, (6001, 2), 2),
            end: (EXIT, None, 3),
            early: (EXIT, None, 4),
        }
        saved = {12019: 1}
        path = [(menu, 0)]
        self.assertEqual(replay(code, "seen163", path, end, saved), saved)
        with self.assertRaisesRegex(ValueError, "Invalid choice"):
            replay(code, "seen163", [], end, saved)
        with self.assertRaisesRegex(ValueError, "Unexpected exit"):
            replay(code, "seen163", path, early, saved)
        with self.assertRaisesRegex(ValueError, "Unexpected exit"):
            replay(code, "seen163", path, end)

    def test_inheritance_and_skipped_menu(self):
        start = ("seen170", 0)
        extra = ("seen163", 2)
        end = ("seen163", 3)
        stop = EXIT, None, 0
        code = {
            start: (MENU, (6001, 2), 1),
            ("seen170", 1): (COPY, (12019, 6001), 2),
            ("seen170", 2): (SET, (19, 0), 3),
            ("seen170", 3): (0x115, "seen241", 4),
            SAVE: stop,
            ("seen163", 0): (COPY, (19, 12019), 1),
            ("seen163", 1): (TEST, (19, "==", 1, 3), 2),
            extra: (MENU, (6001, 2), 3),
            end: stop,
            ("seen700", 0): stop,
            ("seen800", 0): stop,
        }
        roots, rows = graph(code)
        saves = rows[roots[0]][1]
        self.assertEqual([rows[rows[j][1][0]][0] for j in saves], [end, extra])
        self.assertEqual(routes(rows, {SAVE, end})[roots[0]][SAVE][0], set())
        with self.assertRaisesRegex(ValueError, "Unexpected exit"):
            replay(code, "seen163", [(extra, 0)], end, {12019: 0})

    def test_mandatory_intersection(self):
        rows = [("target", ()), ("other", ()), ("late", (0, 1)),
                ("optional", (2, 2)), ("early", (2, 3, 1))]
        result = routes(rows, {"target", "other"})
        self.assertEqual(result[-1]["target"], ({("late", 0)}, [("early", 0), ("late", 0)]))

    def test_repeated_menu_rejected(self):
        with self.assertRaisesRegex(ValueError, "Repeated menu"):
            routes([("end", ()), ("same", (0,)), ("same", (1,))], {"end"})
