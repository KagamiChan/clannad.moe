"""Regression and soundness checks for bottom-up Kanon choice graph construction."""
from collections import deque
import json
from pathlib import Path
import unittest

import kanon_graph
from pak_search import ADD, EXIT, MENU, SET, SUB, TEST

ROOT = Path(__file__).resolve().parents[1]


def assert_isomorphic(test_case, roots_a, rows_a, roots_b, rows_b):
    test_case.assertEqual(len(roots_a), len(roots_b))
    test_case.assertEqual(len(rows_a), len(rows_b))
    forward = {}
    backward = {}
    queue = deque(zip(roots_a, roots_b, strict=True))
    while queue:
        u, v = queue.popleft()
        if u in forward:
            test_case.assertEqual(forward[u], v)
            continue
        test_case.assertNotIn(v, backward)
        forward[u] = v
        backward[v] = u
        site_a, kids_a = rows_a[u]
        site_b, kids_b = rows_b[v]
        test_case.assertEqual(site_a, site_b)
        test_case.assertEqual(len(kids_a), len(kids_b))
        queue.extend(zip(kids_a, kids_b, strict=True))
    test_case.assertEqual(len(forward), len(rows_a))


class KanonGraphTests(unittest.TestCase):
    def test_bottom_up_matches_explore_and_minimize_on_full_kanon_model(self):
        model = json.loads((ROOT / "formal" / "Steam" / "Kanon.json").read_bytes())
        code = {(s, i): (op, arg, after) for s, i, op, arg, after in model["program"]}
        ref_roots, ref_graph, _, ref_points = kanon_graph.explore(code)
        ref_roots, ref_rows = kanon_graph.minimize(ref_roots, ref_graph)
        del ref_graph

        new_roots, new_rows, new_points = kanon_graph.graph(code)

        self.assertEqual(len(new_roots), 4)
        self.assertEqual(len(new_rows), 4337)
        assert_isomorphic(self, new_roots, new_rows, ref_roots, ref_rows)
        self.assertEqual(new_points, ref_points)

    def test_active_stack_cycle_rejected(self):
        code = {
            ("seen050", 0): (MENU, (6004, 2), 1),
            ("seen050", 1): (TEST, (6004, "==", 1, 0), 2),
            ("seen050", 2): (EXIT, None, 3),
        }
        with self.assertRaisesRegex(ValueError, "Cycle"):
            kanon_graph.graph(code)

    def test_deterministic_loop_rejected(self):
        code = {
            ("seen050", 0): (ADD, (1, 0), 1),
            ("seen050", 1): (15, 0, 2),
            ("seen050", 2): (EXIT, None, 3),
        }
        with self.assertRaisesRegex(ValueError, "Unresolved deterministic loop"):
            kanon_graph.graph(code)

    def test_byte_range_validation_for_set_add_and_sub(self):
        # SET out of byte range (both live and dead)
        for bad_val in (-1, 256):
            code = {
                ("seen050", 0): (SET, (1, bad_val), 1),
                ("seen050", 1): (EXIT, None, 2),
            }
            with self.assertRaises(ValueError):
                kanon_graph.graph(code)

        # ADD overflow > 255
        code_add = {
            ("seen050", 0): (SET, (6005, 255), 1),
            ("seen050", 1): (ADD, (6005, 1), 2),
            ("seen050", 2): (EXIT, None, 3),
        }
        with self.assertRaisesRegex(ValueError, "Counter outside byte range"):
            kanon_graph.graph(code_add)

        # SUB underflow < 0
        code_sub = {
            ("seen050", 0): (SUB, (6005, -1), 1),
            ("seen050", 1): (EXIT, None, 2),
        }
        with self.assertRaisesRegex(ValueError, "Counter outside byte range"):
            kanon_graph.graph(code_sub)

    def test_history_dependent_6005_gain_rejected(self):
        # Menu at pc=1 yields +1 on pick 0 when reg 1 == 1, else +0.
        code = {
            ("seen050", 0): (MENU, (1, 2), 1),
            ("seen050", 1): (MENU, (6004, 2), 2),
            ("seen050", 2): (TEST, (6004, "==", 0, 5), 3),
            ("seen050", 3): (TEST, (1, "==", 1, 5), 4),
            ("seen050", 4): (ADD, (6005, 1), 5),
            ("seen050", 5): (EXIT, None, 6),
        }
        with self.assertRaisesRegex(ValueError, "History-dependent counter change"):
            kanon_graph.graph(code)


if __name__ == "__main__":
    unittest.main()
