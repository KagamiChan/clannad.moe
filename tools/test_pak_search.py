"""Synthetic regressions for the symbolic Steam model. Run python -B tools/test_pak_search.py."""
from itertools import product
from struct import pack
import unittest
from unittest.mock import patch

from pak_search import (ADD, CALL, COPY, EXIT, MENU, RETURN, SET, TEST,
                        air_flag_check, project, search, size, union, update)


class DiagramTests(unittest.TestCase):
    def test_correlated_values(self):
        keys = (1, 2, 12001, 12002)
        root = 0
        for a, b in product(range(2), repeat=2):
            path = 1
            for key, value in zip(keys, (a, b, a, b)):
                path = update(path, key, "set", value)
            root = union(root, path)
        self.assertEqual(size(root), 4)
        self.assertEqual(size(project(root, 12001, 12002)), 4)
        selected = update(root, 1, "==", 1)
        self.assertEqual(size(selected), 2)
        self.assertEqual(update(selected, 12001, "==", 0), 0)
        self.assertEqual(size(update(update(root, 1, "set", 0), 12001, "set", 0)), 2)
        self.assertEqual(union(selected, update(root, 1, "!=", 1)), root)

    def test_counter_loop_and_continuation(self):
        code = {
            ("seen050", 0): (CALL, ("event", 0), 1),
            ("event", 0): (ADD, (2, 1), 1),
            ("event", 1): (TEST, (2, "<=", 2, 3), 2),
            ("event", 2): (15, 0, 3),
            ("event", 3): (RETURN, None, 4),
            ("seen050", 1): (TEST, (2, "==", 3, 3), 2),
            ("seen050", 2): (EXIT, None, 3),
            ("seen050", 3): (EXIT, None, 4),
        }
        result = search("Kanon", code)
        self.assertEqual(result["exits"], {"seen050+2": 1})
        self.assertEqual(result["missing_exits"], ["seen050+3"])

    def test_persistent_unlock_and_cycle(self):
        code = {
            ("seen050", 0): (TEST, (12001, "==", 1, 3), 1),
            ("seen050", 1): (MENU, (6004, 2), 2),
            ("seen050", 2): (TEST, (6004, "==", 1, 1), 4),
            ("seen050", 3): (SET, (12001, 1), 4),
            ("seen050", 4): (EXIT, None, 5),
        }
        self.assertEqual(search("Kanon", code, fresh_only=True)["menus"], 0)
        self.assertEqual(search("Kanon", code)["menus"], 1)

    def test_copy_overwrites_a_constrained_flag_with_either_boolean(self):
        # The source is untracked. A preceding assignment must not restrict it.
        stop = (EXIT, b"", 0)
        scene = {
            0: (SET, bytes(6) + pack("<HH", 61, 0), 1),
            1: (COPY, bytes(6) + pack("<HH", 61, 12061), 2),
            2: (TEST, bytes(8) + b"(#61==1)" + bytes(1) + pack("<I", 4), 3),
            3: (MENU, b"", 5),
            4: (MENU, b"", 5),
            5: stop,
        }
        entries = [(s, {0: stop}) for s in ("seen170", "seen700", "seen800")]
        with patch("pak_search.scenes", return_value=[*entries, ("seen163", scene)]), \
                patch("pak_search.decode", side_effect=lambda rows: rows):
            result = air_flag_check(b"", 61)
        self.assertEqual(result["values_at_guards"], {"seen163+2": [0, 1]})
        self.assertEqual(result["missing_menus"], [])

    def test_unknown_stop_does_not_close(self):
        with self.assertRaisesRegex(ValueError, "Unresolved stop"):
            search("Kanon", {("seen050", 0): (0x19, None, 1)})


if __name__ == "__main__":
    unittest.main()
