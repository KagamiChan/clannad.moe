"""Malformed private inputs must fail before they can change the guide."""
from struct import pack
import unittest

import steam_records
from steam_records import MENU, TEST, choices, decode, scenes


class RecordTests(unittest.TestCase):
    def test_system_entry_is_auditable_but_never_a_story_scene(self):
        header = pack("<4I", 76, 2, 1, 4) + bytes(28)
        directory = pack("<4I", 19, 4, 20, 4) + b"_varset\0seen050\0"
        archive = header + directory + b"abcdwxyz"
        self.assertEqual(list(scenes(archive)), [("seen050", b"wxyz")])
        self.assertEqual(list(steam_records.archive_entries(archive)),
                         [("_varset", b"abcd"), ("seen050", b"wxyz")])

    def test_invalid_archive_entry(self):
        header = pack("<4I", 60, 1, 1, 4) + bytes(28) + pack("<II", 15, 8)
        with self.assertRaisesRegex(ValueError, "entry"):
            list(scenes(header + b"seen050\0"))

    def test_invalid_size_or_target(self):
        for data in (b"\0", bytes(4), pack("<HH", 8, MENU), pack("<HHI", 8, TEST, 2)):
            with self.assertRaises(ValueError):
                decode(data)

    def test_language_disagreement(self):
        body = bytes(10)
        for label in ("a$db", "x$dy", "z"):
            body += pack("<H", len(label)) + label.encode("utf-16le") + bytes(2)
        with self.assertRaisesRegex(ValueError, "zh option count"):
            choices(pack("<HH", len(body) + 8, MENU) + body + pack("<HH", 1, 2))
