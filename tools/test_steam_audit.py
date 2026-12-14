"""Audit the private archive boundary with public, dialogue-free examples."""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack
import unittest

from steam_audit import string_references, system_script, unwritten_guards, verify_audit
from steam_records import MENU, SET, TEST


ROOT = Path(__file__).resolve().parents[1]


class SteamAuditTests(unittest.TestCase):
    def test_system_script_cannot_hide_a_story_menu_or_write(self):
        for op in (MENU, SET):
            with self.subTest(op=op), self.assertRaisesRegex(ValueError, "system opcode"):
                system_script(pack("<HH", 4, op))
        with self.assertRaisesRegex(ValueError, "system write"):
            system_script(pack("<4H", 8, 1, 12001, 1))

    def test_unwritten_guard_cannot_skip_a_write_even_if_both_paths_rejoin(self):
        rows = [["story", 0, TEST, [98, "!=", 0, 16], 8],
                ["story", 8, SET, [5, 1], 16],
                ["story", 16, MENU, [6001, 3], 24]]
        with self.assertRaisesRegex(ValueError, "diverge"):
            unwritten_guards(rows)

    def test_overlooked_copy_source_cannot_be_discarded(self):
        model = json.loads((ROOT / "formal/Steam/AIR.json").read_bytes())
        audit = json.loads((ROOT / "data/steam/AIR/source-audit.json").read_bytes())
        audit["filteredWrites"][0][1] = 7
        with self.assertRaisesRegex(ValueError, "Unsafe filtered write"):
            verify_audit(model, audit)

    def test_air_string_reference_cannot_resolve_in_another_scene(self):
        assignment = pack("<6H", 12, 0x10B, 2, 1, 0, 201)
        with self.assertRaisesRegex(ValueError, "string reference"):
            string_references("AIR", "seen170", assignment, {("seen163", 201)})

    def test_archive_inventory(self):
        for game, extras, omitted, selectors, guards, digest in (
            ("Kanon", 10, 412, [0, 138, 2332], 4,
             "21b7b8d16a622ba7a11e8cf05c179515dd750455c0a9cfd791a04e5093b51eb0"),
            ("AIR", 9, 18822, [8, 146, 2536], 10,
             "b1aef432be86a180ca9437fc2d34e7943d604d981c925dd6775304f7c0b7123b"),
        ):
            with self.subTest(game=game):
                model = json.loads((ROOT / f"formal/Steam/{game}.json").read_bytes())
                raw = (ROOT / f"data/steam/{game}/source-audit.json").read_bytes()
                self.assertEqual(sha256(raw).hexdigest(), digest)
                audit = json.loads(raw)
                self.assertEqual(len(audit["auxiliary"]), extras)
                self.assertEqual(sum(row[-1] for row in audit["filteredWrites"]), omitted)
                self.assertEqual([row[0] for row in audit["system"]["selectors"]], selectors)
                self.assertEqual(len(audit["unwrittenGuards"]), guards)
                verify_audit(model, audit)
