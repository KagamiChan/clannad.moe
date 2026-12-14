"""Coverage obligations for public Steam witnesses."""
import unittest

from steam_paths import witnesses
from steam_references import read_references, verify_references


class WitnessTests(unittest.TestCase):
    def test_air_chapters(self):
        paths = list(witnesses("AIR"))
        self.assertEqual({p["entry"] for p in paths}, {"seen170", "seen700", "seen800"})
        self.assertEqual({p["entry"] for p in paths if not p["answers"]}, {"seen700", "seen800"})
        self.assertEqual(len({tuple(p["exit"]) for p in paths}), 15)
        self.assertEqual(len({tuple(a) for p in paths for a in p["answers"]}), 264)

    def test_kanon_histories(self):
        paths = list(witnesses("Kanon"))
        self.assertEqual({p["history"] for p in paths}, {0, 1, 2, 3})
        self.assertEqual(len({tuple(a) for p in paths for a in p["answers"]}), 330)
        for history, count in enumerate((10, 10, 11, 11)):
            self.assertEqual(len({p["exit"] for p in paths if p["history"] == history}), count)

    def test_reference_examples(self):
        from steam_witnesses import references
        for game, expected in (("Kanon", 42), ("AIR", 10)):
            self.assertEqual(len(list(references(game))), expected)

    def test_duplicate_cannot_replace_a_reference_history(self):
        for game, index in (("Kanon", 41), ("AIR", 2)):
            with self.subTest(game=game):
                doc = read_references(game)
                doc["examples"][index] = doc["examples"][index - 1]
                with self.assertRaisesRegex(ValueError, "Duplicate"):
                    verify_references(game, doc)

    def test_incomplete_reference_set(self):
        doc = read_references("Kanon")
        doc["examples"].pop()
        with self.assertRaisesRegex(ValueError, "Missing"):
            verify_references("Kanon", doc)

    def test_wrong_origin_or_marker(self):
        for field, wrong in (("entry", "seen163"), ("exit", ["seen241", 289009]), ("history", 1)):
            doc = read_references("AIR")
            doc["examples"][0][field] = wrong
            with self.assertRaisesRegex(ValueError, "Unknown"):
                verify_references("AIR", doc)

    def test_wrong_coordinate_and_legal_but_different_pick(self):
        for field in (1, 2):
            doc = read_references("AIR")
            doc["examples"][0]["answers"][0][field] += 1
            with self.assertRaisesRegex(ValueError, "menu|walkthrough"):
                verify_references("AIR", doc)

    def test_stale_build_or_reference_version(self):
        for field, wrong in (("build", 1), ("sourceUpdated", "2000-01-01"),
                             ("sourceSha256", "0" * 64), ("url", "https://example.org")):
            doc = read_references("Kanon")
            doc[field] = wrong
            with self.assertRaisesRegex(ValueError, "provenance"):
                verify_references("Kanon", doc)
