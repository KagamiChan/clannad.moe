"""Public checks of localized Steam menu bindings, without private archives."""
from hashlib import sha256
import json
from pathlib import Path
from struct import pack
import unittest

from steam_records import MENU, TEST
from steam_anchors import menu_contexts, prompt_by_pick, prompt_fields, reachable_prompts


ROOT = Path(__file__).resolve().parents[1]


def message(english):
    raw = bytearray(10)
    for line, encoding in (("@声@質問ですか", "utf-16le"), (english, "utf-8"),
                           ("@声音@有问题吗", "utf-16le")):
        encoded = line.encode(encoding)
        raw += pack("<h", -len(encoded) if encoding == "utf-8" else len(line))
        raw += encoded + "\0".encode(encoding)
    return {0: (0x324, raw + b"\x0b" + pack("<I", 1), 50)}


class AnchorTests(unittest.TestCase):
    def test_predecessor_and_menu_must_be_reachable_on_the_same_history(self):
        # Both messages occur, but the second guard skips the menu after 20.
        program = [
            ["seen050", 0, MENU, [6004, 2], 10],
            ["seen050", 10, TEST, [6004, "==", 0, 30], 20],
            ["seen050", 25, 0x0F, 40, 30],
            ["seen050", 40, TEST, [6004, "==", 1, 60], 50],
            ["seen050", 50, MENU, [6004, 2], 60],
            ["seen050", 60, 0x319, None, 70],
        ]
        candidates = {("seen050", 50): {20, 30}}
        self.assertEqual(reachable_prompts("Kanon", program, candidates),
                         {("seen050", 50): {30}})
        with self.assertRaisesRegex(ValueError, "without a prompt"):
            reachable_prompts("Kanon", program, {("seen050", 50): {20}})

    def test_preceding_text_follows_control_flow(self):
        records = {
            0: (0x324, b"", 10),
            10: (0x0F, pack("<I", 30), 20),
            20: (0x324, b"", 30),
            30: (MENU, b"", 40),
        }
        self.assertEqual(menu_contexts(records, 6001, 7), {30: (7, {0})})

    def test_unreviewed_prompt_is_omitted_even_with_complete_text(self):
        records = message("A generic response")
        fields = prompt_fields("seen000+50", records, {0})
        self.assertEqual(fields["prompt"], [None] * 3)
        self.assertEqual(fields["promptDigests"], [sha256(records[0][1]).hexdigest()])

    def test_catalog_publishes_only_reviewed_questions(self):
        from steam_anchors import REVIEWED
        for game in ("AIR", "Kanon"):
            data = json.loads((ROOT / "data/steam" / game / "anchors.json").read_bytes())
            published = {site for site, m in data.items() if any(m["prompt"])}
            self.assertEqual(published, REVIEWED[game])

    def test_conditional_prompt_keeps_both_offsets_and_omits_dialogue(self):
        records = {0: message("Question?")[0], 100: message("Answer?")[0]}
        fields = prompt_fields("seen000+200", records, {0, 100})
        self.assertEqual(fields["prompt"], [None] * 3)
        self.assertEqual(fields["promptGap"], "conditional")
        self.assertEqual(fields["promptOffsets"], [0, 100])
        self.assertEqual(fields["promptDigests"],
                         [sha256(records[i][1]).hexdigest() for i in (0, 100)])

    def test_identical_localized_prompts_at_two_offsets_are_published_once(self):
        records = {0: message("Question?")[0], 100: message("Question?")[0]}
        self.assertEqual(prompt_fields("seen000+200", records, {0, 100}, reviewed=True),
                         dict(promptOffsets=[0, 100], prompt=["有问题吗", "Question?", "質問ですか"]))

    def test_prompt_decodes_script_order_and_strips_speaker_markup(self):
        records = message("@Voice@A question?")
        self.assertEqual(prompt_fields("seen000+50", records, {0}, reviewed=True),
                         dict(promptOffsets=[0], prompt=["有问题吗", "A question?", "質問ですか"]))

    def test_published_prompt_histories(self):
        for game, expected in (
            ("Kanon", {"seen120+187676": [186632, 187538], "seen130+53158": [34478],
                       "seen140+81280": [79806], "seen166+261490": [228436]}),
            ("AIR", {"seen233+84552": [84262, 84396], "seen501+305410": [298350],
                     "seen501+318248": [311774], "seen501+330448": [324002]}),
        ):
            model = json.loads((ROOT / "formal" / "Steam" / f"{game}.json").read_bytes())
            data = json.loads((ROOT / "data" / "steam" / game / "anchors.json").read_bytes())
            candidates = {}
            for site, fields in data.items():
                s, pc = site.split("+")
                offsets = fields["promptOffsets"]
                candidates[s, int(pc)] = set(offsets + fields.get("excludedPromptOffsets", []))
                if site not in expected:
                    continue
                self.assertEqual(offsets, expected[site])
                if site == "seen233+84552":
                    self.assertEqual(fields["promptByPick"],
                                     {"menu": "seen233+78340", "offsets": [84262, 84396]})
                    self.assertEqual(fields["promptByPick"],
                                     prompt_by_pick(game, model["program"], (s, int(pc)), offsets))
                else:
                    self.assertEqual(fields["promptGap"], "omitted")
                    self.assertEqual(fields["prompt"], [None] * 3)
            found = reachable_prompts(game, model["program"], candidates)
            self.assertEqual({f"{s}+{pc}": sorted(src) for (s, pc), src in found.items()},
                             {site: fields["promptOffsets"] for site, fields in data.items()})

    def test_generic_prompts_keep_only_evidence(self):
        for game, sites in {
            "AIR": ("seen163+68600", "seen163+322080", "seen285+37748",
                    "seen203+130550", "seen220+208156", "seen230+144176",
                    "seen241+205452", "seen287+125524"),
            "Kanon": ("seen120+235240", "seen140+183112", "seen160+10176"),
        }.items():
            data = json.loads((ROOT / "data/steam" / game / "anchors.json").read_bytes())
            for site in sites:
                with self.subTest(site=site):
                    self.assertEqual(data[site]["prompt"], [None] * 3)
                    self.assertEqual(data[site]["promptGap"], "omitted")
                    self.assertEqual(len(data[site]["promptDigests"]), 1)

    def test_public_menu_bindings(self):
        for game, digest in (
            ("Kanon", "7ba65dfa492ddb0381146e3c8e35db05f0724afb0f907bf8d86388bfffe9612a"),
            ("AIR", "8d6b41b1dba0dd81b083edf6f3ac6dd9fd9d6f93bbf19eef35016e95ae37d4c8"),
        ):
            with self.subTest(game=game):
                model = json.loads((ROOT / "formal" / "Steam" / f"{game}.json").read_bytes())
                payload = (ROOT / "data" / "steam" / game / "anchors.json").read_bytes()
                data = json.loads(payload)
                reached = model["anchors"].keys() - set(model["with_carry"]["missing_menus"])
                self.assertEqual(data.keys(), reached)
                for key, menu in data.items():
                    self.assertEqual(menu["build"], model["build"])
                    self.assertRegex(menu["date"], r"^0[178]-[0-3]\d$")
                    offsets = menu["promptOffsets"]
                    self.assertEqual(len(offsets), 2 if key in ("seen120+187676", "seen233+84552") else 1)
                    if "promptGap" in menu:
                        self.assertEqual(menu["prompt"], [None] * 3)
                        self.assertEqual(menu["promptGap"], "conditional" if key == "seen233+84552" else "omitted")
                        self.assertEqual(len(menu["promptDigests"]), len(offsets))
                        for digest_value in menu["promptDigests"]:
                            self.assertRegex(digest_value, "^[0-9a-f]{64}$")
                    else:
                        self.assertEqual(len(menu["prompt"]), 3)
                        for line in menu["prompt"]:
                            self.assertEqual(line.splitlines(), [line])
                            self.assertTrue(any(c.isalnum() for c in line))
                    self.assertTrue(all(len(row) == 3 for row in menu["options"]))
                    for i, lang in enumerate(("zh", "en", "ja")):
                        self.assertEqual([sha256(row[i].encode()).hexdigest() for row in menu["options"]],
                                         model["anchors"][key][lang], key)

                # Prompts and date metadata are absent from the dialogue-free model.
                self.assertEqual(sha256(payload).hexdigest(), digest)

    def test_only_impossible_guard_arms_are_pruned(self):
        records = {
            0: (0x324, b"", 10),
            10: (TEST, pack("<I", 30), 20),
            20: (0x324, b"", 30),
            30: (MENU, b"", 40),
        }
        self.assertEqual(menu_contexts(records, 6001, 7, {(10, True)}), {30: (7, {0})})
        self.assertEqual(menu_contexts(records, 6001, 7, {(10, False)}), {30: (7, {20})})

    def test_multiple_possible_dates_rejected(self):
        records = {
            0: (TEST, pack("<I", 20), 10),
            10: (0x101, bytes(6) + pack("<Hh", 6001, 8), 20),
            20: (0x324, b"", 30),
            30: (MENU, b"", 40),
        }
        with self.assertRaisesRegex(ValueError, "date"):
            menu_contexts(records, day_register=6001, initial_day=7)

    def test_multiline_dialogue_rejected(self):
        records = message("A question?\nAnother.")
        with self.assertRaisesRegex(ValueError, "line"):
            prompt_fields("seen000+50", records, {0})
