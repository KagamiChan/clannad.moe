"""AIR scene changes that disappear from a graph of subsequent menus."""
import json
import unittest

from steam_events import ROOT, event_plans, plan, verify_bindings
from steam_paths import contexts


class AirEventTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.events = json.loads((ROOT / "AIR/events.json").read_bytes())["events"]
        cls.paths = event_plans("AIR")["seen170/0"]

    def test_borrowing_the_shirt_does_not_imply_keeping_it(self):
        for name, first, second, arm in (
            ("wet-shirt", 0, None, "8018:True"),
            ("haruko-shirt", 1, None, "8048:True"),
            ("return-stego", 2, 0, "14330:False"),
            ("keep-stego", 2, 1, "14330:True"),
        ):
            with self.subTest(name=name):
                event = self.events[name]
                self.assertEqual(event["guard"], "seen233+" + arm)
                self.assertEqual(event["visit"], "seen233+78340")
                picks = dict(self.paths[name]["witness"])
                self.assertEqual(picks["seen230+11592"], first)
                self.assertEqual(picks.get("seen230+20734"), second)
                self.assertIn("seen233+78340", picks)

    def test_damp_shirt_callback_needs_an_earlier_refusal(self):
        for name, shirt, guard in (
            ("tadpole", 11592, 9718),
            ("tadpole-after-fitting", 20734, 15640),
        ):
            event = self.events[name]
            self.assertEqual(event["prior"], [["seen200+98192", 0]])
            self.assertEqual(event["guard"], f"seen233+{guard}:False")
            picks = dict(self.paths[name]["witness"])
            self.assertEqual(picks["seen200+98192"], 0)
            self.assertEqual(picks[f"seen230+{shirt}"], 0)
            self.assertIn("seen233+78340", picks)

    def test_lunch_and_door_alternatives_rejoin_before_cleaning(self):
        for name, site, pick, arm in (
            ("ramen-lunch", 26258, 0, "39432:True"),
            ("dinner-instead", 26258, 1, "39432:False"),
            ("bedroom-cake", 252540, 0, "62150:False"),
            ("living-room-cake", 252540, 1, "62150:True"),
        ):
            event = self.events[name]
            picks = dict(self.paths[name]["witness"])
            self.assertEqual(event["guard"], "seen233+" + arm)
            self.assertEqual(picks[f"seen230+{site}"], pick)
            self.assertIn("seen233+78340", picks)

    def test_caption_callback_survives_the_map_choice(self):
        for index, name in enumerate(("solar-doll", "alien-doll", "teatime-doll")):
            event = self.events[name]
            self.assertEqual(event["guard"], f"seen230+{243498 + index * 30}:True")
            picks = dict(self.paths[name]["witness"])
            self.assertEqual(picks["seen230+196096"], index)
            self.assertIn("seen230+220762", picks)
            self.assertIn("seen230+252540", picks)

    def test_cleaning_encounters_depend_on_location_not_just_going_out(self):
        _, code, starts, rows, _ = contexts("AIR")
        root = dict(starts)["seen170", 0]
        # All three DREAM activities permit the same directions in AIR.
        for name, other, guard, possible in (
            ("dishwater", "kitchen", 84742, (False, True, True)),
            ("bedding", "cards", 94200, (True, False, True)),
        ):
            event = self.events[name]
            self.assertNotIn("prior", event)
            self.assertEqual(event["exclude"], self.events[other]["prior"][0])
            self.assertEqual(event["guard"], f"seen233+{guard}:True")
            self.assertEqual(self.paths[name]["exit"], self.paths[other]["exit"])
            for choice, allowed in zip(
                (["seen230+93886", 0], ["seen230+96480", 0], ["seen230+96480", 1]),
                possible, strict=True,
            ):
                with self.subTest(event=name, choice=choice):
                    result = plan(code, rows, root, {**event, "prior": [choice]})
                    self.assertEqual(result is not None, allowed)
                    if allowed:
                        self.assertIn(choice, result["witness"])
                        self.assertIn([event["menu"], event["pick"]], result["witness"])
                        self.assertNotIn(event["exclude"], result["witness"])

    def test_going_out_is_sufficient_but_not_required_for_either_empty_room(self):
        _, code, _, _, _ = contexts("AIR")
        for name in ("dishwater", "bedding"):
            event = self.events[name]
            verify_bindings("AIR", code, {name: event})
            too_narrow = {**event, "prior": [["seen230+96480", 1]]}
            with self.assertRaisesRegex(ValueError, "guard .* and choices disagree"):
                verify_bindings("AIR", code, {name: too_narrow})

    def test_following_misuzu_changes_which_dream_scenes_return(self):
        for name, pick, arm in (
            ("ice-cream-silence", 0, "269396:False"),
            ("ice-cream-show", 1, "269396:True"),
        ):
            picks = dict(self.paths[name]["witness"])
            self.assertEqual(self.events[name]["guard"], "seen163+" + arm)
            self.assertEqual(picks["seen190+52190"], pick)
            self.assertEqual(picks["seen163+242864"], 0)
            self.assertNotIn("seen163+245570", picks)

    def test_waiting_at_the_gate_skips_the_food_search(self):
        for pick, name in enumerate(("cupboard", "rice-cooker", "fridge")):
            event = self.events[name]
            self.assertEqual(event["exclude"], ["seen163+245570", 1])
            self.assertEqual(event["visit"], "seen163+315372")
            self.assertEqual(event["guard"], f"seen163+{280266 + 30 * pick}:True")
            path = self.paths[name]["witness"]
            self.assertEqual(dict(path)["seen190+102110"], pick)
            self.assertNotIn(event["exclude"], path)

    def test_a_repeat_requires_the_same_tactic_two_nights_apart(self):
        for choice, name, guard in (
            (0, "fight-again", 322286),
            (1, "defend-again", 325304),
            (2, "flee-again", 327816),
        ):
            path = dict(self.paths[name]["witness"])
            self.assertEqual(path["seen163+68600"], choice)
            self.assertEqual(path["seen163+315372"], 0)
            self.assertEqual(path["seen163+322080"], choice)
            self.assertEqual(self.events[name]["guard"], f"seen163+{guard}:True")

    def test_callbacks_on_character_routes(self):
        for name, menu, pick, target, arm in (
            ("classmate-call", "seen170+159814", 0, "seen241+205452", "seen241+259112:False"),
            ("dictionary", "seen287+59318", 0, "seen607+1908", "seen287+302020:False"),
            ("lunch-delivery", "seen240+169316", 0, "seen501+318248", "seen501+309844:False"),
        ):
            path = dict(self.paths[name]["witness"])
            self.assertEqual(path[menu], pick)
            self.assertIn(target, path)
            self.assertEqual(self.events[name]["guard"], arm)

    def test_groceries_and_ride_survive_the_chapter_handoff(self):
        for pick, name in enumerate(("bread", "sweets", "jump-rope")):
            path = dict(self.paths[name]["witness"])
            self.assertEqual(path["seen200+21408"], pick)
            self.assertIn("seen203+130550", path)
            self.assertEqual(self.events[name]["guard"], f"seen203+{22298 + 30 * pick}:True")
        for pick, name in enumerate(("bike", "cart")):
            path = dict(self.paths[name]["witness"])
            self.assertEqual(path["seen200+229806"], 0)
            self.assertEqual(path["seen210+42956"], pick)
            self.assertEqual(path["seen203+150904"], 0)
            self.assertEqual(self.events[name]["guard"], f"seen203+159042:{bool(pick)}")

    def test_running_twice_and_showing_strength(self):
        for pick, name in enumerate(("pretend-pain", "pass-pain")):
            path = dict(self.paths[name]["witness"])
            self.assertEqual(path["seen170+49474"], 1)
            self.assertEqual(path["seen170+96962"], 2)
            self.assertEqual(path["seen170+112668"], pick)
            self.assertIn("seen163+242864", path)
            self.assertEqual(self.events[name]["guard"], f"seen163+179244:{bool(pick)}")
        for name, site, pick, arm in (
            ("focus", "seen200+116674", 0, "seen203+54340:False"),
            ("strength", "seen210+15394", 1, "seen203+147344:True"),
        ):
            path = dict(self.paths[name]["witness"])
            self.assertEqual(path[site], pick)
            self.assertIn("seen203+150904", path)
            self.assertEqual(self.events[name]["guard"], arm)


class EditorialTerminology(unittest.TestCase):
    def assertTrilingual(self, values, label):
        self.assertIsInstance(values, list, label)
        self.assertEqual(len(values), 3, f"{label} must have zh/en/ja entries")
        for locale, text in enumerate(values):
            self.assertIsInstance(text, str, f"{label}[{locale}] must be a string")
            self.assertTrue(text.strip(), f"{label}[{locale}] must be non-empty")

    def assertSpoilerSeparated(self, summary, outcome, label):
        self.assertTrilingual(summary, f"{label} non-spoiler")
        self.assertTrilingual(outcome, f"{label} outcome")
        for locale, (hint, detail) in enumerate(zip(summary, outcome, strict=True)):
            self.assertNotEqual(hint.strip(), detail.strip(), f"{label}[{locale}] outcome must differ from hint")
            self.assertNotIn(detail.strip(), hint, f"{label}[{locale}] spoiler outcome must not leak into hint")

    def test_bandana_entries_have_complete_trilingual_metadata(self):
        notes = json.loads((ROOT / "AIR/notes.json").read_bytes())
        chapters = json.loads((ROOT / "AIR/events.json").read_bytes())["sections"]
        for site, chapter in (
            ("seen200+83088", "d20"),
            ("seen240+356356", "kano"),
        ):
            self.assertIn(site, notes)
            self.assertTrilingual(notes[site]["title"], f"AIR note {site} title")
            self.assertTrilingual(notes[site]["summary"], f"AIR note {site} summary")
            self.assertIn(chapter, chapters)
            self.assertTrilingual(chapters[chapter]["title"], f"AIR section {chapter} title")
            self.assertTrilingual(chapters[chapter]["summary"], f"AIR section {chapter} summary")

    def test_bus_retry_terminal_has_complete_trilingual_fields(self):
        ending = json.loads((ROOT / "AIR/events.json").read_bytes())["terminals"]["seen501+354776"]
        self.assertTrilingual(ending["title"], "AIR terminal seen501+354776 title")
        self.assertTrilingual(ending["retry"], "AIR terminal seen501+354776 retry")
        for locale, (title, retry) in enumerate(zip(ending["title"], ending["retry"], strict=True)):
            self.assertNotEqual(title.strip(), retry.strip(), f"AIR terminal retry[{locale}] must differ from title")

    def test_bridge_recovery_requires_both_july_20_choices(self):
        sections = json.loads((ROOT / "AIR/events.json").read_bytes())["sections"]
        self.assertTrilingual(sections["d22"]["title"], "AIR section d22 title")
        self.assertTrilingual(sections["d22"]["summary"], "AIR section d22 summary")

        _, code, starts, rows, _ = contexts("AIR")
        for bandana in (0, 1):
            for show in (0, 1):
                for school_gate in (0, 1):
                    crossing = {
                        "prior": [["seen200+83088", bandana], ["seen200+156408", show],
                                  ["seen220+15510", school_gate]],
                        "menu": "seen220+239686", "pick": 1,
                    }
                    path = plan(code, rows, dict(starts)["seen170", 0], crossing)
                    self.assertEqual(path is not None, bandana == show == 0)

    def test_recovery_hints_keep_named_outcomes_behind_spoiler_controls(self):
        catalog = json.loads((ROOT / "AIR/events.json").read_bytes())
        notes = json.loads((ROOT / "AIR/notes.json").read_bytes())
        story = catalog["events"]["haruko-story"]
        self.assertEqual(story["relatedEvent"], "alley")
        self.assertIn(story["relatedEvent"], catalog["events"])
        for item, field, label in (
            (catalog["sections"]["d21"], "summary", "section d21"),
            (story, "hint", "event haruko-story"),
            (notes["seen241+205452"], "summary", "note seen241+205452"),
            (notes["seen287+125524"], "summary", "note seen287+125524"),
        ):
            self.assertSpoilerSeparated(item[field], item["outcome"], label)

    def test_missing_invitation_links_upstream_requirements(self):
        data = json.loads((ROOT / "AIR/events.json").read_bytes())
        notes = json.loads((ROOT / "AIR/notes.json").read_bytes())
        gate = "gate/seen210+187066/0"
        self.assertEqual(notes["seen230+317108"]["checkGates"], [gate])
        self.assertEqual(data["terminals"]["seen444+22870"]["checkGates"], [gate, gate+"f", "gate/seen220+236156/0"])
        self.assertTrilingual(notes["seen220+161060"]["summary"], "AIR note seen220+161060 summary")
        paper = notes["seen230+196096"]
        self.assertSpoilerSeparated(paper["summary"], paper["outcome"], "note seen230+196096")

    def test_air_catalog_trilingual_field_completeness(self):
        catalog = json.loads((ROOT / "AIR/events.json").read_bytes())
        notes = json.loads((ROOT / "AIR/notes.json").read_bytes())
        for site, note in notes.items():
            self.assertTrilingual(note["title"], f"note {site} title")
            self.assertTrilingual(note["summary"], f"note {site} summary")
            for idx, option in enumerate(note["options"]):
                self.assertTrilingual(option, f"note {site} options[{idx}]")
            if "outcome" in note:
                self.assertSpoilerSeparated(note["summary"], note["outcome"], f"note {site}")
        for key, section in catalog["sections"].items():
            self.assertTrilingual(section["title"], f"section {key} title")
            self.assertTrilingual(section["summary"], f"section {key} summary")
            if "outcome" in section:
                self.assertSpoilerSeparated(section["summary"], section["outcome"], f"section {key}")
        for key, event in catalog["events"].items():
            self.assertTrilingual(event["title"], f"event {key} title")
            self.assertTrilingual(event["hint"], f"event {key} hint")
            if "outcome" in event:
                self.assertSpoilerSeparated(event["hint"], event["outcome"], f"event {key}")
        for key, terminal in catalog["terminals"].items():
            self.assertTrilingual(terminal["title"], f"terminal {key} title")
            self.assertTrilingual(terminal["retry"], f"terminal {key} retry")
