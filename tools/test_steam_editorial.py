"""Publication fields stay aligned with the verified graph in all three languages."""
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1] / "data" / "steam"


class EditorialTests(unittest.TestCase):
    def localized(self, text):
        self.assertEqual(len(text), 3)
        for value in text:
            self.assertIsInstance(value, str)
            self.assertTrue(value.strip())

    def test_menu_notes_and_gate_labels(self):
        for game in ("Kanon", "AIR"):
            folder = ROOT / game
            graph = json.loads((folder / "graph.json").read_bytes())["nodes"]
            notes = json.loads((folder / "notes.json").read_bytes())
            self.assertEqual(notes.keys(), {k for k, n in graph.items() if "options" in n})
            for key, note in notes.items():
                self.localized(note["title"])
                self.localized(note["summary"])
                self.assertEqual(len(note["options"]), len(graph[key]["options"]))
                for value in note["options"]:
                    self.localized(value)
            labels = json.loads((folder / "conditions.json").read_bytes())
            self.assertEqual(labels.keys(), {k for k, n in graph.items() if "test" in n})
            for title in labels.values():
                self.localized(title)
                self.assertNotIn("是否", title[0])
                self.assertTrue(title[2].endswith("か"))
                self.assertFalse(any(t.endswith(("?", "？")) for t in title))

    def test_chapter_and_event_bindings(self):
        for game in ("AIR", "Kanon"):
            folder = ROOT / game
            graph = json.loads((folder / "graph.json").read_bytes())
            nodes = graph["nodes"]
            content = json.loads((folder / "events.json").read_bytes())
            self.assertEqual(content["terminals"].keys(), {k for k, n in nodes.items() if "marker" in n})
            self.assertEqual(content["sections"].keys(), {n["section"] for n in nodes.values()})
            entries = set(graph["entries"].values())
            for node in nodes.values():
                targets = node.get("options", []) if "test" not in node else [node["yes"], node["no"]]
                entries.update(t for t in targets if nodes[t]["section"] != node["section"])
            for name, section in content["sections"].items():
                self.localized(section["title"])
                self.localized(section["summary"])
                self.assertEqual(set(section["entries"]), {k for k in entries if nodes[k]["section"] == name})
            for terminal in content["terminals"].values():
                self.localized(terminal["title"])
                self.localized(terminal["retry"])
            for event in content["events"].values():
                self.localized(event["title"])
                self.localized(event["hint"])
                self.assertIn(event["pick"], range(len(nodes[event["menu"]]["options"])))

    def test_air_rejoining_events(self):
        events = json.loads((ROOT / "AIR/events.json").read_bytes())["events"]
        for name, pc, prior in (("kitchen", 84742, 93886), ("cards", 94200, 96480)):
            self.assertEqual(events[name]["guard"], f"seen233+{pc}:False")
            self.assertEqual(events[name]["prior"], [[f"seen230+{prior}", 0]])

    def test_route_transitions(self):
        for game in ("Kanon", "AIR"):
            from steam_catalog import transitions
            folder = ROOT / game
            graph = json.loads((folder / "graph.json").read_bytes())
            content = json.loads((folder / "events.json").read_bytes())
            self.assertEqual(content["transitions"], transitions(graph, content["routes"]))
            if game == "Kanon":
                self.assertEqual(content["transitions"]["seen166+37308"],
                                 [{"miss": ["makoto"]}, {"enter": "makoto"}])
                self.assertEqual(content["transitions"]["seen248+107036"][0],
                                 {"leave": "mai", "enter": "sayuri"})

    def test_plan_indexes_by_history(self):
        for game in ("Kanon", "AIR"):
            folder = ROOT / game
            report = json.loads((folder / "verification.json").read_bytes())
            used = set()
            for field, file in (("goalWitnessIndexes", "goals.json"),
                                ("eventPlanWitnessIndexes", "event-goals.json")):
                plans = json.loads((folder / file).read_bytes())
                indexes = report[field]
                self.assertEqual(indexes.keys(), plans.keys())
                for start, targets in plans.items():
                    self.assertEqual(indexes[start].keys(), targets.keys())
                    for i in indexes[start].values():
                        self.assertIn(i, range(report["executableWitnesses"]))
                        self.assertNotIn(i, used)
                        used.add(i)

    def test_evidence_reports(self):
        for game in ("Kanon", "AIR"):
            folder = ROOT / game
            report = json.loads((folder / "verification.json").read_bytes())
            events = json.loads((folder / "events.json").read_bytes())
            self.assertEqual(report["eventWitnessIndexes"].keys(), events["events"].keys())
            self.assertEqual(report["exits"], len(events["terminals"]))
            self.assertEqual(report["game"], game)
            goals = json.loads((folder / "goals.json").read_bytes())
            plans = [plan for chapter in goals.values() for plan in chapter.values()]
            self.assertEqual(report["requiredChoices"], sum(len(p["required"]) for p in plans))
            self.assertEqual(report["optionalChoices"] + report["requiredChoices"],
                             sum(len(p["witness"]) for p in plans))
            nodes = json.loads((folder / "graph.json").read_bytes())["nodes"]
            for table, sites in (("gateWitnessIndexes", {k for k,v in nodes.items() if "test" in v}),
                                 ("guardWitnessIndexes", None)):
                indexes = report[table]
                if sites is not None:
                    self.assertEqual(indexes.keys(), {site + ":" + arm for site in sites
                                                       for arm in ("True", "False")})
                else:
                    self.assertEqual(len(indexes), report["guardArms"])
                self.assertTrue(all(i in range(report["executableWitnesses"]) for i in indexes.values()))

    def test_every_option_and_exit_has_a_replay_index(self):
        for game in ("Kanon", "AIR"):
            folder = ROOT / game
            report = json.loads((folder / "verification.json").read_bytes())
            nodes = json.loads((folder / "graph.json").read_bytes())["nodes"]
            indexed = report["optionWitnessIndexes"]
            self.assertEqual(indexed.keys(), {k for k, v in nodes.items() if "options" in v})
            for key, indexes in indexed.items():
                self.assertEqual(len(indexes), len(nodes[key]["options"]))
                self.assertTrue(all(i in range(report["executableWitnesses"]) for i in indexes))
            self.assertEqual(report["exitWitnessIndexes"].keys(), {k for k, v in nodes.items() if "marker" in v})

    def test_default_fields_and_outcomes(self):
        for game in ("Kanon", "AIR"):
            folder = ROOT / game
            content = json.loads((folder / "events.json").read_bytes())
            notes = json.loads((folder / "notes.json").read_bytes())
            for records, field in ((notes, "summary"), (content["sections"], "summary"),
                                   (content["events"], "hint")):
                for site, record in records.items():
                    if "outcome" in record:
                        self.localized(record["outcome"])
                        self.assertNotEqual(record["outcome"], record[field])
                    for text in record[field]:
                        self.assertNotRegex(text, r"结局|結末|バッドエンド|グッドエンド|(?i:\bending[s]?\b)", site)
            for event in content["events"].values():
                if "relatedEvent" in event:
                    self.assertIn(event["relatedEvent"], content["events"])
