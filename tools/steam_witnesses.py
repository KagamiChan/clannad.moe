"""Emit model contexts and replay inputs for the Lean catalog checker."""
import argparse
import json
from pathlib import Path
import sys
import unittest

from pak_search import EXIT
from steam_catalog import location
from steam_events import event_plans
from steam_goals import chapters, published, replay_inputs
from steam_paths import contexts, witnesses
from steam_references import references


ROOT = Path(__file__).resolve().parents[1]
UNIT_TEST_PATTERNS = ("test_steam*.py", "test_pak_search.py", "test_air_graph.py", "test_kanon_graph.py")


def with_scores(rows, roots, gains):
    """Split a decision state only when a different cumulative score reaches it."""
    indexes, pending, states, scores = {}, [], [], []

    def intern(i, score):
        if (i, score) not in indexes:
            indexes[i, score] = len(pending)
            pending.append((i, score))
        return indexes[i, score]

    starts = {name: intern(i, 0) for name, i in roots.items()}
    for i, score in pending:
        row = rows[i]
        children = [intern(child, score + gain) for child, gain in
                    zip(row["children"], gains.get(row["site"], ()), strict=True)]
        states.append(dict(site=row["site"], children=children))
        scores.append(score)
    return states, starts, scores


def bundle(game):
    _, code, _, rows, points = contexts(game)
    roots, _ = chapters(game)
    states = []
    for n in range(len(rows)):
        key, children = rows[n]
        # A chapter exit is terminal even when it supplies a later entry.
        states.append(dict(site=location(key), children=[] if code[key][0] == EXIT else children))
    guards = ROOT / "formal" / "Steam" / f"{game}.guards.json"
    paths = [*witnesses(game), *published(game)]
    first_reference = len(paths)
    paths.extend(references(game))
    paths.extend(json.loads(guards.read_bytes()))
    events = ROOT / "data" / "steam" / game / "event-goals.json"
    plans = json.loads(events.read_bytes())
    if event_plans(game) != plans:
        raise ValueError(f"Outdated {game} event paths")
    paths.extend(replay_inputs(plans, {}))
    result = dict(paths=paths, rows=states, roots=roots, referenceStart=first_reference)
    if game == "Kanon":
        gains = {location(k): values for k, values in points.items()}
        result["rows"], result["roots"], result["scores"] = with_scores(states, roots, gains)
    if game == "AIR":
        from air_graph import BIRD, SAVE
        # Annotate the source exit while keeping the chapters disconnected.
        result["listened"] = [i for i, (key, children) in enumerate(rows)
                              if key == SAVE and children == (roots[f"{BIRD}/1"],)]
    return result


def run_tests():
    tools_dir = str(Path(__file__).resolve().parent)
    loader = unittest.TestLoader()
    suite = unittest.TestSuite()
    for pattern in UNIT_TEST_PATTERNS:
        suite.addTests(loader.discover(tools_dir, pattern=pattern))
    result = unittest.TextTestRunner(stream=sys.stderr, verbosity=1).run(suite)
    if not result.wasSuccessful():
        sys.exit(1)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true",
                        help="Run Steam Python unit tests before emitting witnesses in the same process.")
    parser.add_argument("--test-only", action="store_true",
                        help="Run Steam Python unit tests and exit without emitting witnesses.")
    parser.add_argument("--list-test-patterns", action="store_true",
                        help="Print the Steam Python unit test filename patterns as JSON and exit.")
    parser.add_argument("--output", type=Path,
                        help="Write the witness JSON bundle to a file instead of stdout.")
    args = parser.parse_args(argv)
    if args.list_test_patterns:
        print(json.dumps(list(UNIT_TEST_PATTERNS)))
        return
    if args.test or args.test_only:
        run_tests()
    if args.test_only:
        return
    payload = json.dumps({game: bundle(game) for game in ("Kanon", "AIR")})
    if args.output:
        args.output.write_text(payload + "\n", encoding="utf-8")
    else:
        print(payload)


if __name__ == "__main__":
    main()
