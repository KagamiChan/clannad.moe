"""Emit model contexts and replay inputs for the Lean catalog checker."""
import json
from pathlib import Path

from pak_search import EXIT
from steam_catalog import location
from steam_events import event_plans
from steam_goals import chapters, published, replay_inputs
from steam_paths import contexts, witnesses
from steam_references import references


ROOT = Path(__file__).resolve().parents[1]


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


if __name__ == "__main__":
    print(json.dumps({game: bundle(game) for game in ("Kanon", "AIR")}))
