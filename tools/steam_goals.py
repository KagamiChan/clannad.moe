"""Compute goal-specific obligations over all model paths within one chapter."""
from graphlib import TopologicalSorter
import json
from pathlib import Path

from air_graph import DREAM, bird_entries
from steam_routes import routes
from pak_search import EXIT
from steam_catalog import location
from steam_paths import contexts


def plans(rows, roots, exits):
    order = list(TopologicalSorter({i: rows[i][1] for i in range(len(rows))}).static_order())
    index = {node: i for i, node in enumerate(order)}
    ordered = [(rows[n][0], [index[c] for c in rows[n][1]]) for n in order]
    results = routes(ordered, exits)
    outputs = []
    for root in roots:
        targets = {}
        for end, (must, witness) in sorted(results[index[root]].items()):
            steps = [[location(k), pick] for k, pick in witness]
            targets[location(end)] = dict(witness=steps, required=[
                step for step, choice in zip(steps, witness, strict=True) if choice in must])
        outputs.append(targets)
    return outputs


def chapters(game):
    _, _, starts, rows, _ = contexts(game)
    roots = {f"{name}/{h}": n for (name, h), n in starts}
    prefixes = {}
    if game == "AIR":
        for name, (node, prefix) in bird_entries(rows, roots[f"{DREAM}/0"]).items():
            roots[name] = node
            prefixes[name] = prefix
    return roots, prefixes


def goals(game):
    _, code, _, rows, _ = contexts(game)
    roots, _ = chapters(game)
    exits = {k for k, row in code.items() if row[0] == EXIT}
    return dict(zip(roots, plans(rows, roots.values(), exits), strict=True))


def replay_inputs(plans, prefixes):
    for name, targets in plans.items():
        scene, history = name.split("/")
        if name in prefixes:
            scene, history = DREAM, "0"
        for target, plan in targets.items():
            if "dreamWitness" in plan:
                scene, history = DREAM, "0"
            answers = list(prefixes.get(name, ()))
            for site, pick in [*plan.get("dreamWitness", []), *plan["witness"]]:
                s, pc = site.split("+")
                answers.append((s, int(pc), pick))
            s, pc = plan.get("exit", target).split("+")
            path = dict(entry=scene, history=int(history), answers=answers, exit=(s, int(pc)), plan=name)
            if "exit" in plan:
                path["event"] = target
            yield path


def published(game):
    path = Path(__file__).resolve().parents[1] / "data" / "steam" / game / "goals.json"
    actual = json.loads(path.read_bytes())
    if goals(game) != actual:
        raise ValueError(f"Outdated {game} goal data")
    _, prefixes = chapters(game)
    yield from replay_inputs(actual, prefixes)


if __name__ == "__main__":
    for game in ("Kanon", "AIR"):
        folder = Path(__file__).resolve().parents[1] / "data" / "steam" / game
        (folder / "goals.json").write_text(json.dumps(goals(game), sort_keys=True, indent=2) + "\n")
