"""Derive history-sensitive route losses before the actual route entrance."""
from collections import defaultdict
from graphlib import TopologicalSorter
import json
from pathlib import Path

from steam_catalog import location
from steam_paths import contexts
from pak_search import EXIT

ROOT = Path(__file__).resolve().parents[1] / "data/steam"


def opportunities(rows, goals):
    reachable = {}
    lost, kept = defaultdict(set), defaultdict(set)
    for i in TopologicalSorter({i: kids for i, (_, kids) in enumerate(rows)}).static_order():
        site, kids = rows[i]
        if not kids:
            reachable[i] = {goals[site]} if site in goals else set()
            continue
        reachable[i] = set().union(*(reachable[c] for c in kids))
        for j, child in enumerate(kids):
            lost[site,j].update(reachable[i] - reachable[child])
            kept[site,j].update(reachable[child])
    result = {}
    for site, kids in rows:
        if site in result or not any(lost[site,j] for j in range(len(kids))):
            continue
        result[site] = [
            dict(lose=sorted(lost[site,j] - kept[site,j]), risk=sorted(lost[site,j] & kept[site,j]))
            for j in range(len(kids))]
    return result


def from_game(game):
    _, code, _, rows, _ = contexts(game)
    graph = json.loads((ROOT / game / "graph.json").read_bytes())
    routes = json.loads((ROOT / game / "events.json").read_bytes())["routes"]
    goals = {k:v["section"] for k,v in graph["nodes"].items()
             if "marker" in v and v["section"] in routes}
    decisions = [(location(k), () if code[k][0] == EXIT else children) for k,children in (rows[i] for i in range(len(rows)))]
    return opportunities(decisions,goals)


if __name__ == "__main__":
    for name in ("Kanon","AIR"):
        path = ROOT / name / "opportunities.json"
        path.write_text(json.dumps(from_game(name),sort_keys=True,indent=2)+"\n")
