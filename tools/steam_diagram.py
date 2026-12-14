"""Derive single-entry drawing groups without changing story or route membership."""
from collections import Counter, defaultdict
import json
from pathlib import Path


def diagram(graph):
    nodes = graph["nodes"]
    outgoing = {}
    owners = {}
    for site, node in nodes.items():
        if "marker" in node:
            continue
        outgoing[site] = node["options"] if "options" in node else [node["yes"], node["no"]]
        owners[site] = node["section"]

    # Combine a split entry or an isolated decision with its sole upstream
    # group. Multiple incoming edges at the same node count as one entry.
    while True:
        groups, entries, parents = defaultdict(list), defaultdict(set), defaultdict(set)
        for site, owner in owners.items():
            groups[owner].append(site)
            for dst in outgoing[site]:
                if dst in owners and owners[dst] != owner:
                    entries[owners[dst]].add(dst)
                    parents[owners[dst]].add(owner)
        for root in graph["entries"].values():
            if root in owners:
                entries[owners[root]].add(root)
        for owner, members in groups.items():
            if len(entries[owner]) == 1 and len(members) > 1:
                continue
            if len(parents[owner]) != 1:
                raise ValueError(f"No unique upstream group for {owner}")
            parent, = parents[owner]
            for site in members:
                owners[site] = parent
            break
        else:
            break

    counts = Counter(dst for links in outgoing.values() for dst in links)
    hidden = {"join/" + dst: dst for dst, count in counts.items() if count > 1}
    links = {site: ["join/" + dst if counts[dst] > 1 else dst for dst in dests]
             for site, dests in outgoing.items()}
    views = {next(iter(entries[k])): {site: links[site] for site in members}
             for k, members in groups.items()}
    return dict(build=graph["build"], groups=views, hidden=hidden)


if __name__ == "__main__":
    for game in ("Kanon", "AIR"):
        root = Path(__file__).resolve().parents[1] / "data/steam" / game
        view = diagram(json.loads((root / "graph.json").read_bytes()))
        (root / "diagram.json").write_text(json.dumps(view, sort_keys=True, indent=2) + "\n")
