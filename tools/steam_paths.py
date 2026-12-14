"""Produce location-based VM replay witnesses from the public models."""
from collections import deque
from functools import cache
import json
from pathlib import Path

import air_graph
import kanon_graph
from pak_search import EXIT


@cache
def contexts(game):
    path = Path(__file__).resolve().parents[1] / "formal" / "Steam" / f"{game}.json"
    model = json.loads(path.read_bytes())
    code = {(s, i): (op, arg, after) for s, i, op, arg, after in model["program"]}
    if game == "Kanon":
        roots, graph, _, points = kanon_graph.explore(code)
        roots, rows = kanon_graph.minimize(roots, graph)
        del graph
        starts = [("seen050", h) for h in range(4)]
    else:
        points = {}
        roots, rows = air_graph.graph(code)
        starts = [(s, 0) for s in air_graph.ENTRIES]

    return model, code, list(zip(starts, roots, strict=True)), rows, points


def witnesses(game):
    _, code, entries, rows, _ = contexts(game)

    def answer(key, pick):
        return () if code[key][0] == EXIT else ((*key, pick),)

    @cache
    def finish(n):
        key, children = rows[n]
        if code[key][0] == EXIT:
            return (), key
        options = []
        for i, child in enumerate(children):
            tail, end = finish(child)
            options.append((answer(key, i) + tail, end))
        return min(options, key=lambda item: len(item[0]))

    covered = set()
    for (entry, history), root in entries:
        pending = deque([(root, ())])
        seen = set()
        ends = set()
        while pending:
            n, prefix = pending.popleft()
            if n in seen:
                continue
            seen.add(n)
            key, children = rows[n]
            if code[key][0] == EXIT and key not in ends:
                yield dict(entry=entry, history=history, answers=prefix, exit=key)
                ends.add(key)
            for i, child in enumerate(children):
                picks = prefix + answer(key, i)
                pending.append((child, picks))
                if (key, i) not in covered:
                    tail, end = finish(child)
                    yield dict(entry=entry, history=history, answers=picks + tail, exit=end)
                    covered.add((key, i))
                    ends.add(end)
