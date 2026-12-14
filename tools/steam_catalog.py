"""Compare the publication DAG with every reachable reduced VM context."""
from air_graph import BIRD
from kanon_graph import CLEAR_BITS
from pak_search import EXIT
from steam_paths import contexts


def location(key):
    return f"{key[0]}+{key[1]}"


def passes(test, picks, score, history):
    op, *args = test
    if op == "carried":
        if args[0] in picks:
            return picks[args[0]] == args[1]
        if history is None:
            return None
        return bool(history)
    if op == "picked":
        return picks.get(args[0]) == args[1]
    if op == "visited":
        return args[0] in picks
    if op == "score":
        return score >= args[0]
    if op == "clear":
        return None if history is None else bool(history & CLEAR_BITS[args[0]])
    results = [passes(t, picks, score, history) for t in args]
    if op == "not":
        (value,) = results
        return None if value is None else not value
    if op == "and":
        if False in results:
            return False
        return None if None in results else True
    if op == "or":
        if True in results:
            return True
        return None if None in results else False
    raise ValueError(f"Unknown predicate {op}")


def references(test):
    op, *args = test
    if op in ("picked", "visited", "carried"):
        yield args[0]
    elif op == "score":
        yield "score"
    elif op != "clear":
        for arg in args:
            yield from references(arg)


def verify_graph(game, graph):
    model, code, entries, rows, points = contexts(game)
    nodes = graph["nodes"]
    roots = {name: location(rows[n][0]) for (name, _), n in entries}
    markers = {f"{s}+{pc+14}": m for s, pc, m in model["markers"]}
    sites = {}
    for n in range(len(rows)):
        key, children = rows[n]
        loc = location(key)
        sites.setdefault(loc, []).append(n)
        if code[key][0] == EXIT and children:
            for child in children:
                roots[BIRD] = location(rows[child][0])
    if graph["build"] != model["build"] or roots != graph["entries"]:
        raise ValueError("Wrong build or chapter entries")

    visited, active = set(), set()

    def visit(loc):
        if loc in active:
            raise ValueError(f"Cycle at {loc}")
        if loc in visited:
            return
        active.add(loc)
        node = nodes[loc]
        if "test" in node:
            visit(node["yes"])
            visit(node["no"])
        for dst in node.get("options", []):
            visit(dst)
        active.remove(loc)
        visited.add(loc)

    for root in roots.values():
        visit(root)
    gates = {loc for loc, node in nodes.items() if "test" in node}
    if visited != nodes.keys() or nodes.keys() - gates != sites.keys():
        raise ValueError("Disconnected or missing nodes")

    used = set()
    menus = options = exits = 0
    for loc, ids in sites.items():
        node = nodes[loc]
        key = rows[ids[0]][0]
        if code[key][0] == EXIT:
            if node["marker"] != markers.get(loc) or "options" in node:
                raise ValueError(f"Wrong terminal at {loc}")
            exits += 1
            continue
        menus += 1
        targets = node["options"]
        options += len(targets)
        if len(targets) != code[key][1][1] or tuple(node.get("score", [0]*len(targets))) != tuple(
                points.get(key, [0]*len(targets))):
            raise ValueError(f"Wrong options or score at {loc}")
        if gates.isdisjoint(targets):
            for n in ids:
                if targets != [location(rows[c][0]) for c in rows[n][1]]:
                    raise ValueError(f"False shortcut at {loc}")
            continue

        # Retain only the history read by gates up to the next menu.
        pending = list(targets)
        deps = set()
        while pending:
            dst = pending.pop()
            if dst in gates:
                gate = nodes[dst]
                deps.update(references(gate["test"]))
                pending.extend([gate["yes"], gate["no"]])
        for ref in deps - {"score"}:
            if ref not in nodes or "options" not in nodes[ref]:
                raise ValueError(f"Unknown menu {ref}")
        for (_, history), root in entries:
            seen = set()
            todo = [(root, {}, 0)]
            while todo:
                n, picks, score = todo.pop()
                tag = n, frozenset(picks.items()), score
                if tag in seen:
                    continue
                seen.add(tag)
                source, children = rows[n]
                menu = location(source)
                for i, child in enumerate(children):
                    updated = picks | {menu: i} if menu in deps else picks
                    total = score
                    if "score" in deps and source in points:
                        total += points[source][i]
                    if source != key:
                        todo.append((child, updated, total))
                        continue
                    dst = targets[i]
                    while dst in gates:
                        gate = nodes[dst]
                        arm = passes(gate["test"], updated, total, history)
                        used.add((dst, arm))
                        dst = gate["yes" if arm else "no"]
                    if dst != location(rows[child][0]):
                        raise ValueError(f"Wrong condition at {loc} option {i}")
    if len(used) != len(gates) * 2:
        raise ValueError("Unsupported condition arm")
    return menus, options, exits


def transitions(graph, routes):
    """Label route boundaries on actual edges. A later entry can still be possible."""
    from functools import cache
    nodes = graph["nodes"]

    def targets(node):
        if "test" in node:
            return [node["yes"], node["no"]]
        return node.get("options", [])

    @cache
    def downstream(site):
        node = nodes[site]
        return {node["section"]}.union(*(downstream(t) for t in targets(node)))

    result = {}
    for site, node in nodes.items():
        source = node["section"]
        edges = targets(node)
        sections = [nodes[t]["section"] for t in edges]
        entering = (set(sections) & set(routes)) - {source}
        badges = []
        for target, section in zip(edges, sections, strict=True):
            effect = {}
            if section != source and source in routes:
                effect["leave"] = source
            if section in entering:
                effect["enter"] = section
            missed = entering - downstream(target)
            if missed:
                effect["miss"] = sorted(missed)
            badges.append(effect)
        if any(badges):
            result[site] = badges
    return result
