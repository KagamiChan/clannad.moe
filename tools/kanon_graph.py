"""Construct a concrete choice graph from the reduced Kanon script."""

from bisect import bisect_left
from collections import defaultdict, deque
from operator import eq, ne, le

from pak_search import ADD, CALL, EXIT, JUMPS, MENU, RETURN, SET, SUB, TEST, TRANSFER


CLEAR_BITS = {12001: 1, 12002: 2}


def expand(code):
    """Specialize each call to its continuation, retaining distinct guard arms."""
    points = defaultdict(list)
    for s, i in sorted(code):
        points[s].append(i)

    def at(s, i, stack):
        return s, points[s][bisect_left(points[s], i)], stack

    start = at("seen050", 0, ())
    todo = [start]
    graph = {}
    while todo:
        key = todo.pop()
        if key in graph:
            continue
        s, pc, stack = key
        op, arg, after = code[s, pc]
        if op == EXIT:
            edges = ()
        elif op == TRANSFER:
            edges = (at(arg, 0, stack),)
        elif op == CALL:
            edges = (at(*arg, stack + (at(s, after, stack),)),)
        elif op in (RETURN, 0x119):
            edges = (stack[-1],)
        elif op in JUMPS:
            edges = (at(s, arg, stack),)
        elif op == TEST:
            edges = (at(s, arg[3], stack), at(s, after, stack))
        elif op in (SET, ADD, SUB, MENU):
            edges = (at(s, after, stack),)
        else:
            raise ValueError(key)
        graph[key] = edges
        todo.extend(edges)
    return graph, start


def compile_graph(code):
    graph, start = expand(code)
    # The pinned program only tests Boolean flags, small counters and menu indices.
    regs = sorted({arg[0] for op, arg, _ in code.values() if op in (SET, ADD, SUB, MENU, TEST)})
    shift = {k: i * 8 for i, k in enumerate(regs)}
    pred = defaultdict(list)
    live = dict.fromkeys(graph, 0)
    todo = deque(graph)
    for key, edges in graph.items():
        for edge in edges:
            pred[edge].append(key)
    while todo:
        key = todo.pop()
        op, arg, _ = code[key[:2]]
        mask = 0
        for edge in graph[key]:
            mask |= live[edge]
        if op in (SET, MENU):
            mask &= ~(255 << shift[arg[0]])
        elif op in (ADD, SUB, TEST):
            mask |= 255 << shift[arg[0]]
        if mask != live[key]:
            live[key] = mask
            todo.extend(pred[key])
    program = {}
    for key, edges in graph.items():
        op, arg, _ = code[key[:2]]
        bit = shift[arg[0]] if op in (SET, ADD, SUB, MENU, TEST) else 0
        program[key] = op, arg, bit, edges, live[key]
    return program, start, shift


def explore(code):
    program, start, shift = compile_graph(code)
    guards = set()
    cache = {}
    points = {}

    def advance(key, state):
        trail = []
        delta = 0
        steps = 0
        while True:
            op, arg, bit, edges, mask = program[key]
            state &= mask
            if op in (EXIT, MENU):
                end = key, state
                break
            if (key, state) in cache:
                end, remaining = cache[key, state]
                delta += remaining
                break
            steps += 1
            if steps > len(program):
                raise ValueError("Unresolved deterministic loop")
            branch = 0
            if op == TEST:
                _, cmp, n, _ = arg
                branch = {"==": eq, "!=": ne, "<=": le}[cmp](state >> bit & 255, n)
                guards.add((*key[:2], branch))
                if arg[0] != 6004:
                    trail.append(((key, state), delta))
            elif op in (ADD, SUB):
                if not 0 <= (state >> bit & 255) + arg[1] <= 255:
                    raise ValueError(f"Counter outside byte range at {key}")
                state += arg[1] << bit
                if arg[0] == 6005:
                    delta += arg[1]
            elif op == SET:
                if not 0 <= arg[1] <= 255:
                    raise ValueError(key)
                state |= arg[1] << bit
            key = edges[branch]
        for pair, prior in trail:
            cache[pair] = end, delta - prior
        return end, delta

    roots = [
        advance(start, sum(bool(h & mask) << shift[reg] for reg, mask in CLEAR_BITS.items()))[0]
        for h in range(4)
    ]
    queue = deque(roots)
    graph = {}
    while queue:
        node = queue.popleft()
        if node in graph:
            continue
        key, state = node
        op, arg, bit, edges, _ = program[key]
        children = ()
        if op == MENU:
            children, gains = zip(*(advance(edges[0], state | (i << bit)) for i in range(arg[1])))
            if points.setdefault(key[:2], gains) != gains:
                raise ValueError(f"History-dependent counter change at {key}")
        graph[node] = children
        queue.extend(children)
    return roots, graph, guards, points


def minimize(roots, graph):
    """Merge only identical future menu/exit behavior, including cycles."""
    indexes = {node: i for i, node in enumerate(graph)}
    sites = [key[:2] for key, _ in graph]
    children = [tuple(indexes[c] for c in row) for row in graph.values()]
    groups = dict.fromkeys(sites)
    ids = {loc: i for i, loc in enumerate(groups)}
    colors = [ids[loc] for loc in sites]
    while True:
        parts = {}
        new = []
        for color, row in zip(colors, children):
            signature = (color, *(colors[i] for i in row))
            new.append(parts.setdefault(signature, len(parts)))
        if len(parts) == len(groups):
            colors = new
            break
        colors, groups = new, parts
    result = {}
    for i, color in enumerate(colors):
        if color not in result:
            result[color] = (sites[i], [colors[j] for j in children[i]])
    return [colors[indexes[r]] for r in roots], result
