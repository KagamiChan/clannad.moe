"""Build a choice DAG for the pinned Steam AIR script."""
from bisect import bisect_left
from collections import defaultdict
from functools import cache

from pak_search import COPY, EXIT, JUMPS, MENU, SET, TEST, TRANSFER

SAVE = ("seen241", 415282)
DREAM = "seen170"
BIRD = "seen163"
ENTRIES = (DREAM, "seen700", "seen800")


def compile_flow(code):
    offsets = defaultdict(list)
    for s, i in sorted(code):
        offsets[s].append(i)

    def at(s, i=0):
        return s, offsets[s][bisect_left(offsets[s], i)]

    edges = {}
    for k, (op, x, after) in code.items():
        s, i = k
        if op in JUMPS:
            targets = [at(s, x)]
        elif op == TRANSFER:
            targets = [at(x)]
        elif op == EXIT:
            targets = [at(BIRD)] if k == SAVE else []
        elif op == TEST:
            targets = [at(s, after), at(s, x[3])]
        elif op in (MENU, SET, COPY):
            targets = [at(s, after)]
        else:
            targets = []
        edges[k] = targets

    # Drop tests whose arms reconverge without a visible effect. Removing dead
    # writes can in turn make more conditions irrelevant to the choice graph.
    silent = {k for k, (op, _, _) in code.items() if op in JUMPS or op == TRANSFER}
    while True:
        def skip(k):
            seen = set()
            while k in silent:
                if k in seen:
                    raise ValueError("Silent cycle")
                seen.add(k)
                k = edges[k][0]
            return k

        flow = {k: tuple(map(skip, v)) for k, v in edges.items() if k not in silent}
        live = defaultdict(set)
        changed = True
        while changed:
            changed = False
            for k, targets in reversed(flow.items()):
                op, x, _ = code[k]
                regs = set().union(*(live[t] for t in targets))
                if op == TEST:
                    if targets[0] != targets[1]:
                        regs.add(x[0])
                elif op in (MENU, SET, COPY):
                    if x[0] in regs:
                        regs.remove(x[0])
                        if op == COPY:
                            regs.add(x[1])
                elif k == SAVE:
                    regs.intersection_update(range(12001, 12070))
                if regs != live[k]:
                    live[k] = regs
                    changed = True
        before = len(silent)
        for k, targets in flow.items():
            op, x, _ = code[k]
            if op == TEST and targets[0] == targets[1]:
                silent.add(k)
            if op in (SET, COPY) and x[0] not in live[targets[0]]:
                silent.add(k)
        if len(silent) == before:
            return flow, live, [skip(at(s)) for s in ENTRIES]


def graph(code):
    flow, live, entries = compile_flow(code)
    ids = {}
    rows = []

    def step(k, state):
        return visit(k, tuple(state.get(r, 0) for r in sorted(live[k])))

    @cache
    def visit(k, values):
        regs = dict(zip(sorted(live[k]), values))
        op, x, _ = code[k]
        ts = flow[k]
        if op == TEST:
            r, cmp, v, _ = x
            if cmp not in ("==", "!="):
                raise ValueError(cmp)
            yes = (regs[r] == v) == (cmp == "==")
            return step(ts[0 if yes else 1], regs)
        if op in (SET, COPY):
            regs[x[0]] = x[1] if op == SET else regs[x[1]]
            return step(ts[0], regs)
        if op == MENU:
            children = tuple(step(ts[0], {**regs, x[0]: i}) for i in range(x[1]))
        elif op == EXIT:
            children = tuple(step(t, {r: v for r, v in regs.items() if 12001 <= r <= 12069}) for t in ts)
        else:
            raise ValueError(k)
        row = k, children
        if row not in ids:
            ids[row] = len(rows)
            rows.append(row)
        return ids[row]

    roots = [step(k, {}) for k in entries]
    visit.cache_clear()
    return roots, rows


def bird_entries(rows, dream):
    """Project whether the player listened after declining on July 19."""
    from collections import deque
    todo = deque([(dream, False, ())])
    seen = set()
    starts = {}
    while todo:
        n, listened, prefix = todo.popleft()
        if (n, listened) in seen:
            continue
        seen.add((n, listened))
        key, children = rows[n]
        if key == SAVE:
            (bird,) = children
            name = f"{BIRD}/{int(listened)}"
            if starts.setdefault(name, (bird, prefix))[0] != bird:
                raise ValueError("Unexplained bird entry")
            continue
        for i, child in enumerate(children):
            todo.append((child, i == 0 if key == ("seen190", 183028) else listened, prefix + ((*key, i),)))
    return starts


def replay(code, scene, path, end, saved=None):
    """Check a witness against the uncollapsed control flow."""
    regs = dict(saved or {})
    steps = iter(path)
    pc = 0
    offsets = {}
    for s, i in sorted(code):
        offsets.setdefault(s, []).append(i)
    while True:
        pc = offsets[scene][bisect_left(offsets[scene], pc)]
        key = scene, pc
        op, x, pc = code[key]
        if op == MENU:
            loc, pick = next(steps, (None, None))
            if loc != key or not 0 <= pick < x[1]:
                raise ValueError(f"Invalid choice at {key}")
            regs[x[0]] = pick
        elif op == TEST:
            r, cmp, v, jump = x
            if (regs.get(r, 0) == v) != (cmp == "=="):
                pc = jump
        elif op == SET:
            regs[x[0]] = x[1]
        elif op == COPY:
            regs[x[0]] = regs.get(x[1], 0)
        elif op in JUMPS:
            pc = x
        elif op == TRANSFER:
            scene, pc = x, 0
        elif op == EXIT:
            if key != end or next(steps, None) is not None:
                raise ValueError(f"Unexpected exit {key}")
            return {r: v for r, v in regs.items() if 12001 <= r <= 12069}
        else:
            raise ValueError(key)
