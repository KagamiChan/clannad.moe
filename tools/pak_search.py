"""Symbolic closure of a pinned Steam script model. Run with python -B tools/pak_search.py SCRIPT.PAK.

Zero-initialized runs. Kanon carries the two ED flags on restart. AIR explores
DREAM, SUMMER and the extra entry separately, with the 69 saved DREAM values
feeding the bird chapter. These are conditional entries, not title unlock proofs.
"""
import argparse
from bisect import bisect_left
from collections import Counter
from functools import cache
from hashlib import sha256
import heapq
import json
from pathlib import Path
import re
from struct import unpack_from

from steam_records import DIGEST, JUMPS, MENU, SET, TEST, choices, decode, scenes, target

AIR = "10823e7b10ebb07829f167ac331a19538ef2cd505d14701becdb61705251fc5f"
COPY, ADD, SUB, TRANSFER, CALL, RETURN, EXIT = 0x100, 0x103, 0x104, 0x115, 0x116, 0x117, 0x319
# Assumptions for these builds. Record skipped opcode counts in the audit.
SKIP = {0x1A, 0x1B, 0x29, 0x2D, 0x30, 0x35, 0x36, 0x37, 0x3A, 0x41, 0x48,
        0x4A, 0x6B, 0x71, 0x7C, 0x89, 0x10B, 0x129, 0x12D, 0x12E, 0x130,
        0x134, 0x135, 0x136, 0x137, 0x13A, 0x13E, 0x141, 0x148, 0x14A,
        0x16B, 0x16D, 0x171, 0x17A, 0x17B, 0x17C, 0x182, 0x318, 0x324,
        0x32B, 0x34A, 0x377, 0x37C}


# Sparse ordered multi-valued decision diagram. An omitted register is zero.
# 0 denotes the empty set and 1 denotes the singleton all-zero valuation.
nodes = [(0, ()), (0, ())]
intern = {}


def rank(key):
    # Place each AIR saved flag beside its source to represent equality locally.
    return 2 * (key - 12000) + 1 if 12001 <= key <= 12069 else 2 * key


def node(key, branches):
    edges = tuple(sorted((v, child) for v, child in branches.items() if child))
    if not edges:
        return 0
    if len(edges) == 1 and edges[0][0] == 0:
        return edges[0][1]
    pair = (key, edges)
    if pair not in intern:
        intern[pair] = len(nodes)
        nodes.append(pair)
    return intern[pair]


def split(root, key):
    var, edges = nodes[root]
    return edges if var == key else ((0, root),)


@cache
def union(a, b):
    if a == b or not b:
        return a
    if not a:
        return b
    key = max(nodes[a][0], nodes[b][0], key=rank)
    out = dict(split(a, key))
    for value, child in split(b, key):
        out[value] = union(out.get(value, 0), child)
    return node(key, out)


@cache
def update(root, key, op, arg):
    """Filter or transform a single register across every valuation."""
    if not root:
        return 0
    var, edges = nodes[root]
    if rank(var) > rank(key):
        return node(var, {v: update(c, key, op, arg) for v, c in edges})
    out = {}
    for v, c in split(root, key):
        if op == "set":
            v = arg
        elif op == "add":
            v += arg
        elif not {"==": v == arg, "!=": v != arg, "<=": v <= arg, ">": v > arg}[op]:
            continue
        out[v] = union(out.get(v, 0), c)
    return node(key, out)


@cache
def project(root, low, high):
    if root < 2:
        return root
    key, edges = nodes[root]
    if low <= key <= high:
        return node(key, {v: project(c, low, high) for v, c in edges})
    result = 0
    for _, c in edges:
        result = union(result, project(c, low, high))
    return result


@cache
def size(root):
    return root if root < 2 else sum(size(c) for _, c in nodes[root][1])


def read(data):
    digest = sha256(data).hexdigest()
    game = {AIR: "AIR", DIGEST: "Kanon"}.get(digest)
    if not game:
        raise ValueError("Unknown SCRIPT.PAK digest")
    code = {}
    skipped = Counter()
    reads = set()
    for scene, chunk in scenes(data):
        for pc, (op, raw, after) in decode(chunk).items():
            arg = None
            if op == TEST:
                m = re.fullmatch(rb"\(#(\d+)(==|!=|<=)(\d+)\)\x00", raw[8:-4])
                if not m:
                    raise ValueError(f"Unknown guard at {scene}+{pc}")
                arg = int(m[1]), m[2].decode(), int(m[3]), target(raw)
                reads.add(arg[0])
            elif op in JUMPS:
                arg = target(raw)
            elif op == MENU:
                arg = unpack_from("<H", raw, 6)[0], len(choices(raw)["ja"])
            elif op in (1, SET):
                arg = unpack_from("<Hh", raw, 4 if op == 1 else 6)
            elif op in (ADD, SUB):
                arg = unpack_from("<H", raw, 6)[0], int(raw[10:-1]) * (1 if op == ADD else -1)
            elif op == COPY:
                dest, src = unpack_from("<H", raw, 6)[0], int(raw[11:-1])
                if (game != "AIR" or raw[10:11] != b"#" or not 1 <= min(dest, src) <= 69
                        or abs(dest - src) != 12000):
                    raise ValueError("Unsupported copy")
                arg = dest, src
                reads.add(src)
            elif op == TRANSFER:
                arg = raw[8:-1].decode("ascii")
            elif op == CALL:
                arg = raw[10:-5].decode("ascii"), target(raw)
            elif op in SKIP:
                skipped[hex(op)] += 1
                continue
            elif op not in (RETURN, 0x119, 0x19, EXIT):
                raise ValueError(f"Unknown opcode {op:#x} at {scene}+{pc}")
            code[scene, pc] = op, arg, after

    # Keep only writes to guard inputs, copy sources and potential ending flags.
    for key, (op, arg, _) in list(code.items()):
        if op in (1, SET, ADD, SUB) and arg[0] not in reads and not 12000 <= arg[0] < 13000:
            del code[key]
    return game, code, skipped


def search(game, code, *, fresh_only=False, system_inputs=False, observer=None):
    """Monotone worklist with exact call continuations and no depth cutoff."""
    offsets = {}
    for scene, pc in sorted(code):
        offsets.setdefault(scene, []).append(pc)
    states, pending, queue = {}, set(), []
    terminals, guards = {}, set()
    menus = {loc: arg[1] for loc, (op, arg, _) in code.items() if op == MENU}

    def push(scene, pc, stack, root, status=(0, False)):
        if not root:
            return
        points = offsets[scene]
        key = scene, points[bisect_left(points, pc)], stack, status
        old = states.get(key, 0)
        new = union(old, root)
        if new != old:
            states[key] = new
            if key not in pending:
                heapq.heappush(queue, key)
                pending.add(key)

    entries = ["seen050"] if game == "Kanon" else ["seen170", "seen700", "seen800"]
    initial = 1
    if observer and game == "Kanon":
        # Verify all four admitted histories directly. A new run clears the observer.
        for reg in (12001, 12002):
            initial = union(initial, update(initial, reg, "set", 1))
    for entry in entries:
        push(entry, 0, (), initial)
    while queue:
        key = heapq.heappop(queue)
        pending.remove(key)
        scene, pc, stack, status = key
        root = states[key]
        op, arg, after = code[scene, pc]
        if observer and op == MENU:
            root = observer.project(scene, pc, root)
        if op in JUMPS:
            after = arg
        elif op == TEST:
            reg, cmp, value, jump = arg
            inv = {"==": "!=", "!=": "==", "<=": ">"}[cmp]
            yes = update(root, reg, cmp, value)
            no = update(root, reg, inv, value)
            if system_inputs and reg in (24003, 24006, 24007):
                yes = no = root
            if yes:
                guards.add((scene, pc, True))
            if no:
                guards.add((scene, pc, False))
            if observer:
                name = f"{scene}+{pc}"
                push(scene, jump, stack, no, observer.branch(status, name, False))
                status = observer.branch(status, name, True)
            else:
                push(scene, jump, stack, no)
            root = yes
        elif op == MENU:
            reg, count = arg
            base, root = root, 0
            for i in range(count):
                selected = update(base, reg, "set", i)
                if observer:
                    push(scene, after, stack, selected, observer.pick(status, f"{scene}+{pc}", i))
                else:
                    root = union(root, selected)
            if observer:
                continue
        elif op in (1, SET, ADD, SUB):
            root = update(root, arg[0], "set" if op in (1, SET) else "add", arg[1])
        elif op == COPY:
            dest, src = arg
            # The 69 transferred flags are Boolean on these builds.
            left = update(root, src, "==", 0)
            right = update(root, src, "==", 1)
            if union(left, right) != root:
                raise ValueError("Non-Boolean transfer")
            root = union(update(left, dest, "set", 0), update(right, dest, "set", 1))
        elif op == TRANSFER:
            scene, after = arg, 0
        elif op == CALL:
            stack += ((scene, after),)
            scene, after = arg
        elif op in (RETURN, 0x119):
            (scene, after), stack = stack[-1], stack[:-1]
        elif op == EXIT:
            if observer:
                observer.finish(status, f"{scene}+{pc}")
                if game == "Kanon":
                    continue
            terminals[scene, pc] = union(terminals.get((scene, pc), 0), root)
            if not fresh_only and game == "Kanon":
                push("seen050", 0, (), project(root, 12001, 12002))
            if not fresh_only and (scene, pc) == ("seen241", 415282):
                push("seen163", 0, (), project(root, 12001, 12069), status)
            continue
        else:
            raise ValueError(f"Unresolved stop {op:#x} at {scene}+{pc}")
        push(scene, after, stack, root, status)

    reached = {(s, i) for s, i, _, _ in states}
    def missing(op):
        return [f"{s}+{p}" for (s, p), row in code.items()
                if row[0] == op and (s, p) not in reached]

    return dict(entries=entries, contexts=len(states), guard_arms=len(guards),
                menus=len(reached & menus.keys()), options=sum(menus[k] for k in reached & menus.keys()),
                missing_menus=missing(MENU), missing_exits=missing(EXIT),
                exits={f"{s}+{i}": size(r) for (s, i), r in sorted(terminals.items())},
                missing_guard_arms=[f"{s}+{i}:{v}" for (s, i), (op, _, _) in code.items()
                                    if op == TEST for v in (True, False) if (s, i, v) not in guards])


def air_flag_check(data, flag):
    """Overapproximate AIR from every chapter with either initial flag value.

    Walk raw records independently of the MDD and the reduced instruction list.
    Explore both arms of every other condition, even impossible choice sequences.
    """
    raw = {scene: decode(chunk) for scene, chunk in scenes(data)}
    todo = [(scene, 0, value) for scene in ("seen170", "seen163", "seen700", "seen800")
            for value in (0, 1)]
    visited = set()
    missing = {(s, pc) for s, records in raw.items()
               for pc, (op, _, _) in records.items() if op == MENU}
    guards = {}
    while todo:
        loc = todo.pop()
        if loc in visited:
            continue
        visited.add(loc)
        scene, pc, value = loc
        op, rec, after = raw[scene][pc]
        if op == EXIT:
            continue
        if op == MENU:
            missing.discard((scene, pc))
        elif op in JUMPS:
            after = target(rec)
        elif op == TRANSFER:
            scene, after = rec[8:-1].decode("ascii"), 0
        elif op == TEST:
            expr = rec[8:-5].decode("ascii")
            if expr.startswith(f"(#{flag}!") or expr.startswith(f"(#{flag}="):
                guards.setdefault(f"{scene}+{pc}", set()).add(value)
                if expr in (f"(#{flag}!={value})", f"(#{flag}=={1-value})"):
                    after = target(rec)
                elif expr not in (f"(#{flag}=={value})", f"(#{flag}!={1-value})"):
                    raise ValueError(expr)
            else:
                todo.append((scene, target(rec), value))
        elif op in (1, SET, COPY):
            dest = unpack_from("<H", rec, 4 if op == 1 else 6)[0]
            if dest == flag:
                if op == COPY:
                    # The copied source is untracked, regardless of the old value.
                    todo.extend((scene, after, bit) for bit in (0, 1))
                    continue
                else:
                    value = unpack_from("<H", rec, len(rec)-2)[0]
                    if value not in (0, 1):
                        raise ValueError("Expected a Boolean flag")
        elif op not in SKIP:
            raise ValueError(f"Unexpected AIR operation at {scene}+{pc}")
        todo.append((scene, after, value))
    return dict(flag=flag, values_at_guards={k: sorted(v) for k, v in guards.items()},
                missing_menus=sorted(f"{s}+{i}" for s, i in missing))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pak", type=Path)
    args = parser.parse_args()
    data = args.pak.read_bytes()
    game, code, skipped = read(data)
    report = dict(game=game, sha256=sha256(data).hexdigest(), assumed_inert=skipped,
                  independent_entries=search(game, code, fresh_only=True),
                  with_carry=search(game, code),
                  variable_system_inputs=search(game, code, system_inputs=True))
    if game == "AIR":
        report["single_flag_check"] = air_flag_check(data, 61)
    print(json.dumps(report, indent=2))
