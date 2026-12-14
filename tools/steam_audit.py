"""Inventory the pinned archive fields outside the reduced story program."""
import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
from struct import unpack_from

from pak_search import ADD, CALL, COPY, EXIT, SKIP, SUB, TRANSFER
from steam_model import compile_model, dispatches, filtered_counts
from steam_records import JUMPS, MENU, SET, TEST, archive_entries, decode


def system_script(chunk):
    """The system flag utility is a separate script with its own selector format."""
    counts, selectors, exits = Counter(), [], []
    for pc, (op, raw, _) in decode(chunk).items():
        counts[hex(op)] += 1
        if op == 0x17E:
            reg, mode, n = unpack_from("<3H", raw, 6)
            if len(raw) != 14 + 2 * n or raw[-2:] != bytes(2):
                raise ValueError(f"Invalid system selector at {pc}")
            options = raw[12:-2].decode("utf-16le").splitlines()
            selectors.append([pc, reg, mode, len(options)])
        elif op == EXIT:
            exits.append([pc, unpack_from("<H", raw, 6)[0]])
        elif op == TEST:
            if raw[8:-5] not in (b"(#22001==1)", b"(#22001==2)"):
                raise ValueError(f"Unknown system guard at {pc}")
        elif op == 1:
            if unpack_from("<2H", raw, 4) != (30003, 1):
                raise ValueError(f"Unexpected system write at {pc}")
        elif op not in (0xF, 0x78, 0x7B, 0x11F, 0x178, 0x17B):
            raise ValueError(f"Unknown system opcode {op:#x} at {pc}")
    return dict(opcodes=counts, selectors=selectors, exits=exits)


def register_names(chunk):
    """Index names by digest so no story text from the symbol table is exported."""
    result = {}
    pos = 0
    while pos < len(chunk):
        reg = str(unpack_from("<H", chunk, pos)[0])
        end = chunk.index(b"\0", pos + 2)
        if reg in result:
            raise ValueError(f"Duplicate variable {reg}")
        name = chunk[pos + 2:end]
        name.decode("utf-8")
        result[reg] = sha256(name).hexdigest()
        pos = end + 1
    return result


def string_keys(game, chunk):
    keys = set()
    for _, raw, _ in decode(chunk).values():
        scene, pos = None, 6
        if game == "AIR":
            n = -unpack_from("<h", raw, 6)[0]
            scene, pos = raw[8:8+n].decode("ascii"), 9 + n
        keys.add((scene, unpack_from("<H", raw, pos)[0]))
    return keys


def string_references(game, scene, raw, keys):
    """0x10b uses three global IDs in Kanon and one scene-local ID in AIR."""
    count = 3 if game == "Kanon" else 1
    if len(raw) != 10 + 2 * count or unpack_from("<2H", raw, 6) != (1, 0):
        raise ValueError(f"Unexpected 0x10b layout in {scene}")
    scope = None if game == "Kanon" else scene
    for key in unpack_from(f"<{count}H", raw, 10):
        if (scope, key) not in keys:
            raise ValueError(f"Unknown string reference {key} in {scene}")
    return count


def unwritten_guards(rows):
    """Both arms must reach the same retained non-jump with no intervening effects."""
    written = {arg[0] for _, _, op, arg, _ in rows if op in (1, SET, MENU, ADD, SUB, COPY)}
    offsets = defaultdict(list)
    jumps = {}
    for scene, pc, op, arg, _ in rows:
        offsets[scene].append(pc)
        if op in JUMPS:
            jumps[scene, pc] = arg

    def destination(scene, pos):
        points, visited = offsets[scene], set()
        while True:
            i = bisect_left(points, pos)
            if i == len(points) or i in visited:
                raise ValueError(f"Non-terminating guard arm at {scene}+{pos}")
            visited.add(i)
            pc = points[i]
            if (scene, pc) not in jumps:
                return pc
            pos = jumps[scene, pc]

    result = {}
    for scene, pc, op, arg, after in rows:
        if op == TEST and arg[0] not in written:
            join = destination(scene, after)
            if destination(scene, arg[-1]) != join:
                raise ValueError(f"Unwritten register arms diverge at {scene}+{pc}")
            result[f"{scene}+{pc}"] = [arg[0], join]
    return result


def verify_audit(model, audit):
    if any(audit[k] != model[k] for k in ("game", "sha256", "build", "compiler")):
        raise ValueError("Archive audit identity mismatch")
    rows = model["program"]
    read = {arg[0] for _, _, op, arg, _ in rows if op == TEST}
    read.update(arg[1] for _, _, op, arg, _ in rows if op == COPY)
    filtered = Counter()
    for op, reg, count in audit["filteredWrites"]:
        if reg in read or 12000 <= reg < 13000 or count <= 0:
            raise ValueError(f"Unsafe filtered write to {reg}")
        filtered[op] += count
    if filtered != filtered_counts(model):
        raise ValueError("Incomplete filtered writes")
    if {op: item["count"] for op, item in audit["operands"].items()} != model["opcodes"]:
        raise ValueError("Incomplete opcode inventory")
    if audit["stringReferences"] != model["opcodes"]["0x10b"] * (3 if model["game"] == "Kanon" else 1):
        raise ValueError("Incomplete string references")
    if unwritten_guards(rows) != audit["unwrittenGuards"]:
        raise ValueError("Incorrect unwritten guard evidence")
    if audit["zeroAssignments"] != zero_assignments(rows):
        raise ValueError("Incorrect zero assignments")
    exits = {f"{s}+{pc}" for s, pc, op, _, _ in rows if op == EXIT}
    if set(audit["exitOperands"]) != exits:
        raise ValueError("Incomplete exit operands")
    menus = dispatches(model)
    if set(audit["menuFields"]) != menus.keys():
        raise ValueError("Incomplete menu inventory")
    total = 0
    by_scene = defaultdict(list)
    for scene, pc, op, arg, _ in rows:
        if op == MENU:
            by_scene[scene].append((f"{scene}+{pc}", arg[1]))
    for scene in audit["sceneOrder"]:
        seq = 0x4000
        for i, (loc, count) in enumerate(by_scene[scene]):
            base, index, cursor, mode = audit["menuFields"][loc]
            if (base, index, cursor) != (total, i, seq) or mode not in (0, 1):
                raise ValueError(f"Invalid menu fields at {loc}")
            total += count
            seq += 2 * count + 1
    if Counter(audit["sceneOrder"]) != Counter(model["entries"].keys()):
        raise ValueError("Incorrect scene inventory")


def zero_assignments(rows):
    return [[s, pc, arg[0]] for s, pc, op, arg, _ in rows if op in (1, SET) and arg[1] == 0]


def audit_archive(data):
    model = compile_model(data)
    audit = {k: model[k] for k in ("game", "sha256", "build", "compiler")}
    rows = model["program"]
    retained = {(s, pc) for s, pc, *_ in rows}
    boundaries, auxiliary, exits, starts, menus = {}, {}, {}, {}, {}
    lengths, operands = defaultdict(Counter), defaultdict(sha256)
    filtered, delimiters = Counter(), Counter()
    entries = dict(archive_entries(data))
    keys = string_keys(model["game"], entries["_varstr"])
    declarations = {"_varstr": 0x11D, "_arflag": 0x11F, "_colorbg": 0x120, "_shakelist": 0x122}
    audit["declarations"] = {}
    audit["stringReferences"] = 0
    for s, chunk in entries.items():
        if s.startswith("_"):
            auxiliary[s] = [len(chunk), sha256(chunk).hexdigest()]
            if s.startswith("_varset_"):
                audit["system"] = system_script(chunk)
            elif s == "_varname":
                audit["registerNames"] = register_names(chunk)
            elif s in declarations:
                records = decode(chunk)
                if any(op != declarations[s] for op, _, _ in records.values()):
                    raise ValueError(f"Unexpected declaration in {s}")
                audit["declarations"][s] = [hex(declarations[s]), len(records)]
            continue
        records = decode(chunk)
        boundaries[s] = set(records)
        for pc, (op, raw, _) in records.items():
            loc = f"{s}+{pc}"
            lengths[hex(op)][len(raw)] += 1
            operands[hex(op)].update(raw)
            if b"$\0d\0" in raw:
                delimiters[hex(op)] += 1
            if op == MENU:
                menus[loc] = [*unpack_from("<3H", raw, 8), unpack_from("<H", raw, len(raw)-4)[0]]
            elif op == 0x10B:
                audit["stringReferences"] += string_references(model["game"], s, raw, keys)
            elif op in (EXIT, 0x318):
                (exits if op == EXIT else starts)[loc] = unpack_from("<H", raw, 6)[0]
            if (s, pc) not in retained and op not in SKIP:
                if op not in (1, SET, ADD, SUB):
                    raise ValueError(f"Unexpected omission at {loc}")
                reg = unpack_from("<H", raw, 4 if op == 1 else 6)[0]
                filtered[hex(op), reg] += 1
    for s, pc, op, arg, _ in rows:
        if op in (CALL, TRANSFER):
            scene, offset = arg if op == CALL else (arg, 0)
            if offset not in boundaries.get(scene, ()):
                raise ValueError(f"Invalid inter-scene destination at {s}+{pc}")
    shapes = {op: dict(count=sizes.total(), distinctSizes=len(sizes), minSize=min(sizes),
                       maxSize=max(sizes), sha256=operands[op].hexdigest())
              for op, sizes in lengths.items()}
    audit.update(auxiliary=auxiliary, operands=shapes, sceneOrder=list(boundaries),
                 exitOperands=exits, opcode318=starts, menuFields=menus, delimiterRecords=delimiters,
                 filteredWrites=[[op, reg, n] for (op, reg), n in sorted(filtered.items())],
                 unwrittenGuards=unwritten_guards(rows), zeroAssignments=zero_assignments(rows))
    verify_audit(model, audit)
    return audit


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pak", type=Path)
    args = parser.parse_args()
    print(json.dumps(audit_archive(args.pak.read_bytes()), sort_keys=True, separators=(",", ":")))
