"""Compile a pinned Steam archive into dialogue-free control flow."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
from struct import unpack_from

from steam_records import DIGEST, JUMPS, MENU, SET, TEST, choices, decode, scenes
from pak_search import AIR, ADD, CALL, COPY, EXIT, SKIP, SUB, air_flag_check, read, search

BUILDS = {"Kanon": (2850310, 25386434, DIGEST), "AIR": (2983250, 25389580, AIR)}


def compile_model(data):
    game, code, skipped = read(data)
    counts = Counter()
    entries, markers, anchors = {}, [], {}
    for scene, chunk in scenes(data):
        records = decode(chunk)
        entries[scene] = [len(records), sha256(chunk).hexdigest()]
        for pc, (op, raw, after) in records.items():
            counts[hex(op)] += 1
            if op == MENU:
                anchors[f"{scene}+{pc}"] = {
                    lang: [sha256(label.encode()).hexdigest() for label in labels]
                    for lang, labels in choices(raw).items()}
            elif op == 0x17A:
                markers.append([scene, pc, unpack_from("<H", raw, 6)[0]])
    app, build, digest = BUILDS[game]
    model = dict(game=game, app=app, build=build, sha256=digest, compiler=1,
                 entries=entries, opcodes=counts, markers=markers, anchors=anchors,
                 assumed_inert=skipped, with_carry=search(game, code),
                 program=[[s, i, *code[s, i]] for s, i in sorted(code)])
    if game == "AIR":
        model["exclusion"] = air_flag_check(data, 61)
    dispatches(model)
    return model


def dispatches(model):
    """Account for every selection-register read, even in excluded code."""
    game = model["game"]
    reg = {"Kanon": 6004, "AIR": 6001}[game]
    rows = model["program"]
    reads, checked, targets = set(), set(), []
    result, regions = {}, {}
    for i, (s, pc, op, arg, _) in enumerate(rows):
        if op == TEST:
            targets.append((s, pc, s, arg[-1]))
            if arg[0] == reg:
                reads.add((s, pc))
        elif op in JUMPS:
            targets.append((s, pc, s, arg))
        elif op == CALL:
            targets.append((s, pc, *arg))
        elif ((op in (1, SET, ADD, SUB) and arg[0] == reg)
              or (op == COPY and reg in arg)):
            raise ValueError(f"Unexpected selection operand at {s}+{pc}")
        elif op == MENU:
            loc = f"{s}+{pc}"
            if arg[0] != reg or arg[1] < 2:
                raise ValueError(f"Wrong selection register at {loc}")
            if game == "AIR" and loc == "seen230+145892":
                if arg[1] != 3 or any(len(set(labels)) != 1 for labels in model["anchors"][loc].values()):
                    raise ValueError("Unexpected labels at undispatched menu")
                result[loc] = []
                continue
            jumps = result[loc] = []
            for j in range(arg[1]):
                k = i + 1 + j * 2
                if k + 1 >= len(rows):
                    raise ValueError(f"Short dispatch at {loc}")
                scene, test, opcode, cond, after = rows[k]
                dest_scene, jump, goto, dest, next_pc = rows[k + 1]
                if (scene != s or dest_scene != s or opcode != TEST or goto not in JUMPS
                        or list(cond) != [reg, "==", j, next_pc] or jump != after):
                    raise ValueError(f"Invalid dispatch at {loc} option {j}")
                jumps.append(dest)
                checked.add((s, test))
            regions.setdefault(s, []).append((pc, next_pc))
    if reads != checked:
        raise ValueError("Unaccounted selection dispatch")
    for s, pc, scene, dest in targets:
        for lo, hi in regions.get(scene, []):
            # Only the checked false arm may continue inside the dispatch.
            if lo < dest < hi and not (s == scene and lo < pc < hi and (s, pc) in checked):
                raise ValueError(f"External jump into selection dispatch at {scene}+{dest}")
    return result


def filtered_counts(model):
    """Only writes to unread registers can be absent after inert opcodes are removed."""
    raw = Counter(model["opcodes"])
    if model["assumed_inert"] != {op: n for op, n in raw.items() if int(op, 16) in SKIP}:
        raise ValueError("Wrong inert opcode inventory")
    if sum(raw.values()) != sum(entry[0] for entry in model["entries"].values()):
        raise ValueError("Wrong archive record total")
    raw.subtract(model["assumed_inert"])
    raw.subtract(hex(row[2]) for row in model["program"])
    if any(n < 0 or (n and int(op, 16) not in (1, SET, ADD, SUB)) for op, n in raw.items()):
        raise ValueError("Unexpected opcode loss")
    return +raw


def verify(model):
    """Recompute symbolic closure from the public instruction stream alone."""
    game = model["game"]
    if (model["app"], model["build"], model["sha256"]) != BUILDS[game]:
        raise ValueError("Incorrect build")
    code = {(s, i): (op, arg, after) for s, i, op, arg, after in model["program"]}
    if len(code) != len(model["program"]):
        raise ValueError("Duplicate instruction")
    filtered_counts(model)
    dispatches(model)
    markers = model["markers"]
    if (sorted(m for _, _, m in markers) != list(range(1, model["opcodes"]["0x17a"] + 1))
            or any((s, i + 14) not in code or code[s, i + 14][0] != EXIT for s, i, _ in markers)):
        raise ValueError("Invalid ending marker")
    closure = search(game, code)
    if closure != model["with_carry"]:
        raise ValueError("Symbolic closure mismatch")
    if game == "AIR":
        evidence = model["exclusion"]
        if (evidence["flag"] != 61 or evidence["values_at_guards"].get("seen233+21712") != [1]
                or evidence["missing_menus"] != ["seen233+31358"]
                or evidence["missing_menus"] != closure["missing_menus"]):
            raise ValueError("AIR exclusion evidence mismatch")
    menus = {f"{s}+{i}": arg[1] for (s, i), (op, arg, _) in code.items() if op == MENU}
    if menus.keys() != model["anchors"].keys():
        raise ValueError("Menu inventory mismatch")
    for loc, count in menus.items():
        if {k: len(v) for k, v in model["anchors"][loc].items()} != dict.fromkeys(("ja", "en", "zh"), count):
            raise ValueError(f"Option count mismatch at {loc}")
    return (sum(model["opcodes"].values()), len(menus), sum(menus.values()),
            sum(op == EXIT for op, _, _ in code.values()), closure["menus"], closure["options"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pak", type=Path)
    args = parser.parse_args()
    print(json.dumps(compile_model(args.pak.read_bytes()), sort_keys=True, separators=(",", ":")))
