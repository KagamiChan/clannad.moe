"""Extract functional Steam menu anchors from the pinned private archive."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
from struct import unpack_from

from steam_records import JUMPS, MENU, SET, TEST, choices, decode, scenes, target
from pak_search import CALL, EXIT, RETURN, TRANSFER, search
from steam_model import BUILDS

MESSAGE = 0x324


def reachable_prompts(game, program, candidates):
    """Intersect local predecessors with complete histories, including restarts."""
    code = {(s, pc): (op, arg, after) for s, pc, op, arg, after in program}
    # The script uses 16-bit register numbers. A scratch register outside
    # that space records which otherwise inert message was last encountered.
    scratch = 1 << 16
    probes = {}
    for (scene, pc), offsets in candidates.items():
        menu = code.pop((scene, pc))
        if menu[0] != MENU or pc + len(offsets) + 2 >= menu[2]:
            raise ValueError(f"Cannot instrument menu at {scene}+{pc}")
        for i, offset in enumerate(sorted(offsets)):
            code[scene, offset] = SET, (scratch, offset + 1), offset + 1
            # Both guard arms rejoin immediately inside the original menu
            # record, so every original jump still visits the first probe.
            here = pc + i
            code[scene, here] = TEST, (scratch, "==", offset + 1, here + 1), here + 1
            probes[scene, pc, offset] = f"{scene}+{here}:True"
        end = pc + len(offsets)
        code[scene, end] = TEST, (scratch, "==", 0, end + 1), end + 1
        code[scene, end + 1] = SET, (scratch, 0), end + 2
        code[scene, end + 2] = menu
    missing = set(search(game, code)["missing_guard_arms"])
    for (scene, pc), offsets in candidates.items():
        if f"{scene}+{pc + len(offsets)}:True" not in missing:
            raise ValueError(f"Menu reached without a prompt at {scene}+{pc}")
    return {(s, pc): {o for o in offsets if probes[s, pc, o] not in missing}
            for (s, pc), offsets in candidates.items()}


def prompt_by_pick(game, program, key, offsets):
    """Publish a prior-choice binding only when every pick uniquely selects a source."""
    scene, pc = key
    prior, (register, count), after = max(
        (i, arg, end) for s, i, op, arg, end in program if s == scene and i < pc and op == MENU)
    selected = []
    for pick in range(count):
        fixed = [[scene, prior, SET, (register, pick), after] if (row[0], row[1]) == (scene, prior)
                 else row for row in program]
        sources = reachable_prompts(game, fixed, {key: offsets})[key]
        if len(sources) != 1:
            raise ValueError(f"Ambiguous prompt for {scene}+{prior} option {pick}")
        selected.extend(sources)
    if set(selected) != set(offsets):
        raise ValueError(f"Incomplete prompt binding at {scene}+{pc}")
    return dict(menu=f"{scene}+{prior}", offsets=selected)


def menu_contexts(records, day_register, initial_day, missing=()):
    """Track the day and last message on every local path. Calls break local context."""
    contexts = {}
    pending = [(0, None, initial_day)]
    visited = set()
    while pending:
        pc, previous, day = pending.pop()
        if (pc, previous, day) in visited:
            continue
        visited.add((pc, previous, day))
        op, raw, after = records[pc]
        if op in (RETURN, 0x119, TRANSFER, EXIT, 0x19):
            continue
        if op == MESSAGE:
            previous = pc
        if op == SET:
            reg, value = unpack_from("<Hh", raw, 6)
            if reg == day_register:
                day = value
        if op == MENU:
            existing, sources = contexts.setdefault(pc, (day, set()))
            if day is None or day != existing:
                raise ValueError(f"Unresolved menu date at {pc}")
            sources.add(previous)
        if op in (MENU, CALL):
            previous = None
        if op in JUMPS or (op == TEST and (pc, False) not in missing):
            pending.append((target(raw), previous, day))
        if op not in JUMPS and after in records and (pc, True) not in missing:
            pending.append((after, previous, day))
    return contexts


# For these pinned builds the preceding line directly identifies the decision.
# New sites keep evidence only until their three localized lines are reviewed.
REVIEWED = {
    "AIR": {
        "seen170+136824",  # Test the telephone
        "seen170+206732",  # Agree to repair the shed door
        "seen170+256524",  # Accept or decline the drink
        "seen190+152814",  # Rate the animal's cuteness
        "seen200+136832",  # Choose between the store and the bridge
        "seen203+75234",   # Fight or escape
        "seen230+196096",  # Write the doll's description
        "seen240+47128",   # Accept the noodle invitation
        "seen285+273502",  # Preference for older women
        "seen501+256488",  # Board the bus
        "seen501+280262",  # Remain with Kano or break contact
    },
    "Kanon": {
        "seen080+84664",   # Accept the escort to the school entrance
        "seen090+238408",  # Evaluate the help received
        "seen140+139206",  # Allow a second helping
        "seen140+277410",  # Leave the beef bowl behind
        "seen288+14626",   # Recall Sayuri's surname
        "seen401+39282",   # Report exam preparation
        "seen401+120402",  # Ask about Nayuki's birthday
        "seen411+39560",   # Whether the guest is a nuisance
        "seen420+285014",  # Promise to treat Shiori as an ordinary girl
        "seen422+236812",  # Admit or deny the suspicion
    },
}


def localized_prompt(site, raw):
    pos = 10
    lines = []
    for codec, width in (("utf-16le", 2), ("utf-8", 1), ("utf-16le", 2)):
        size = unpack_from("<h", raw, pos)[0]
        pos += 2
        end = pos + (size * 2 if width == 2 else -size)
        if end <= pos or raw[end:end + width] != bytes(width):
            raise ValueError(f"Invalid prompt length at {site}")
        line = raw[pos:end].decode(codec)
        if line.splitlines() != [line]:
            raise ValueError(f"Expected one prompt line at {site}")
        lines.append(re.sub(r"^@[^@]+@", "", line))
        pos = end + width
    if len(raw) != pos + 5 or raw[pos] != 11:
        raise ValueError(f"Invalid prompt trailer at {site}")
    return lines[::-1]


def prompt_fields(site, records, sources, *, reviewed=False):
    if not sources or None in sources:
        raise ValueError(f"No local prompt at {site}")
    offsets = sorted(sources)
    prompts = [localized_prompt(site, records[o][1]) for o in offsets]
    lines = prompts[0]
    if any(p != lines for p in prompts):
        reason = "conditional"
    elif not reviewed or any(not any(c.isalnum() for c in line) for line in lines):
        reason = "omitted"
    else:
        return dict(promptOffsets=offsets, prompt=lines)
    return dict(promptOffsets=offsets, prompt=[None] * 3, promptGap=reason,
                promptDigests=[sha256(records[o][1]).hexdigest() for o in offsets])


def extract(data):
    digest = sha256(data).hexdigest()
    game = next((name for name, build in BUILDS.items() if build[2] == digest), None)
    if not game:
        raise ValueError("Unknown SCRIPT.PAK digest")
    root = Path(__file__).resolve().parents[1]
    model = json.loads((root / "formal" / "Steam" / f"{game}.json").read_bytes())
    if model["sha256"] != digest:
        raise ValueError("Model archive mismatch")
    missing = {}
    for key in model["with_carry"]["missing_guard_arms"]:
        scene, guard = key.split("+")
        pc, arm = guard.split(":")
        missing.setdefault(scene, set()).add((int(pc), arm == "True"))
    anchors, candidates, messages = {}, {}, {}
    for scene, chunk in scenes(data):
        records = decode(chunk)
        if not any(op == MENU for op, _, _ in records.values()):
            continue
        # Kanon seen180+185666 transfers to seen410 before the day changes.
        initial_day = 19 if game == "Kanon" and scene == "seen410" else None
        contexts = menu_contexts(records, 6001 if game == "Kanon" else 6003, initial_day, missing.get(scene, ()))
        month = 1 if game == "Kanon" else (8 if scene in ("seen501", "seen607") else 7)
        for pc, (op, raw, _) in records.items():
            if op != MENU:
                continue
            site = f"{scene}+{pc}"
            if site in model["with_carry"]["missing_menus"]:
                continue
            day, sources = contexts[pc]
            labels = choices(raw)
            anchors[site] = dict(build=model["build"], date=f"{month:02}-{day:02}",
                                 options=list(zip(labels["zh"], labels["en"], labels["ja"], strict=True)))
            if None in sources:
                raise ValueError(f"No local prompt at {site}")
            candidates[scene, pc] = sources
            messages[scene, pc] = {o: records[o] for o in sources}
    for key, sources in reachable_prompts(game, model["program"], candidates).items():
        site = f"{key[0]}+{key[1]}"
        fields = prompt_fields(site, messages[key], sources, reviewed=site in REVIEWED[game])
        if excluded := candidates[key] - sources:
            fields["excludedPromptOffsets"] = sorted(excluded)
        if fields.get("promptGap") == "conditional":
            fields["promptByPick"] = prompt_by_pick(game, model["program"], key, sources)
        anchors[site].update(fields)
    return anchors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pak", type=Path)
    print(json.dumps(extract(parser.parse_args().pak.read_bytes()), ensure_ascii=False, indent=2))
