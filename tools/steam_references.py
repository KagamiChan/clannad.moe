"""Check independent walkthrough mappings against the pinned Steam coordinates."""
from hashlib import sha256
import json
from pathlib import Path

from steam_records import MENU

ROOT = Path(__file__).resolve().parents[1]


# Independent one-based Steam menu and option mappings, after expanding saves
# and applying the edition and history rules recorded in references.json.
# Hash the compact JSON of sorted [marker, history, [[menu, option], ...]] rows.
MAPPED_SHA256 = {
    "AIR": "54fec05de222053786640edd96dcf8d29773bf4b4e7b7d1a0e745232d7cf8a4e",
    "Kanon": "17cd4173ad2218f78dcb9d1172696af89071f1aa3c7938d44bfffecb59d71447",
}


# Dates are the articles' own update dates. Hashes cover the HTTP response
# body bytes, before text decoding. No source HTML is needed by the checker.
SOURCES = {
    "AIR": ("2023-06-15", "62f1369141bbfa2c54a57b748fdd3370c75e289528a035a3cdda440275fd070d"),
    "Kanon": ("2023-04-20", "59e7459f058323e14990d25e08931f19990317973e910700687367dbf07bd1af"),
}


def read_references(game):
    return json.loads((ROOT / "data" / "steam" / game / "references.json").read_bytes())


def verify_references(game, doc):
    model = json.loads((ROOT / "formal" / "Steam" / f"{game}.json").read_bytes())
    if (doc["build"] != model["build"] or doc["url"] != f"https://seiya-saiga.com/game/key/{game.lower()}.html"
            or (doc["sourceUpdated"], doc["sourceSha256"]) != SOURCES[game]):
        raise ValueError(f"Incorrect {game} reference provenance")
    markers = {(s, pc + 14): m for s, pc, m in model["markers"]}
    if game == "Kanon":
        entry = "seen050"
        # The Sayuri ending (11) requires the Mai clear bit.
        expected = {(m, h) for m in range(1, 12) for h in range(4) if m != 11 or h & 2}
    else:
        entry = "seen170"
        # Only choice-bearing chapters are covered by the source.
        expected = {(m, 0) for m in [*range(1, 10), 11]}

    # Count static menus, including the excluded AIR menu, in pinned archive order.
    menus = {}
    for scene, pc, op, arg, _ in model["program"]:
        if op == MENU:
            menus[scene, pc] = len(menus) + 1, arg[1]
    mapped = []
    seen = set()
    for example in doc["examples"]:
        key = markers.get(tuple(example["exit"])), example["history"]
        if example["entry"] != entry or key not in expected:
            raise ValueError(f"Unknown {game} reference entry or target {key}")
        if key in seen:
            raise ValueError(f"Duplicate {game} reference target {key}")
        seen.add(key)
        choices = []
        for scene, pc, pick in example["answers"]:
            ordinal, count = menus.get((scene, pc), (None, 0))
            if type(pick) is not int or not 0 <= pick < count:
                raise ValueError(f"Invalid {game} reference menu {scene}+{pc} pick {pick}")
            choices.append((ordinal, pick + 1))
        mapped.append((*key, choices))
    if seen != expected:
        raise ValueError(f"Missing {game} references {sorted(expected - seen)}")
    encoded = json.dumps(sorted(mapped), separators=(",", ":")).encode()
    if sha256(encoded).hexdigest() != MAPPED_SHA256[game]:
        raise ValueError(f"{game} walkthrough mapping differs from the independent reference")
    return doc["examples"]


def references(game):
    return verify_references(game, read_references(game))
