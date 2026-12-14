"""Plan visits to indexed events, including prior decisions across chapters."""
from collections import deque
import json
from pathlib import Path

from pak_search import EXIT, MENU, search, update
from steam_catalog import location
from steam_paths import contexts

ROOT = Path(__file__).resolve().parents[1] / "data" / "steam"


def steps_for(event):
    # Track the ordered prerequisites even when several histories reduce to
    # the same future choices. A chapter boundary consumes no menu answer.
    steps = [*event.get("prior", []), (event["menu"], event["pick"])]
    if "visit" in event:
        steps.append((event["visit"], None))
    return steps


class EventObserver:
    """Product automaton tracking one event independently of VM state merging."""

    def __init__(self, name, event, dead):
        self.dead = dead
        self.name = name
        self.steps = steps_for(event)
        self.excluded = tuple(event.get("exclude", []))
        self.guard = event["guard"]
        self.reached = False

    def project(self, scene, pc, root):
        for k in self.dead.get((scene, pc), ()):
            root = update(root, k, "set", 0)
        return root

    def branch(self, status, site, passed):
        progress, hit = status
        return progress, hit or self.guard == f"{site}:{passed}"

    def pick(self, status, site, index):
        progress, hit = status
        if (site, index) == self.excluded:
            progress = -1
        elif 0 <= progress < len(self.steps):
            menu, answer = self.steps[progress]
            if menu == site and answer in (None, index):
                progress += 1
        return progress, hit

    def finish(self, status, site):
        progress, hit = status
        if hit != (progress == len(self.steps)):
            raise ValueError(f"{self.name}: guard {self.guard} and choices disagree at {site}: {status}")
        self.reached |= hit


def verify_bindings(game, code, events):
    dead = {}
    if game == "Kanon":
        from kanon_graph import compile_graph
        program, _, shifts = compile_graph(code)
        for (scene, pc, stack), (op, _, _, _, live) in program.items():
            if op == MENU:
                dead.setdefault((scene, pc), set(shifts)).difference_update(
                    k for k, bit in shifts.items() if live & (255 << bit))
    for name, event in events.items():
        if not event.get("guard"):
            raise ValueError(f"Missing guard for {name}")
        observer = EventObserver(name, event, dead)
        search(game, code, observer=observer)
        if not observer.reached:
            raise ValueError(f"{name}: no guard witness")


def plan(code, rows, root, event, bird=None):
    steps = steps_for(event)
    excluded = tuple(event.get("exclude", []))
    queue = deque([(root, 0, ())])
    seen = set()
    while queue:
        n, matched, path = queue.popleft()
        if (n, matched) in seen:
            continue
        seen.add((n, matched))
        key, children = rows[n]
        site = location(key)
        if code[key][0] == EXIT:
            if bird is not None and children and bird not in children:
                continue
            if matched == len(steps) and (bird is None or any(
                    site == location(rows[bird][0]) for site, _ in path)):
                return dict(witness=list(path), exit=site)
            for child in children:
                queue.appendleft((child, matched, path))
            continue
        for i, child in enumerate(children):
            if (site, i) == excluded:
                continue
            progress = matched
            if matched < len(steps):
                menu, pick = steps[matched]
                if menu == site and (pick is None or pick == i):
                    progress += 1
            queue.append((child, progress, path + ([site, i],)))


def event_plans(game):
    _, code, starts, rows, _ = contexts(game)
    events = json.loads((ROOT / game / "events.json").read_bytes())["events"]
    result = {f"{name}/{h}": {
        key: path for key, event in events.items()
        if (path := plan(code, rows, root, event)) is not None
    } for (name, h), root in starts}
    if game == "AIR":
        from air_graph import BIRD, DREAM
        from steam_goals import chapters
        roots, _ = chapters(game)
        # Identify chapter-local choices by reachability, independently of guide sections.
        pending = [roots[f"{BIRD}/{h}"] for h in range(2)]
        seen = set()
        while pending:
            n = pending.pop()
            if n not in seen:
                seen.add(n)
                pending.extend(rows[n][1])
        local = {location(rows[n][0]) for n in seen}
        for h in range(2):
            chapter = f"{BIRD}/{h}"
            bird = roots[chapter]
            result[chapter] = {}
            for key, event in events.items():
                if steps_for(event)[-1][0] not in local:
                    continue
                path = plan(code, rows, roots[f"{DREAM}/0"], event, bird)
                if path is None:
                    continue
                steps = path["witness"]
                start = next(i for i, (site, _) in enumerate(steps) if site == location(rows[bird][0]))
                before = steps[:start]
                after = steps[start:]
                required = [[site, pick] for site, pick in steps_for(event) if site in dict(before)]
                plan_data = dict(path, witness=after, dreamWitness=before, requires=required)
                if "exclude" in event and event["exclude"][0] not in local:
                    plan_data["exclude"] = event["exclude"]
                result[chapter][key] = plan_data
    return result


if __name__ == "__main__":
    for game in ("Kanon", "AIR"):
        data = json.dumps(event_plans(game), sort_keys=True, indent=2)
        (ROOT / game / "event-goals.json").write_text(data + "\n")
