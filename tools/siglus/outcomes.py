"""Check guide expectations against paired original execution evidence."""

import argparse
from collections import Counter, defaultdict
from contextlib import closing
import json
from pathlib import Path
import re
import sys

from cases import catalog, decode_cases, resolve
from explore import log
from journal import Journal
from probe import HERE, SessionError, finish, label_matches
from walk import variables

DATA = HERE.parents[1]/"data"
ENDING = {"true", "good", "bad", "ending"}
EVENTS = {"Master": ("ach_fuko_master", (22, 117)),
          "64HIT": ("ach_tomoyo_final_weapon", (118,))}


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def location(point):
    return point["scene"].removesuffix(".ss"), point["line"]


def menu_sites(menu):
    """Map the main prompt and each documented lineup to their script lines."""
    scene = menu["scene"].removesuffix(".ss")
    base = scene, menu["menuLine"]
    sites = [base]
    variants = menu.get("variants")
    if variants:
        # The binding lists the active prompt once. Each variant includes
        # source lines for the consecutive choices following its own prompt.
        for variant in variants:
            choices = variant["choices"]
            if not choices:
                raise SessionError(f"Empty variant at {base}")
            prompt = choices[0]["line"]-1
            if (prompt < 1 or any(c["index"]!=i or c["line"]!=prompt+1+i for i,c in enumerate(choices))):
                raise SessionError(f"Nonconsecutive variant at {base}")
            sites.append((scene, prompt))
        active = [sites[i] for i,v in enumerate(variants,1) if v["active"]]
        if active!=[base]:
            raise SessionError(f"Variant prompt does not match active menu at {base}")
    return sites


def located_lineups(menu, variants):
    """Keep a localized lineup at its own physical prompt, never at a sibling."""
    sites = menu_sites(menu)
    if len(sites)==1:
        return {sites[0]: dict(enumerate(variants))}
    if len(sites)!=len(variants):
        raise SessionError(f"Missing localized menu variant at {sites[0]}")
    groups = defaultdict(dict)
    for i, (coord, items) in enumerate(zip(sites,variants,strict=True)):
        if i and menu["variants"][i-1]["active"] and items!=variants[0]:
            raise SessionError(f"Active lineup differs at {coord}")
        groups[coord][i] = items
    return groups


def matches_lineup(stop, labels):
    return len(labels)==len(stop["options"]) and all(
        label_matches(stop, opt["text"], (label,)) for opt, label in zip(stop["options"],labels))


def requirements(guide):
    """Only expectations come from the walkthrough. No execution input."""
    sections = [read(file) for file in (DATA/"sections").rglob("*.json")]
    nodes = {node["id"]: node for s in sections for node in s["nodes"]}
    awards = {a["cardId"]: a for s in sections for a in s.get("clearAwards", [])}
    witnesses = defaultdict(list)
    for section in sections:
        for edge in section["edges"]:
            if "endingWitness" in edge and edge["endingWitness"] not in witnesses[edge["to"]]:
                witnesses[edge["to"]].append(edge["endingWitness"])
    menus = read(DATA/"menus.json")
    result = {}
    for target in [*guide["targets"], *guide["scenes"]]:
        key = target["id"]
        node = nodes[key]
        points = node.get("scriptPoints", [])
        expected = dict(target, points=points, persistent=node.get("persistentPoints", []))
        if not points and witnesses[key]:
            expected["alternatives"] = witnesses[key]
        elif not points:
            expected["menus"] = [
                dict(scene=scene, menuLine=line, labels=[item["text"] for item in items])
                for row in guide["menus"] if row["parent"]==key
                for (scene,line), choices in located_lineups(menus["menus"][row["id"]], row["variants"]).items()
                for items in choices.values()
            ]
            if not expected["menus"]:
                raise SessionError(f"Missing independent outcome criterion for {key}")
        if key in awards:
            if target["award"]["flag"] != awards[key]["flag"]:
                raise SessionError(f"Conflicting award flag for {key}")
            expected["awardPoint"] = awards[key]
        result[key] = expected
    return result


def guards(point):
    if "scope" in point:
        yield point["scope"]
    yield from point.get("additionalScope", [])


def watched(expectations):
    for goal in expectations.values():
        for point in [*goal["points"], *goal["persistent"], *goal.get("alternatives", []), *goal.get("menus", [])]:
            if "menuLine" not in point:
                yield location(point)
            for condition in guards(point):
                yield location(condition)
        if "awardPoint" in goal:
            yield location(goal["awardPoint"])


def direction(site):
    _, _, pc, op, target, successor, *_ = site
    if op not in (17, 18) or target == pc+5:
        return None
    if successor not in (target, pc+5):
        raise SessionError("Unrecognized successor")
    return (successor == target) == (op == 17)


def arm_entries(sites):
    """Identify direct true-arm entries using consecutive original fetches.

    A subsequent else-if may retain the previous source line. Require a
    separate witness that the first false-jump's fallthrough immediately
    starts a different source line. Ignore aggregated, repeated visits.
    """
    lines = {(s[0], s[2], s[7]):s[1] for s in sites if s[3]==1 and s[6]==1}
    for s in sites:
        scene, line, pc, op, target, successor, count, first, _ = s
        following = lines.get((scene, successor, first+1))
        if (op==18 and count==1 and target>successor and successor==pc+5 and
                following is not None and following!=line):
            yield tuple(s[:5])


def source_markers(directory, relevant):
    """Index only the first statement after an unlabelled ELSEIF.

    The compiler can reuse the opening IF's runtime line for an entire
    chain. No expression, variable or expected outcome is read here.
    """
    result = {}
    if not directory:
        return result
    lines = defaultdict(set)
    for scene, line in relevant:
        lines[scene].add(line)
    for scene, wanted in lines.items():
        path = directory / (scene + ".ss")
        if not path.is_file():
            continue
        source = path.read_text(encoding="utf-8-sig").splitlines()
        for line in wanted:
            if not 1 <= line <= len(source):
                continue
            if not re.match(r"^\s*ELSEIF\s*\(.*\)\s*\{\s*$", source[line-1], re.I):
                continue
            body = next((i for i in range(line, len(source))
                         if source[i].strip() and not source[i].lstrip().startswith(";")), None)
            if body is not None and not source[body].lstrip().startswith("}"):
                result[scene, body+1] = line
    return result


def chained_entries(sites, names, markers, *, anchors=None, skipped=None):
    """Bind a true arm to the original jump and retain exact false visits."""
    rows = defaultdict(list)
    lines = {}
    for s in sites:
        rows[s[0], s[1]].append(s)
        if s[3] == 1 and s[6] == 1:
            lines[s[0], s[2], s[7]] = s[1]
    for key, chain in rows.items():
        if len(chain)<3 or chain[0][3]!=1 or any(s[6]!=1 for s in chain):
            continue
        if (chain[0][2]>=chain[1][2] or chain[0][7]>=chain[1][7] or
                any(s[3]!=18 or s[4]<=s[2]+5 for s in chain[1:])):
            continue
        if any(s[4]!=s[5] or s[4]>n[2] or s[7]>=n[7] for s,n in zip(chain[1:],chain[2:])):
            continue
        # A false ELSEIF has no body marker on this visit. Record the
        # entire executed prefix, including positions relative to the IF.
        # Only a separate true visit can supply its source identity.
        if skipped is not None:
            for i in range(2, len(chain)):
                if chain[i][4]==chain[i][5]:
                    skipped.append((chain_key(chain[:i+1]), chain[i]))
        last = chain[-1]
        if last[5]!=last[2]+5:
            continue
        scene = names[key[0]]
        body = lines.get((key[0], last[5], last[7]+1))
        header = markers.get((scene, body))
        if header and key[1] < header < body:
            if anchors is not None:
                anchors[chain_key(chain)].add((scene, header))
            yield (scene, header), last


def chain_key(chain):
    return tuple((*site[:5], site[7]-chain[0][7]) for site in chain)


def skipped_entries(skipped, anchors):
    """A false arm needs its own jump and an unambiguous live true witness."""
    for key, site in skipped:
        headers = anchors.get(key, ())
        if len(headers)==1:
            header, = headers
            yield header, site


def script_scopes():
    return {node["id"]: node["scriptScopes"] for file in (DATA/"sections").rglob("*.json")
            for node in read(file)["nodes"] if node.get("scriptScopes")}


class Bindings:
    """Check what the planner clicked only after the engine has run."""

    def __init__(self, guide, raw, scopes=None):
        self.scopes = scopes or {}
        self.observed = set()
        self.at = defaultdict(list)
        self.dates = defaultdict(set)
        self.locations = set()
        variants = {(m["parent"], m["id"]): m["variants"] for m in guide["menus"]}
        for row in raw["bindings"]:
            if row["role"] != "live-choice":
                continue
            primary = row["scriptMenuId"]
            items = variants[row["parentId"], primary]
            groups = self.scopes.get(row["parentId"], ())
            for choice in row.get("choiceNodes", ()):
                if choice in self.scopes and self.scopes[choice]!=groups:
                    raise SessionError(f"Separate choice scope requires a per-button check for {choice}")
            self.locations.update(location(g) for group in groups for g in group)
            for key in [primary, *row.get("alternateScriptMenuIds", ())]:
                menu = raw["menus"][key]
                for coord, lineups in located_lineups(menu, items).items():
                    self.at[coord].append((row, key, lineups))
                    for point in row.get("dateWrites", ()):
                        self.dates[coord].add(location(point))
                        self.locations.add(location(point))
                    if "round" in row:
                        self.locations.add((coord[0], row["round"]["resetLine"]))
            self.locations.update(map(location, guards(row)))

    def context(self, route, coord, row, interval):
        # Some shared prompts precede the route split. Check those
        # outcomes retrospectively only when there is one such split.
        tests = [route.menu_scope(g, interval) for g in guards(row)]
        groups = self.scopes.get(row.get("parentId"))
        if groups:
            tests.append(route.in_scope(groups,(interval+1,0)))
        if row.get("dateWrites"):
            dates = {loc: max(((i, s[8]) for i, s in route.lines[loc] if i <= interval), default=None)
                     for loc in self.dates[coord]}
            expected = [dates[location(p)] for p in row["dateWrites"]]
            latest = max(filter(None, dates.values()), default=None)
            tests.append(all(expected) and expected == sorted(expected) and latest == expected[-1])
        if "round" in row:
            rule = row["round"]
            resets = [i for i, _ in route.lines[coord[0], rule["resetLine"]] if i <= interval]
            tests.append(bool(resets) and sum(max(resets) <= i < interval for i, _ in route.menus[coord])
                         == rule["count"])
        return False if False in tests else None if None in tests else True

    def check(self, route, coord, interval, stop, button, choice):
        matches = []
        for row, _, variants in self.at[coord]:
            if not any(matches_lineup(stop, [item["text"] for item in items]) and items[button-1]["node"] == choice
                       for items in variants.values()):
                continue
            matches.append(self.context(route, coord, row, interval))
        if not matches or all(m is False for m in matches):
            return False
        if None in matches or matches.count(True) != 1:
            return None
        return True


class Evidence:
    """Load only the fields needed for assertions, keyed by complete history."""
    def __init__(self, journal, relevant, source=None):
        first = journal.lookup(b"")
        if first is None:
            raise SessionError("Missing startup evidence")
        self.names = {int(n): name for n, name in first["names"].items()}
        self.stops = {}
        self.intervals = {}
        self.entries = set()
        self.chains = defaultdict(set)
        relevant = set(relevant)
        markers = source_markers(source, relevant)
        marked_scenes = {k for k, name in self.names.items() if any(m[0]==name for m in markers)}
        anchors, skipped = defaultdict(set), {}
        for path, info in journal.observations():
            self.stops[path] = info["stop"]
            sites = [s for s in info["sites"] if (self.names[s[0]], s[1]) in relevant]
            if any(s[3]==18 for s in sites):
                self.entries.update(arm_entries(info["sites"]))
            pending = []
            aliases = list(chained_entries([s for s in info["sites"] if s[0] in marked_scenes],
                                           self.names, markers, anchors=anchors, skipped=pending)) if markers else []
            if pending:
                skipped[path] = pending
            for header, last in aliases:
                # The alias is established by an actual false head and
                # immediately executed body in chained_entries.
                first_jump = next(s for s in info["sites"]
                                  if s[:2]==last[:2] and s[3]==18)
                self.chains[header].add(tuple(first_jump[:5]))
            self.intervals[path] = dict(end=info["end"], digest=info["digest"], sites=sites, variables=info["variables"],
                                        aliases=aliases, requests=info["requests"])
        for path, pending in skipped.items():
            self.intervals[path]["aliases"].extend(skipped_entries(pending, anchors))

    def menu(self, stop):
        return self.names[stop["scene"]], stop["line"]

    def route(self, path, start, values):
        route = Route(values, self.entries, self.chains)
        for i in range(start+1, len(path)+1):
            key = path[:i]
            stop = self.stops[key]
            info = self.intervals[key]
            route.add(i, info, self.names)
            if stop["kind"] == "menu":
                route.menus[self.menu(stop)].append((i, stop))
        return route


class Route:
    def __init__(self, before, entries=(), chains=None):
        self.before = before.copy()
        self.current = before.copy()
        self.lines = defaultdict(list)
        self.conditions = defaultdict(list)
        self.menus = defaultdict(list)
        self.moves = []
        self.requests = []
        self.entries = entries
        self.chains = chains or {}
        self.used_guards = {}

    def add(self, interval, info, names):
        for site in info["sites"]:
            name = (names[site[0]], site[1])
            store = self.lines if site[3] == 1 else self.conditions
            store[name].append((interval, site))
        for key, site in info.get("aliases", ()):
            self.conditions[key].append((interval, site))
        for row in info["variables"]:
            k = f"{row['bank']}:{row['index']}"
            self.moves.append((interval, row["frame"], k, self.current[k], row["value"]))
            self.current[k] = row["value"]
        self.requests.extend(row["key"] for row in info["requests"])

    def menu_scope(self, condition, interval):
        visits = self.conditions[location(condition)]
        if not visits:
            # An ELSEIF arm that never ran cannot own this menu when
            # the sole visit entered the head's true body. Require the
            # measured chain and a witnessed fallthrough at the same PC.
            heads = self.chains.get(location(condition), ())
            if len(heads)==1:
                head, = heads
                coord = location(condition)[0], head[1]
                jumps, marks = self.conditions[coord], self.lines[coord]
                if len(jumps)==len(marks)==1:
                    i, jump = jumps[0]
                    j, marker = marks[0]
                    if (i==j and i<=interval and marker[6]==jump[6]==1 and marker[7]<jump[7] and
                            tuple(jump[:5])==head and head in self.entries and direction(jump) is True):
                        return False
            return None
        if any(i <= interval for i, _ in visits):
            return self.scope(condition, (interval+1, 0))
        if len(visits)!=1 or visits[0][1][6]!=1:
            return None
        return self.scope(condition, (visits[0][0]+1, 0))

    def scope(self, condition, instant):
        # Require the last unambiguous conditional before the hit. Do not
        # count a matching arm from an earlier run, or use a later guard.
        visits = self.conditions[location(condition)]
        prior = [(i, s) for i, s in visits if (i, s[7]) < instant]
        if not prior:
            return False
        if any((i, s[8]) >= instant for i, s in prior):
            return None
        interval, last = max(prior, key=lambda v: (v[0], v[1][8]))
        if len({s[2] for _, s in prior}) > 1:
            # Distinguish the entry guard from tests reached only inside
            # its false arm. Never pick a matching result from a loop.
            rows = sorted(prior, key=lambda r: (r[0], r[1][7]))
            interval, first = rows[0]
            markers = self.lines[location(condition)]
            if (len(markers)!=1 or markers[0][0]!=interval or markers[0][1][6]!=1 or
                markers[0][1][7]>=first[7] or tuple(first[:5]) not in self.entries or
                first[4]!=first[5] or first[6]!=1 or
                any(i!=interval or s[6]!=1 or s[2]<first[4] for i,s in rows[1:])):
                return None
            last = first
        taken = direction(last)
        self.used_guards["%s:%d" % location(condition)] = dict(interval=interval, line=last[1], pc=last[2], op=last[3],
                                                              target=last[4], successor=last[5], value=taken)
        return None if taken is None else taken == condition["taken"]

    def in_scope(self, groups, instant):
        # scriptScopes is a disjunction of conjunctions. Every required
        # guard must have executed in this run before the observed point.
        unresolved = False
        for group in groups:
            facts = [self.scope(g, instant) for g in group]
            if facts and all(f is True for f in facts):
                return True
            unresolved |= None in facts and False not in facts
        return None if unresolved else False

    def hit(self, point):
        uncertain = False
        for i, site in self.lines[location(point)]:
            tests = [self.scope(g, (i, site[7])) for g in guards(point)]
            if all(t is True for t in tests):
                return dict(interval=i, pc=site[2], ordinal=site[7])
            uncertain |= None in tests or site[6]>1
        return None if uncertain else False

    def award(self, expected):
        flag = f"G:{expected['flag']}"
        cost = expected["orbs"]
        if flag not in self.current or "G:0" not in self.current:
            return False
        if cost == 0:
            return self.current[flag] == 1
        if self.before[flag] or self.current[flag] != 1:
            return False
        # Match one actual count change to the flag transition. Other
        # awards in the same route do not cancel or satisfy this check.
        changes = [(i, frame) for i, frame, key, old, new in self.moves
                   if key==flag and old==0 and new==1]
        return len(changes)==1 and any(key=="G:0" and new-old==cost and (i, frame)==changes[0]
                                      for i, frame, key, old, new in self.moves)

    def check(self, expected, stop):
        checks = {}
        if expected["kind"] in ENDING:
            checks["title"] = stop["kind"] == "title"
        points = expected["points"]
        if "awardPoint" in expected:
            points = [expected["awardPoint"], *points]
        for point in points:
            name, line = location(point)
            checks[f"{name}:{line}"] = self.hit(point)
        for point in expected.get("persistent", ()):
            name, line = location(point)
            checks[f"persistent:{name}:{line}"] = self.hit(point)
        if "alternatives" in expected:
            hits = [self.hit(p) for p in expected["alternatives"]]
            checks["endingWitness"] = next((hit for hit in hits if hit), None if None in hits else False)
        if "menus" in expected:
            menus = [end for m in expected["menus"] for _,end in
                     self.menus[(m["scene"].removesuffix(".ss"),m["menuLine"])]
                     if matches_lineup(end, m["labels"])]
            checks["liveMenu"] = stop in menus if expected["kind"]=="scene" else bool(menus)
        if "award" in expected:
            checks["award"] = self.award(expected["award"])
        if "eventKey" in expected:
            # A carried flag alone cannot witness a new occurrence.
            request, flags = EVENTS[expected["eventKey"]]
            checks[request] = request in self.requests
            for n in flags:
                field = f"G:{n}"
                checks[field] = self.current.get(field)==1 and (
                    self.before.get(field)==1 or any(k==field and old==0 and new==1
                                                     for _, _, k, old, new in self.moves))
        if not checks:
            raise SessionError("No outcome checks")
        return checks


def verdict(runs, state):
    """Use the same assertions for the final request and the whole sequence."""
    if state=="pending":
        return "pending"
    if state=="mismatch" or any("error" in r for r in runs):
        return "failed"
    checks = [c for run in runs for facts in run["goals"].values() for c in facts.values()]
    checks.extend(e["valid"] for r in runs for e in r.get("bindingErrors", ()))
    if False in checks:
        return "failed"
    if not checks or None in checks or not runs[-1]["goals"]:
        return "unresolved"
    return "passed"


def issues(result):
    """Emit a reproducer only through the run needed to check each finding."""
    path = bytes.fromhex(result["path"])
    if result["state"]=="mismatch":
        number, step, action, error = result["next"]
        yield path, dict(kind="input", run=number, step=step, expected=action, error=error)
    runs = result["runs"]
    if "partial" in result:
        runs = [*runs, result["partial"]]
    for run in runs:
        # A menu's physical binding can depend on a later split. Preserve
        # all measured context in this playthrough for such an error.
        prefix = path[:run["end"]]
        for failure in run.get("bindingErrors", ()):
            yield prefix, dict(kind="binding", run=run["run"], **failure)
        if "error" in run:
            yield prefix, dict(kind="expectation", run=run["run"], target=run["course"], error=run["error"])
        for target, checks in run["goals"].items():
            for key, value in checks.items():
                if value is False or value is None:
                    yield prefix, dict(kind="criterion", run=run["run"], target=target,
                                       check=key, status="failed" if value is False else "unresolved")


class Findings:
    """Index failed assertions by measured history across multiple batches."""
    def __init__(self):
        self.items = defaultdict(dict)

    def add(self, file, results):
        for name, result in results.items():
            for path, issue in issues(result):
                code = json.dumps(issue, ensure_ascii=False, sort_keys=True)
                row = self.items[path].setdefault(code, dict(**issue, cases=[]))
                row["cases"].append([str(file), name])

    def write(self, output, evidence):
        rows = []
        totals = Counter()
        for path in sorted(self.items, key=lambda p:(len(p), p)):
            stop = evidence.stops[path]
            info = evidence.intervals[path]
            findings = list(self.items[path].values())
            totals.update(row["kind"] for row in findings)
            rows.append(dict(path=path.hex(), frame=info["end"], digest=info["digest"],
                             scene=evidence.names.get(stop.get("scene")), stop=stop, findings=findings))
        summary = dict(histories=len(evidence.stops), affectedPrefixes=len(rows), counts=totals)
        output.write_text(json.dumps(dict(**summary, results=rows), ensure_ascii=False, indent=2), encoding="utf-8")
        log(event="findings", **summary)


def check_case(evidence, expectations, plays, bindings):
    path, state, pending = resolve(evidence.stops.get, plays)
    if path not in evidence.stops:
        path = path[:-1]
    stop = evidence.stops[path]
    result = dict(path=path.hex(), frame=evidence.intervals[path]["end"], stop=stop, state=state, runs=[])
    if pending:
        result["next"] = pending
    values = {}
    variables(values, evidence.intervals[b""])
    offset = 0
    for n, play in enumerate(plays, 1):
        end = offset + 1 + len(play.actions)
        if len(path) <= offset:
            break
        complete = end <= len(path)
        end = min(end, len(path))
        last = evidence.stops[path[:end]]
        route = evidence.route(path[:end], offset, values)
        goals = {k: route.check(expectations[k], last) for k in play.name.split("+")
                 if complete and k in expectations}
        used = end - offset - 1
        run = dict(run=n, course=play.name, actions=used, start=offset, end=end,
                   frame=evidence.intervals[path[:end]]["end"], requests=route.requests,
                   moves=route.moves, goals=goals, guards=route.used_guards, orbs=route.current.get("G:0"))
        for step, action in enumerate(play.actions[:used], 1):
            i = offset + step
            menu = evidence.stops[path[:i]]
            coord = evidence.menu(menu)
            bindings.observed.add((path[:i+1], action["choice"]))
            valid = bindings.check(route, coord, i, menu, path[i], action["choice"])
            if valid is not True:
                run.setdefault("bindingErrors", []).append(dict(step=step, choice=action["choice"],
                    scene=coord[0], line=coord[1], button=path[i], valid=valid))
        if not complete:
            result["partial"] = run
            break
        if n<len(plays) or play.expect:
            if last["kind"] != "title":
                run["error"] = "Guide actions ended before return to title"
            else:
                try:
                    run["outcome"] = finish(play, len(play.actions), route.requests, values, route.current)
                except SessionError as error:
                    run["error"] = str(error)
        result["runs"].append(run)
        offset = end
        values = route.current
    status = verdict(result["runs"], state)
    result["finalRun"] = verdict(result["runs"][-1:], state) if state=="consumed" else state
    asserted = [i for i,p in enumerate(plays, 1) if p.expect]
    if asserted:
        result["assertions"] = dict(required=asserted, verified=[r["run"] for r in result["runs"]
                                                                 if r.get("outcome")=="verified"])
    return dict(result, status=status)


def group_results(results, statuses):
    """Keep input consumption, explicit assertions and strict verdicts separate."""
    by_plan = defaultdict(Counter)
    by_state = Counter()
    mismatches = defaultdict(list)
    asserted = Counter()
    for name, row in results.items():
        plan = statuses.get(name)
        by_plan["+".join(plan) if plan else "unrecorded"][row["status"]] += 1
        by_state[row["state"]] += 1
        if row["state"]=="mismatch":
            mismatches[row["path"]].append(name)
        if "assertions" in row:
            checks = row["assertions"]
            complete = checks["required"]==checks["verified"]
            asserted["verified" if complete else "pending" if row["state"]=="pending" else "incomplete"] += 1
    return dict(byPlan=by_plan, byInput=by_state, explicitAssertions=asserted, mismatches=mismatches)


def timed_control(journal, buttons, result):
    """Keep additional system actions out of all unmodified planner verdicts."""
    from timed import verified_returns
    if not journal.returns or result["state"]!="consumed" or result["path"]!=buttons.hex():
        raise SessionError("Expected the complete matching button sequence for a timed control")
    return dict(controlOnly=True,returns=verified_returns(journal,buttons),comparison=result)


def report(file, output, guide, expected, bindings, evidence, findings=None):
    raw = read(file)
    cases = decode_cases(raw)
    unavailable = raw["unavailable"]
    statuses = raw.get("plannerStatuses", {})
    bindings.observed.clear()
    results = {name: check_case(evidence, expected, plays, bindings) for name, plays in cases.items()}
    if findings is not None:
        findings.add(file, results)
    observed = bindings.observed
    ids = {t["id"] for t in guide["targets"]}
    scene_ids = {t["id"] for t in guide["scenes"]}
    totals = Counter(v["status"] for v in results.values())
    targets = Counter(v["status"] for k, v in results.items() if k in ids)
    scenes = Counter(v["status"] for k, v in results.items() if k in scene_ids)
    runs = [r for case in results.values() for r in case["runs"]]
    runs.extend(case["partial"] for case in results.values() if "partial" in case)
    counts = dict(checked=sum(r["actions"] for r in runs), distinct=len(observed),
                    inputs=len({p for p, _ in observed}), choices=len({k for _, k in observed}),
                    mismatched=sum(e["valid"] is False for r in runs for e in r.get("bindingErrors", [])),
                    unresolved=sum(e["valid"] is None for r in runs for e in r.get("bindingErrors", [])))
    groups = group_results(results, statuses)
    groups["finalRun"] = Counter(row["finalRun"] for row in results.values())
    summary = dict(totals=totals, targets=targets, scenes=scenes, bindings=counts, unavailable=unavailable,
                   plannerStatuses=statuses, results=results, histories=len(evidence.stops), **groups)
    output.write_text(json.dumps(summary, ensure_ascii=False, indent=2), encoding="utf-8")
    log(event="outcomes", file=str(file), histories=len(evidence.stops), cases=totals, targets=targets,
        scenes=scenes, bindings=counts, unavailable=len(unavailable), byInput=groups["byInput"], finalRun=groups["finalRun"],
        explicitAssertions=groups["explicitAssertions"], mismatchPrefixes=len(groups["mismatches"]))
    for key, case in results.items():
        if case["status"] in ("failed", "unresolved"):
            failures = [(run["run"], name, k) for run in case["runs"]
                        for name, facts in run["goals"].items() for k, value in facts.items() if not value]
            log(event=case["status"], case=key, state=case["state"], frame=case["frame"], missing=failures,
                bindings=sum(len(r.get("bindingErrors", [])) for r in [*case["runs"], case.get("partial", {})]))
    return bool(cases) and not unavailable and totals["passed"] == len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("journal", type=Path)
    parser.add_argument("cases", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--also", type=Path, nargs=2, action="append", default=[], metavar=("CASES", "OUTPUT"),
                        help="Check another batch against the same snapshot with a separate verdict")
    parser.add_argument("--source", type=Path, help="Local original .ss directory for missing ELSEIF line markers")
    parser.add_argument("--findings", type=Path, help="Index exact failing histories across all batches")
    parser.add_argument("--timed-control", nargs=2, metavar=("SCHEDULE","CASE"),
                        help="Compare one case with additional return inputs outside planner totals")
    args = parser.parse_args()
    files = [(args.cases, args.output), *args.also]
    destinations = [dest for _, dest in files]
    if args.findings:
        destinations.append(args.findings)
    outputs = {dest.resolve() for dest in destinations}
    inputs = {args.journal.resolve(), *(file.resolve() for file, _ in files)}
    timing = None
    if args.timed_control:
        if args.also or args.findings:
            parser.error("A timed control needs its own report without other cases or planner findings")
        from timed import schedule
        source, name = args.timed_control
        inputs.add(Path(source).resolve())
        buttons,timing = schedule(read(Path(source)))
    if len(outputs)!=len(destinations) or outputs & inputs:
        parser.error("Each report needs a distinct output separate from the journal and case files")
    guide = catalog()
    expected = requirements(guide)
    bindings = Bindings(guide, read(DATA/"menus.json"), script_scopes())
    with closing(Journal(args.journal, readonly=True,returns=timing)) as journal:
        journal.db.execute("BEGIN")
        evidence = Evidence(journal, set(watched(expected)) | bindings.locations, args.source)
        if timing:
            cases = decode_cases(read(args.cases))
            if name not in cases:
                parser.error("Unknown timed control case")
            result = check_case(evidence,expected,cases[name],bindings)
            control = timed_control(journal,buttons,result)
            args.output.write_text(json.dumps(dict(case=name,**control),ensure_ascii=False,indent=2),encoding="utf-8")
            log(event="timed-control",case=name,inputs=len(buttons),returns=len(timing),
                status=result["status"],finalRun=result["finalRun"])
            sys.exit(0 if result["status"]=="passed" else 1)
    passed = True
    findings = Findings() if args.findings else None
    for file, output in files:
        passed &= report(file, output, guide, expected, bindings, evidence, findings)
    if findings is not None:
        findings.write(args.findings, evidence)
    if not passed:
        sys.exit(1)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    main()
