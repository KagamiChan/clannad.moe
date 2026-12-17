"""Regression tests for planned actions, actual forks and outcome checks."""

from collections import defaultdict
from itertools import product
import json
from unittest.mock import patch
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from cases import choice_cases, generate, main, order_cases, orders, play_many, request, requested_choices, resolve
from explore import Frontier, inspection
from outcomes import (Bindings, Findings, Route, arm_entries, chained_entries, direction,
                      group_results, issues, skipped_entries, source_markers, verdict)
from probe import Play, SessionError
from test_explore import Machine, menu, title
from walk import Run, plans, replay_buttons


class Trial(Machine):
    def __init__(self, limit=3):
        super().__init__()
        self.started = self.created = 0
        self.limit = limit
        self.current = dict(stop=title(), end=0)

    def advance(self, action):
        super().advance(action)
        self.current = dict(stop=title() if len(self.path)==self.limit else menu(), end=len(self.path))
        return self.current

    def replay(self, path):
        assert path.startswith(self.path)
        for i in path[len(self.path):]:
            self.advance(i)

    def checkpoint(self, command):
        super().checkpoint(command)
        if command == "restore":
            self.current = dict(stop=menu() if self.path else title(), end=len(self.path))


class Cases(unittest.TestCase):
    def test_case_trace_keeps_the_input_history_and_requires_both_hosts(self):
        args = ["cases", "run", "game", "db", "cases", "--instructions", "17:696-708"]
        with patch("sys.argv", args), patch("cases.execute") as execute:
            main()
            scope = execute.call_args.args[0].instructions
        with patch("explore.log") as emit:
            selected, record = inspection(scope)
            self.assertEqual(selected, scope)
            record(b"\x01\x02", dict(frame=4, scene=17, line=697))
            emit.assert_called_once_with(event="instruction", path="0102", frame=4, scene=17, line=697)
        with patch("sys.argv", args+["--native-only"]), patch("sys.stderr"), self.assertRaises(SystemExit):
            main()

    def test_planner_status_is_metadata_not_an_execution_result(self):
        plan = dict(actions=[[dict(choice="a", labels=["A"])]], statuses=["conditional"])
        with patch("cases.plans", return_value=[plan]):
            first, _, labels = generate([dict(id="x", after=False)], [])
            other, _, requested = request([("x", [Run("x", 1)])])
        self.assertEqual(labels, {"x":["conditional"]})
        self.assertEqual(requested, labels)
        self.assertEqual(first, other)
        self.assertEqual(first["x"], [Play("x", plan["actions"][0])])

    def test_outcome_groups_keep_different_obligations_and_complete_histories(self):
        failure = dict(path="0101", state="mismatch", status="failed")
        results = dict(a=failure, b=failure, c=dict(failure, path="0102"),
                       d=dict(state="consumed", status="failed", assertions=dict(required=[1], verified=[1])),
                       e=dict(state="pending", status="pending", assertions=dict(required=[1,2], verified=[1])),
                       f=dict(state="consumed", status="failed", assertions=dict(required=[1], verified=[])))
        groups = group_results(results, {"a":["reachable"], "b":["conditional"]})
        self.assertEqual(groups["mismatches"], {"0101":["a","b"], "0102":["c"]})
        self.assertEqual(groups["byInput"], dict(mismatch=3, consumed=2, pending=1))
        self.assertEqual(groups["explicitAssertions"], dict(verified=1, pending=1, incomplete=1))
        self.assertEqual(groups["byPlan"]["unrecorded"], dict(failed=3,pending=1))
        self.assertEqual(groups["byPlan"]["reachable"], dict(failed=1))

    def test_final_success_cannot_discharge_an_earlier_failure(self):
        prior = dict(run=1, end=2, goals={"first":{"at": False}})
        final = dict(run=2, end=4, goals={"second":{"at": {"interval":4}}})
        self.assertEqual(verdict([prior,final], "consumed"),"failed")
        self.assertEqual(verdict([final], "consumed"),"passed")
        self.assertEqual(verdict([final], "mismatch"),"failed")
        self.assertEqual(verdict([prior], "pending"),"pending")
        result = dict(path="01020103", state="consumed", runs=[prior, final])
        (key, problem), = list(issues(result))
        self.assertEqual(key,bytes([1,2]))
        self.assertEqual((problem["target"],problem["check"]),("first","at"))
        prior["goals"]["first"]["at"] = None
        self.assertEqual(verdict([prior,final], "consumed"),"unresolved")
        self.assertEqual(next(issues(result))[1]["status"],"unresolved")

    def test_issue_index_preserves_distinct_requests_and_matching_history(self):
        partial = dict(run=2, end=4, goals={}, bindingErrors=[dict(step=1, valid=False)])
        mismatch = dict(path="01020103", state="mismatch", runs=[], partial=partial,
                        next=[2,2,dict(choice="answer"),"not present"])
        other = dict(mismatch, next=[2,2,dict(choice="other"),"not present"])
        more = dict(mismatch, path="01030103")
        findings = Findings()
        findings.add("one",dict(a=mismatch,b=other,c=more))
        findings.add("two",dict(d=mismatch))
        self.assertEqual(len(findings.items),2)
        rows = list(findings.items[bytes.fromhex("01020103")].values())
        self.assertEqual(len(rows),3)
        self.assertEqual(rows[0]["cases"],[["one","a"],["two","d"]])
        self.assertEqual(rows[1]["kind"],"binding")
        self.assertEqual(rows[2]["expected"]["choice"],"other")

    def test_companion_exit_uses_the_live_choice_instead_of_the_menu_heading(self):
        # The planner signals the uncarded exit by returning the menu
        # itself. An input adapter must locate its unique exit option.
        response, = plans([[Run("fuuko_0480+fuuko_1700",1)]])
        choices = response["actions"][0]
        self.assertNotIn("fuuko_0190", [a["choice"] for a in choices])
        leave, = [a for a in choices if a["choice"]=="fuuko_0220"]
        self.assertEqual(leave["labels"], ["算了"])
        stop = dict(menu(),options=[dict(text=t,enabled=True) for t in ("A","B","算了")])
        self.assertEqual(resolve({b"":title(),b"\1":stop,b"\1\3":title()}.get,
                                 [Play("example",[leave])])[1],"consumed")
        stop["options"][2]["enabled"] = False
        self.assertEqual(resolve({b"":title(),b"\1":stop}.get,[Play("example",[leave])])[1],"mismatch")

    def test_explicit_guide_pick_must_appear_in_the_requested_run(self):
        with TemporaryDirectory() as folder:
            audit = Path(folder)/"pick.csv"
            audit.write_text("choice,clicks\nx,0\ny,0\nx,2\ny,0\n",encoding="utf8")
            self.assertEqual(requested_choices(audit), ["y"])
            self.assertEqual(requested_choices(audit, True), ["x","y"])
            with patch("sys.argv", ["cases", "prepare", "unused", "--include-clicked"]), patch("sys.stderr"):
                with self.assertRaises(SystemExit):
                    main()
        request = dict(choice="y", name="y+ending", statuses=["conditional"], after=True,
                       actions=[dict(choice="y", labels=["label"])])
        value = dict(initial=[[dict(choice="y",labels=["y"])]], results=[request])
        with patch("cases.subprocess.check_output", return_value=json.dumps(value).encode()):
            found, errors, status = choice_cases(["y"], [Run("prior",1,"award")], [1])
            self.assertFalse(errors)
            first, second = found["pick/1/y"]
            self.assertEqual((first.title,first.expect,second.title), (1,"award",3))
            self.assertEqual(status["pick/1/y"], ["conditional"])
        request["actions"][0]["choice"] = "other"
        with patch("cases.subprocess.check_output", return_value=json.dumps(value).encode()):
            with self.assertRaisesRegex(SessionError, "Requested choice missing"):
                choice_cases(["y"], [Run("prior",1)], [1])

    def test_route_orders_retain_waypoints_and_never_move_after_into_school(self):
        base = [Run("a+b", 1, "one"), Run("c", 1), Run("d", 1), Run("e", 3), Run("f", 3)]
        planned = dict(orders(base, 2))
        self.assertEqual(len(planned), 6)
        self.assertEqual(planned["order/3-1"], [base[2], Run("a+b", 1, "one")])
        self.assertTrue(all(pair[0]!=pair[1] and all(r.title==1 for r in pair) for pair in planned.values()))
        swapped = dict(orders(base, None))
        self.assertEqual(len(swapped), 4)
        self.assertEqual(swapped["exchange/4-5"], base[:3]+[base[4],base[3]])
        self.assertNotIn("exchange/3-4", swapped)
        with self.assertRaises(SessionError):
            list(orders(base, 4))

    def test_fixed_orders_keep_the_baseline_inputs_when_replanning_refuses(self):
        base = [Run("a", 1, "one"), Run("b", 1, "two"), Run("c", 3, "three")]
        a, b, c = [dict(choice=x, labels=[x]) for x in "abc"]
        with patch("cases.plans",return_value=[dict(actions=[[a],[b],[c]])]) as planner:
            plays, errors, statuses = order_cases(base, 2, (1,2), fixed=True)
            planner.assert_called_once_with([base])
            self.assertEqual(plays, {"fixed/order/2-1":[Play("b",[b],1,"two"), Play("a",[a],1,"one")]})
            self.assertEqual((errors, statuses), ({},{}))
            exchange, _, _ = order_cases(base, None, fixed=True)
            self.assertEqual(exchange["fixed/exchange/1-2"][-1], Play("c",[c],3,"three"))
        with patch("cases.plans",return_value=[dict(error="blocked")]):
            plays, errors, _ = order_cases(base,2,(1,2))
            self.assertEqual(plays,{})
            self.assertEqual(errors,{"order/2-1":"blocked"})
            with self.assertRaisesRegex(SessionError,"blocked"):
                order_cases(base,2,fixed=True)

    def test_raw_replay_rejects_non_story_buttons_and_disabled_choices(self):
        m = Trial()
        replay_buttons(m, b"\1\1\3")
        self.assertEqual(m.path, b"\1\1\3")
        for bad in (b"\2", b"\3", b"\1\2", b"\1\4"):
            with self.assertRaisesRegex(SessionError, "enabled story"):
                replay_buttons(Trial(), bad)

    def test_live_groups_preserve_bad_plan_and_both_forks(self):
        cases = {str(k): [Play("test", list(k))] for k in product((1, 3), repeat=2)}
        cases["disabled"] = [Play("test", [1, 2])]
        cases["alias"] = [Play("test", [dict(labels=["2"]), 3])]
        for slots in (1, 3):
            records = []
            m = Trial()
            play_many(m, cases, slots, lambda **event: records.append(event))
            matched = {r["case"]:r["path"] for r in records if r["event"]=="consumed"}
            self.assertEqual(len(matched), 5)
            self.assertEqual(matched["alias"], "010303")
            self.assertEqual([r["case"] for r in records if r["event"]=="mismatch"], ["disabled"])
            self.assertLessEqual(m.peak, slots)
            self.assertEqual(m.saved, [])

    def test_discovery_never_supplies_a_missing_guide_action(self):
        f = Frontier()
        cases = {"short":[Play("time", [1])], "invalid":[Play("time", [1,2])]}
        for attempt in range(2):
            m = Trial()
            rows = []
            play_many(m, cases, 1, lambda **r: rows.append(r), frontier=f)
            self.assertEqual(m.path, b"\1\1")
            self.assertEqual(m.saved, [])
            self.assertEqual([r["path"] for r in rows if r["event"]=="discovery"],
                             ["0103"] if not attempt else [])
            self.assertEqual([r["case"] for r in rows if r["event"]=="mismatch"], ["invalid"])
            self.assertEqual([r["case"] for r in rows if r["event"]=="consumed"], ["short"])
        self.assertEqual(set(f.stops), {b"", b"\1", b"\1\1", b"\1\3"})

    def test_nested_discovery_respects_the_last_snapshot_slot(self):
        class Distinct(Trial):
            def advance(self, action):
                current = super().advance(action)
                if current["stop"]["kind"]=="menu":
                    current["stop"]["pc"] = len(self.path)
                return current

        m = Distinct()
        f = Frontier()
        cases = {"a":[Play("a",[1,1])], "b":[Play("b",[3,1])]}
        rows = []
        play_many(m, cases, 1, lambda **r: rows.append(r), frontier=f)
        self.assertEqual(m.peak, 1)
        self.assertEqual(m.saved, [])
        self.assertEqual({r["path"] for r in rows if r["event"]=="consumed"}, {"010101","010301"})
        self.assertEqual({r["path"] for r in rows if r["event"]=="discovery"}, {"010103"})
        self.assertNotIn(bytes.fromhex("010303"), f.stops)

    def test_pending_mismatch_and_completed_inputs_differ(self):
        recorded = {b"": title(), b"\1": menu()}
        def check(*args, entry=1):
            return resolve(recorded.get, [Play("course", list(args), entry)])[1]
        self.assertEqual(check(3), "pending")
        self.assertEqual(check(2), "mismatch")
        self.assertEqual(check(3, entry=3), "mismatch")
        recorded[b"\1\3"] = title()
        self.assertEqual(check(3), "consumed")
        self.assertEqual(check(3, 3), "mismatch")


class BindingTests(unittest.TestCase):
    def setUp(self):
        self.coord = ("seen0002", 21)
        self.row = dict(parentId="prompt", scriptMenuId="a", alternateScriptMenuIds=["b"],
                        role="live-choice")
        self.raw = dict(menus={"a":dict(scene="seen0001.ss", menuLine=12),
                               "b":dict(scene="seen0002.ss", menuLine=21)}, bindings=[self.row])
        self.variant = [dict(node="first", text="A"), dict(node="second", text="B")]
        self.guide = dict(menus=[dict(parent="prompt", id="a", variants=[self.variant])])
        self.stop = dict(options=[dict(text="A"),dict(text="B")])
        self.route = Route({})
        self.site = [7, 4, 9, 18, 99, 14, 1, 8, 8]

    def check(self, interval=3, button=1, node="first"):
        return Bindings(self.guide, self.raw).check(self.route,self.coord,interval,self.stop,button,node)

    def test_require_physical_id_button_and_whole_lineup(self):
        self.assertTrue(self.check())
        self.assertFalse(self.check(button=2))
        self.stop["options"][1]["text"] = "C"
        self.assertFalse(self.check())
        self.guide["menus"][0]["variants"].append([self.variant[0],dict(node="third",text="C")])
        self.assertTrue(self.check(button=2, node="third"))
        self.assertFalse(self.check(button=2, node="second"))
        self.coord = ("seen0002", 22)
        self.assertFalse(self.check())

    def test_menu_scope_can_follow_input_but_cannot_certify_an_earlier_ending(self):
        guard = dict(scene="seen0001.ss", line=4, taken=True)
        self.row["scope"] = guard
        visits = self.route.conditions["seen0001",4]
        self.assertIsNone(self.check())
        visits.append((5,self.site))
        self.assertTrue(self.check())
        self.assertFalse(self.route.scope(guard,(4,1)))
        guard["taken"] = False
        self.assertFalse(self.check())
        visits.append((6,self.site))
        self.assertIsNone(self.check())

    def test_date_writes_and_repeated_rounds(self):
        date = dict(scene="seen0001.ss",line=7)
        self.row["dateWrites"] = [date]
        self.raw["bindings"].append(dict(self.row,dateWrites=[dict(date,line=9)], parentId="other"))
        self.guide["menus"].append(dict(parent="other",id="a",variants=[[dict(node="else",text="A")]]))
        self.route.lines["seen0001",7].append((1,self.site))
        self.route.lines["seen0001",9].append((4,self.site))
        self.assertTrue(self.check())
        self.assertFalse(self.check(5))
        self.row["round"] = dict(resetLine=20, count=1)
        self.route.menus[self.coord].extend([(1,self.stop),(3,self.stop)])
        self.assertFalse(self.check())
        self.route.lines["seen0002",20].append((1,self.site))
        self.assertTrue(self.check())
        self.route.lines["seen0002",20].append((2,self.site))
        self.assertFalse(self.check())


class ActualOutcomes(unittest.TestCase):
    def setUp(self):
        self.point = dict(scene="seen0001.ss", line=55, scope=dict(scene="seen0001.ss", line=33, taken=True))
        self.expected = dict(kind="bad", points=[self.point])
        self.yes = [7, 33, 4, 18, 100, 9, 1, 1, 1]
        self.no = [7, 33, 4, 18, 100, 100, 1, 2, 2]
        self.reached = [7, 55, 110, 1, 0, 0, 1, 3, 3]

    def route(self, *sites):
        route = Route({})
        route.add(1, dict(sites=sites, variables=[], requests=[]), {7: "seen0001"})
        return route

    def test_only_correct_preceding_arm_and_real_title(self):
        route = self.route(self.yes, self.reached)
        self.assertTrue(all(route.check(self.expected, title()).values()))
        self.assertFalse(all(route.check(self.expected, menu()).values()))
        for sites in ([self.no,self.reached], [self.yes,self.no,self.reached], [self.reached], [self.yes]):
            self.assertFalse(all(self.route(*sites).check(self.expected, title()).values()))
        self.point["additionalScope"] = [dict(scene="seen0001.ss", line=10, taken=True)]
        self.assertFalse(route.hit(self.point))

    def test_repeated_or_ambiguous_jump_does_not_imply_an_arm(self):
        ambiguous = [*self.yes[:4], 9, 9, 1, 1, 1]
        self.assertIsNone(direction(ambiguous))
        self.assertIsNone(self.route(ambiguous, self.reached).hit(self.point))
        spanning = [*self.yes[:6], 2, 1, 4]
        self.assertIsNone(self.route(spanning, self.reached).hit(self.point))
        self.assertFalse(direction([*self.yes[:3], 17, *self.yes[4:]]))
        with self.assertRaises(SessionError):
            direction([*self.yes[:5], 20, *self.yes[6:]])

    def test_else_if_needs_a_witness_for_the_entry_guard(self):
        marker = [7, 33, 1, 1, 0, 0, 1, 1, 1]
        body = [7, 34, 9, 1, 0, 0, 1, 2, 2]
        second = [7, 33, 103, 18, 140, 108, 1, 3, 3]
        route = self.route(marker, self.no, second, [*self.reached[:7], 4, 4])
        self.point["scope"]["taken"] = False
        self.assertIsNone(route.hit(self.point))
        route.entries = set(arm_entries([self.yes, [*body[:7], 3, 3]]))
        self.assertIsNone(route.hit(self.point))
        route.entries = set(arm_entries([self.yes, body]))
        self.assertTrue(route.hit(self.point))
        self.point["scope"]["taken"] = True
        self.assertFalse(route.hit(self.point))
        route.lines[("seen0001",33)].append((1,marker))
        self.assertIsNone(route.hit(self.point))

    def test_untagged_else_if_needs_an_actual_false_edge_and_immediate_body(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            (root/"seen0001.ss").write_text("IF(foo){\n}\nELSEIF(bar){\n\nbody\n}", encoding="utf8")
            markers = source_markers(root, {("seen0001",1), ("seen0001",3)})
        self.assertEqual(markers, {("seen0001",5):3})
        start = [7,1,1,1,0,0,1,1,1]
        head = [7,1,4,18,99,99,1,4,4]
        guard = [7,1,103,18,140,108,1,9,9]
        body = [7,5,108,1,0,0,1,10,10]
        def detect(*events):
            return list(chained_entries(events, {7:"seen0001"}, markers))
        self.assertEqual(detect(start,head,guard,body), [(("seen0001",3),guard)])
        for rows in ((start,guard,body), (start,head,guard), (start,head,[*guard[:5],140,1,9,9],body),
                     (start,head,guard,[*body[:7],11,11]),(start,head,guard,[7,6,*body[2:]]),
                     (start,[*head[:6],2,4,6],guard,body), (start,[*head[:5],9,1,4,4],guard,body)):
            self.assertEqual(detect(*rows), [])

    def test_false_else_if_needs_an_exact_chain_and_a_measured_true_entry(self):
        with TemporaryDirectory() as d:
            root = Path(d)
            (root/"seen0001.ss").write_text(
                "IF(foo){\n}\nELSEIF(bar){\n ; label\n\nbody\n}\nELSEIF(baz){\n; empty\n}", encoding="utf8")
            markers = source_markers(root, {("seen0001",3), ("seen0001",8)})
        self.assertEqual(markers, {("seen0001",6):3})
        start = [7,1,1,1,0,0,1,1,1]
        head = [7,1,4,18,99,99,1,4,4]
        guard = [7,1,103,18,140,108,1,9,9]
        body = [7,6,108,1,0,0,1,10,10]
        false = [*guard[:5],140,1,9,9]
        pending, anchors = [], defaultdict(set)
        def collect(*events):
            return list(chained_entries(events, {7:"seen0001"}, markers, anchors=anchors, skipped=pending))
        self.assertEqual(collect(start, head, false), [])
        self.assertEqual(list(skipped_entries(pending, anchors)), [])
        self.assertEqual(collect(start, head, guard, body), [(("seen0001",3),guard)])
        self.assertEqual(list(skipped_entries(pending, anchors)), [(("seen0001",3),false)])
        for rows in ((start,false), (start,head,[*false[:7],10,10]),
                     (start,head,[*false[:6],2,9,19]), (start,[7,1,5,*head[3:]],false),
                     (start,head,[*false[:4],150,150,1,9,9]), (start,[*head[:5],9,1,4,4],false)):
            pending.clear()
            self.assertEqual(collect(*rows), [])
            self.assertEqual(list(skipped_entries(pending, anchors)), [])
        collect(start, head, false)
        next(iter(anchors.values())).add(("seen0001",7))
        self.assertEqual(list(skipped_entries(pending, anchors)), [])

    def test_only_a_measured_exclusive_head_can_rule_out_an_absent_else_if(self):
        head = tuple(self.yes[:5])
        coord = ("seen0001",42)
        gate = dict(scene="seen0001.ss",line=42,taken=True)
        mark = [7,33,1,1,0,0,1,1,1]
        jump = self.yes[:7]+[2,2]
        route = self.route(mark,jump)
        self.assertIsNone(route.menu_scope(gate,1))
        route.chains = {coord:{head}}
        self.assertIsNone(route.menu_scope(gate,1))
        route.entries = {head}
        self.assertIs(route.menu_scope(gate,1),False)
        self.assertIsNone(route.menu_scope(gate,0))
        self.assertFalse(route.scope(gate,(1,3)))
        route.chains[coord].add((7,33,20,18,100))
        self.assertIsNone(route.menu_scope(gate,1))
        route.chains[coord] = {head}
        route.conditions[("seen0001",33)] = [(1, self.no)]
        self.assertIsNone(route.menu_scope(gate,1))
        route.conditions[("seen0001",33)] = [(1,jump),(1,jump)]
        self.assertIsNone(route.menu_scope(gate,1))

    def test_award_needs_its_own_flag_and_orb_transition(self):
        route = Route({"G:0":1, "G:2":0})
        expected = dict(orbs=-1, flag=2)
        route.current.update({"G:0":0,"G:2":1})
        self.assertFalse(route.award(expected))
        route.moves = [(1, 10, "G:2", 0, 1), (1, 11, "G:0", 1, 0)]
        self.assertFalse(route.award(expected))
        route.moves[1] = (1, 10, "G:0", 1, 0)
        self.assertTrue(route.award(expected))
        self.assertFalse(route.award(dict(orbs=1,flag=2)))
        route.before["G:2"] = 1
        self.assertFalse(route.award(expected))

    def test_event_requires_live_request_all_flags_and_persistent_location(self):
        goal = dict(kind="event", eventKey="Master", points=[],
                    persistent=[dict(scene="seen0001.ss", line=55)])
        route = self.route(self.reached)
        route.before.update({"G:22":1, "G:117":0})
        route.current.update({"G:22":1, "G:117":1})
        self.assertFalse(all(route.check(goal, menu()).values()))
        route.requests.append("ach_fuko_master")
        self.assertFalse(all(route.check(goal, menu()).values()))
        route.moves.append((1,10,"G:117",0,1))
        self.assertTrue(all(route.check(goal, menu()).values()))
        route.before["G:117"] = 1
        route.moves.clear()
        route.requests.clear()
        self.assertFalse(all(route.check(goal, menu()).values()))
        route.requests.append("ach_fuko_master")
        route.lines.clear()
        self.assertFalse(all(route.check(goal, menu()).values()))

    def test_scene_request_for_a_menu_requires_an_actual_stop_there(self):
        goal = dict(kind="scene", points=[], menus=[dict(scene="seen0001.ss", menuLine=2, labels=["0","1","2"])])
        route = Route({})
        route.menus["seen0001",2].append((3, menu()))
        self.assertTrue(route.check(goal, menu())["liveMenu"])
        self.assertFalse(route.check(goal, dict(menu(), line=4))["liveMenu"])
        self.assertFalse(route.check(goal, title())["liveMenu"])
        goal["menus"][0]["labels"][0] = "wrong lineup"
        self.assertFalse(route.check(goal, menu())["liveMenu"])


if __name__ == "__main__":
    unittest.main()
