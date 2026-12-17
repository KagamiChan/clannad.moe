"""Timed input must not reuse a normal ending, or share a differently timed journal."""

from contextlib import closing
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace
import unittest
from unittest.mock import Mock, patch

from explore import traverse
from journal import Journal, ReturnTimeout, Session, check_receipts, interval
from outcomes import timed_control
from probe import SessionError
from test_explore import Machine, menu, title
from test_journal import START, AFTER
from timed import TimedBatch, commands, schedule, verified_returns


class Timed(unittest.TestCase):
    def test_only_a_complete_timeout_before_menu_opening_can_be_reported(self):
        rows = ["choose 1 at 2,3"]
        for step in range(1,906):
            rows.append(f"frame={step} scene=0 fetches=1 dispatch=1234567812345678 stack=1234")
            if step==4:
                rows.append("return-input frame=4 scene=4 line=10 pc=15 state=26")
        rows += ["logical-end count=0 fetches=905","literal-end count=0 fetches=905",
                 "interval sites=0 fetches=905","return-timeout frame=905 scene=4 line=10 pc=15 state=26"]
        with self.assertRaises(ReturnTimeout) as caught:
            interval(iter(rows),1,menu(),1,return_after=4)
        self.assertEqual(caught.exception.details["frames"],905)
        for bad in (rows[:-2]+rows[-1:], rows[:-4]+rows[-2:],
                    rows[:-1]+[rows[-1].replace("905","904")],
                    rows[:7]+["return-menu frame=5"]+rows[7:]):
            with self.assertRaises(SessionError) as caught:
                interval(iter(bad),1,menu(),1,return_after=4)
            self.assertNotIsInstance(caught.exception,ReturnTimeout)

    @patch("timed.log")
    def test_missed_window_restores_and_checks_the_next_delay_without_accepting_a_partial(self, emit):
        class Inputs(Machine):
            def __init__(self):
                super().__init__()
                self.current = dict(stop=title())

            def advance(self, action):
                if group.returns.get(self.path+bytes([action]))==4:
                    raise ReturnTimeout("ignored",frames=905,fetches=1000)
                super().advance(action)
                self.current = dict(stop=menu() if len(self.path)==1 else title())
                group.accept(self.path,self.current,b"",1,"checkpoint")
                return self.current

            def checkpoint(self, command):
                super().checkpoint(command)
                if command=="restore":
                    self.current = dict(stop=menu())

        trials = []
        for wait in (4,12):
            keys,returns = schedule(dict(buttons="0101",returns=[[2,wait]]))
            db = SimpleNamespace(readonly=False,has_globals=True,returns=returns,
                                 lookup=Mock(return_value=None),accept=Mock(return_value=1))
            trials.append((str(wait),commands(keys,returns),db))
        group = TimedBatch(trials,True,windows=True)
        group.session = Inputs()
        traverse(group,[program for _,program,_ in trials],lambda p,info:None)
        self.assertEqual(group.missed,["4"])
        self.assertEqual(group.session.saved,[])
        self.assertEqual([db.accept.call_count for _,_,db in trials],[1,3])
        self.assertEqual(emit.call_args.kwargs["event"],"missed-window")
        with self.assertRaisesRegex(SessionError,"paired rewind"):
            TimedBatch(trials,False,windows=True)
        with self.assertRaisesRegex(SessionError,"final timed"):
            TimedBatch([("later",trials[0][1]+((1,0),),trials[0][2])],True,windows=True)
        trials[0][2].lookup.return_value = dict(stop=title())
        for windows in (False,True):
            group = TimedBatch(trials,True,windows=windows)
            group.session = Inputs()
            with self.assertRaises(ReturnTimeout):
                traverse(group,[program for _,program,_ in trials],lambda p,info:None)

    def test_forks_with_equal_buttons_keep_the_delay_and_every_later_step_separate(self):
        class Inputs(Machine):
            def __init__(self):
                super().__init__()
                self.current = dict(stop=title())

            def advance(self, action):
                super().advance(action)
                self.current = dict(stop=menu(),delay=group.returns.get(self.path,0))
                group.accept(self.path,self.current,b"",1,"checkpoint")
                return self.current

            def checkpoint(self, command):
                super().checkpoint(command)
                if command=="restore":
                    self.current = dict(stop=menu() if self.path else title())

        for slots in (1,3):
            cases = []
            for i,(n,wait) in enumerate([(2,12),(2,25),(3,12),(3,25),(2,12)]):
                buttons,returns = schedule(dict(buttons="01010101",returns=[[n,wait]]))
                target = SimpleNamespace(readonly=False,has_globals=True,returns=returns,accept=Mock(return_value=1))
                cases.append((i,commands(buttons,returns),target))
            group = TimedBatch(cases,False)
            group.session = Inputs()
            reached = []
            traverse(group,[r[1] for r in cases],lambda path,info:reached.append(path),slots)
            self.assertEqual(group.session.saved,[])
            self.assertLessEqual(group.session.peak,slots)
            self.assertEqual(sum(len(p)==1 for p in reached),1)
            self.assertEqual({p for p in reached if len(p)==4},{r[1] for r in cases})
            for _,program,target in cases:
                self.assertEqual([args.args[0] for args in target.accept.call_args_list],
                                 [buttons[:n] for n in range(1,5)])
                self.assertEqual([args.args[1]["delay"] for args in target.accept.call_args_list],
                                 [wait for _,wait in program])
            cases[0][2].readonly = True
            with self.assertRaisesRegex(SessionError,"Mixed timed"):
                TimedBatch(cases,False)

    def test_timed_fork_rejects_wrong_schedule_and_nonstory_title_control(self):
        class Fake:
            path = b""
            current = dict(stop=title())
        db = SimpleNamespace(returns={b"\1\1":7},readonly=False,has_globals=True)
        batch = TimedBatch([("a",((1,0),(1,8)),db)],False)
        batch.session = Fake()
        with self.assertRaisesRegex(SessionError,"Unavailable input"):
            batch.advance((2,0))
        batch.session.path = b"\1"
        batch.path = ((1,0),)
        batch.session.current = dict(stop=menu())
        with self.assertRaisesRegex(SessionError,"bound journal"):
            batch.advance((1,8))

    def test_schedule_requires_distinct_valid_choice_positions_and_delays(self):
        buttons, stops = schedule(dict(buttons="01020101",returns=[[2,5],[4,60]]))
        self.assertEqual(stops,{buttons[:2]:5,buttons:60})
        self.assertEqual(schedule(dict(buttons="01",returns=[[1,7]])),(b"\1",{b"\1":7}))
        for values in ([],[[0,4]],[[2,3]],[[2,6],[2,10]],[[3,5]],[[2,True]]):
            with self.assertRaises(SessionError):
                schedule(dict(buttons="0102",returns=values))

    def test_only_story_buttons_may_schedule_a_return_from_the_title(self):
        for stop,button in ((title(),2),(title(),3),(dict(menu(),dialog=6),1)):
            journal = SimpleNamespace(readonly=False,returns={bytes([button]):8})
            session = Session(".",journal)
            session.current = dict(stop=stop,end=10)
            session.send = Mock()
            with self.assertRaisesRegex(SessionError,"story entry"):
                session.advance(button)
            session.send.assert_not_called()

    def test_return_proof_cannot_be_replaced_by_natural_title_or_new_timing(self):
        startup = interval(iter(START),0)
        prompt = interval(iter(AFTER),1,startup[0]["stop"],1)
        records = ["choose 2 at 100,100"]
        stages = ["input","menu","confirm","title"]
        for n in range(2,9):
            records.append(f"frame={n} scene=0 fetches=1 dispatch=1234567812345678 stack=1234")
            if n>=5:
                records.append(f"return-{stages[n-5]} frame={n} scene=0")
        records.extend(["interval sites=0 fetches=7",START[-2].replace("step=0","step=8"),"title-ready"])
        def read(rows,delay):
            return interval(iter(rows),2,prompt[0]["stop"],2,return_after=delay)
        info,witness = read(records,4)
        self.assertEqual(len(info["return_events"]),4)
        for bad in ([r for r in records if not r.startswith("return-")],
                    [r for r in records if not r.startswith("return-title")],
                    [r.replace("return-confirm","return-menu") for r in records],
                    [r.replace("return-input frame=5","return-input frame=6") for r in records]):
            with self.assertRaises(SessionError):
                read(bad,4)
        for delay in (5,None):
            with self.assertRaises(SessionError):
                read(records,delay)
        with TemporaryDirectory() as folder:
            path = Path(folder)/"control.db"
            with closing(Journal(path,returns={b"\1\2":4})) as db:
                db.accept(b"",*startup,0.1,"desktop")
                db.accept(b"\1",*prompt,0.1,"desktop")
                db.accept(b"\1\2",info,witness,0.1,"desktop")
                check_receipts(db.db,verify_lengths=True)
                result = dict(state="consumed",path="0102",status="failed",finalRun="passed")
                control = timed_control(db,b"\1\2",result)
                self.assertTrue(control["controlOnly"])
                self.assertEqual(control["comparison"],result)
                self.assertEqual(control["returns"][0]["events"],info["return_events"])
                with self.assertRaisesRegex(SessionError,"Incomplete timed"):
                    verified_returns(db,b"\1\2\1")
                for invalid in (b"\1",b"\1\1"):
                    with self.assertRaisesRegex(SessionError,"Unexpected history"):
                        verified_returns(db,invalid)
                for state,prefix in (("mismatch","0102"),("pending","0102"),("consumed","01")):
                    with self.assertRaisesRegex(SessionError,"matching button"):
                        timed_control(db,b"\1\2",dict(result,state=state,path=prefix))
                db.returns[b"\1\2"] = 5
                with self.assertRaisesRegex(SessionError,"scheduled return"):
                    timed_control(db,b"\1\2",result)
            for timing in ({},{b"\1\2":5},{b"\1\1":4}):
                with self.assertRaisesRegex(SessionError,"observation settings"):
                    Journal(path,readonly=True,returns=timing)
