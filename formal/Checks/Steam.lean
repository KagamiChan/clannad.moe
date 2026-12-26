import Air.Verify
import Steam.Coverage
import Steam.Replay

open Steam

private def sample := compile #[
  ⟨⟨"seen050", 10⟩, .menu 6004 2, 20⟩,
  ⟨⟨"seen050", 20⟩, .branch 6004 .eq 0 ⟨"seen050", 39⟩, 30⟩,
  ⟨⟨"seen050", 30⟩, .exit, 40⟩,
  ⟨⟨"seen050", 40⟩, .exit, 50⟩]

private def accept (picks : List Nat) (ending : Nat) :=
  let answers := picks.map fun i => Answer.mk ⟨"seen050", 10⟩ i
  (sample.bind fun p => run p "seen050" [] answers ⟨"seen050", ending⟩).isSome

#guard accept [0] 30
#guard accept [1] 40
#guard !accept [1] 30
#guard !accept [] 30
#guard !accept [0, 0] 30
#guard !accept [2] 40
#guard !accept [1] 39

-- The counter and the call stack can each grow without a repeated VM state.
private def loops (op : Steam.Op) : Bool :=
  let rows : Array Row := #[⟨⟨"loop", 0⟩, .add 1 1, 1⟩, ⟨⟨"loop", 1⟩, op, 2⟩,
    ⟨⟨"loop", 2⟩, .exit, 3⟩]
  (compile rows).any fun p => (run p "loop" [] [] ⟨"loop", 2⟩).isNone

#guard loops (.jump ⟨"loop", 0⟩)
#guard loops (.call ⟨"loop", 0⟩)

-- A changing counter can reach the exit, including through repeated
-- calls from one site after the previous invocation has returned.
private def countsToThree (op : Steam.Op) : Bool :=
  (compile #[⟨⟨"count", 0⟩, op, 1⟩,
    ⟨⟨"count", 1⟩, .branch 1 .eq 3 ⟨"count", 0⟩, 2⟩,
    ⟨⟨"count", 2⟩, .exit, 3⟩,
    ⟨⟨"inc", 0⟩, .add 1 1, 1⟩, ⟨⟨"inc", 1⟩, .ret, 2⟩]).any fun p =>
      (run p "count" [] [] ⟨"count", 2⟩).any fun t => t.regs.read (slot 1) == 3

#guard countsToThree (.add 1 1)
#guard countsToThree (.call ⟨"inc", 0⟩)
#guard loops (.jump ⟨"loop", 1⟩)
-- The branch always retries as the counter moves away from zero.
#guard loops (.branch 1 .eq 0 ⟨"loop", 0⟩)

-- A second visit after consuming an answer can legitimately exit.
#guard (compile #[⟨⟨"retry", 0⟩, .menu 1 2, 1⟩,
    ⟨⟨"retry", 1⟩, .branch 1 .eq 1 ⟨"retry", 0⟩, 2⟩, ⟨⟨"retry", 2⟩, .exit, 3⟩]).any
  fun p => (run p "retry" [] [⟨⟨"retry", 0⟩, 0⟩, ⟨⟨"retry", 0⟩, 1⟩] ⟨"retry", 2⟩).isSome

private def coverage := sample.bind fun p =>
  run p "seen050" [] [⟨⟨"seen050", 10⟩, 1⟩] ⟨"seen050", 40⟩
#guard coverage.map (·.arms) == some #["seen050+20:False"]

private def conditional : Event := ⟨("bird+20", 0), [("dream+10", 1)], none, "bird+30:False", none⟩
#guard conditional.matches [("dream+10", 1), ("bird+20", 0)] #["bird+30:False"]
#guard !conditional.matches [("bird+20", 0)] #["bird+30:False"]
#guard !conditional.matches [("dream+10", 1), ("bird+20", 0)] #["bird+30:True"]

-- Source execution skips to the first retained record at or after the raw next offset.
-- An overlapping pair would instead advance to a different row after compilation.
#guard (compile #[⟨⟨"seen050", 10⟩, .set 1 1, 30⟩,
                  ⟨⟨"seen050", 20⟩, .exit, 40⟩]).isNone

private def delayed : Event := ⟨("early", 0), [], none, "guard:True", some "later"⟩
#guard !delayed.occurs [("early", 0), ("detour", 0)]
#guard !delayed.occurs [("later", 0), ("early", 0)]
#guard delayed.occurs [("early", 0), ("later", 1)]

private def series : Event := ⟨("last", 1), [("first", 0), ("next", 1)],
    some ("skip", 0), "later:False", none⟩
#guard series.matches [("first", 0), ("skip", 1), ("next", 1), ("last", 1)] #["later:False"]
#guard series.occurs [("first", 0), ("next", 1), ("last", 1)]
#guard !series.matches [("first", 0), ("skip", 0), ("next", 1), ("last", 1)] #["later:False"]
#guard !series.occurs [("next", 1), ("first", 0), ("last", 1)]
#guard !series.occurs [("first", 0), ("last", 1), ("next", 1)]
#guard !series.occurs [("first", 0), ("next", 1), ("last", 1), ("skip", 0)]

-- The two paths merge before the event. Only one has the prerequisite.
private def merged : Reduction.Rows := #[
  ⟨"dream+10", #[1,1]⟩, ⟨"dream+20", #[]⟩, ⟨"bird+20", #[3,3]⟩, ⟨"end", #[]⟩]
private def handoff (i : Nat) := if i == 1 then some 2 else none
#guard conditional.reachable merged 0 handoff == some true
#guard conditional.reachable merged 0 (fun _ => none) == some false
#guard conditional.reachable merged 2 handoff == some false
#guard ({conditional with excluded := some ("dream+10",1)}).reachable merged 0 handoff == some false
#guard ({conditional with visit := some "dream+10"}).reachable merged 0 handoff == some false
#guard ({conditional with trigger := ("dream+10",1), prior := [], visit := some "bird+20"}).reachable merged 0 handoff == some true

open Lean

-- No replay witnesses. The first trigger fixes the prerequisite boundary,
-- even if the same answer appears again after satisfying the prerequisite.
private def inventory (first : String) (next : Nat) (published : Bool) : Except String Unit :=
  let rows : Reduction.Rows := #[⟨first,#[next]⟩, ⟨"prior",#[2]⟩, ⟨"hit",#[3]⟩, ⟨"exit",#[]⟩]
  let event : Event := ⟨("hit",0),[("prior",0)],none,"guard",none⟩
  let plans := Json.mkObj [("s/0", Json.mkObj (if published then [("e",.null)] else []))]
  verifyEventInventory [("s",0)] #[("e",event)] (Json.mkObj [("s/0",toJson 0)]) plans
    (fun _ _ root e => e.reachable rows root (fun _ => none))

#guard (inventory "hit" 1 false).isOk
#guard (inventory "other" 1 true).isOk
private def inventoryError (first : String) (next : Nat) (published : Bool) : String :=
  match inventory first next published with
  | .error msg => msg
  | .ok _ => ""

#guard inventoryError "hit" 1 true == "Event inventory mismatch for s/0 at e"
#guard inventoryError "other" 1 false == "Event inventory mismatch for s/0 at e"
#guard inventoryError "other" 0 false == "Uncertified event inventory for s/0 at e"
#guard inventoryError "other" 4 false == "Uncertified event inventory for s/0 at e"

private def endingBinding (chapter : String) (h pick : Nat) :=
  (do
    let goals ← Json.parse r#"{"s/0":{"s+20":{"witness":[["s+10",0]]}}}"#
    let indexes ← PlanIndexes.record {} ordinaryPicks goals [] chapter none 1 "s" h [("s+10",pick)] "s+20"
    planIndexJson goals indexes.goals : Except String Json).isOk

#guard endingBinding "s/0" 0 0
#guard !endingBinding "s/0" 1 0
#guard !endingBinding "s/0" 0 1
#guard !endingBinding "s/1" 1 0

-- Two identical full runs are indexed separately when a chapter can also
-- be reached by continuing the earlier plan.
private def eventBinding (starts : List String) :=
  (do
    let plans ← Json.parse r#"{"dream/0":{"e":{}},"bird/1":{"e":{}}}"#
    let route : EventRoute := ⟨"e","dream",0,[("dream+1",0),("bird+2",1)],"bird+3"⟩
    let routes := [("dream/0",route), ("bird/1",route)]
    let mut indexes : PlanIndexes := {}
    for chapter in starts, i in [:starts.length] do
      indexes ← indexes.record ordinaryPicks .null routes chapter (some "e") i "dream" 0
        route.picks route.target
    planIndexJson plans indexes.events : Except String Json).isOk

#guard eventBinding ["dream/0","bird/1"]
#guard !eventBinding ["dream/0"]
#guard !eventBinding ["dream/0","dream/0","bird/1"]
#guard !eventBinding ["dream/0","bird/0"]

-- Empty witness table. Counts alone cannot distinguish the exact complement
-- from a forged source location or a duplicate of the opposite outcome.
private def branchRow (cmp : Cmp) : Row :=
  ⟨⟨"s",10⟩,.branch 7 cmp 0 ⟨"s",20⟩,20⟩

private def inventoryResult (absent : Array String) :=
  let closure := Json.mkObj [("guard_arms",toJson 0),("missing_guard_arms",toJson absent),
    ("missing_menus",toJson (#[] : Array String))]
  match Coverage.verify {} #[branchRow .eq] closure #[] with
  | .ok _ => "ok"
  | .error msg => msg

#guard inventoryResult #["s+10:False","s+10:True"] == "ok"
#guard inventoryResult #["s+10:False","s+11:True"] == "Guard inventory mismatch: expected 0 witnessed arms and the exact missing complement"
#guard inventoryResult #["s+10:False","s+10:False"] == "Guard inventory mismatch: expected 0 witnessed arms and the exact missing complement"
#guard inventoryResult #["s+10:True"] == "Guard inventory mismatch: expected 0 witnessed arms and the exact missing complement"

-- Both branches rejoin immediately. Changing only the comparison preserves
-- every choice and exit, but makes the forbidden guard outcome reachable.
private def allowsBranch (cmp : Cmp) (absent : Array String) :=
  (compile #[branchRow cmp,⟨⟨"s",20⟩,.exit,30⟩]).any fun p =>
    Reduction.check p #[⟨"s+20",#[]⟩] 0 0 [] (Guard.protect (Guard.index absent.toList) Reduction.unrestricted)

#guard allowsBranch .eq #["s+10:False"]
#guard !allowsBranch .ne #["s+10:False"]
#guard !allowsBranch .eq #["s+10:True"]

-- An observation can describe a true predicate without naming the VM test.
#guard sample.any fun p =>
  (Guard.label p {cursor := ⟨0,1⟩, branch := some (.lit 1,true)}).isNone

-- Direct bird roots bypass the DREAM handoff. Both arms rejoin at a
-- valid exit, so only the missing-arm obligation distinguishes them.
private def directBird (history : Nat) (forbidden : Bool) :=
  (compile #[⟨⟨"seen163",10⟩,.branch 12019 .eq 0 ⟨"seen163",20⟩,20⟩,
             ⟨⟨"seen163",20⟩,.exit,30⟩]).any fun p =>
    Air.validate p (Guard.index [Reduction.arm "seen163+10" forbidden]) (fun _ => Reduction.unrestricted)
      #[⟨"seen163+20",#[]⟩] "seen163" 0 0 history

#guard directBird 0 false && !directBird 0 true
#guard directBird 1 true && !directBird 1 false
