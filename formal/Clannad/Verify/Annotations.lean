import Clannad.ChoiceHistory
import Clannad.Verify.EndingGuidance
import Clannad.Verify.SubEvent

namespace Clannad.Verify.RouteGuidance.Annotations

/-- The planner adds the visit on both answers and its complement on
the skipped arm. Check each raw guard before applying choice history. -/
def visit (ev : Evidence) : Check Unit := do
  let gate ← role ev "condition" 6800 14591
  let visit ← role ev "option" 6800 11028 (some 1)
  let follow ← earlier ev.c gate
  atSite ev follow 6800 11780
  unless gate.requiresVisit == some visit.id do invalid "wrong visit prerequisite"
  let src ← pos ev 6800 11028
  let menu ← pos ev 6800 11780
  discard <| directSite ev visit src (some 1)
  dispatch ev src (some 1) [] {dst := {cursor := menu}}
  dispatch ev src (some 0) [] {dst := {cursor := ⟨6800,4948⟩}, avoid := some menu}
  let arms := adjacent ev.c gate
  unless arms.size == 3 do invalid "expected two answers and one bypass"
  for skip in [true,false] do
    let group := arms.filter fun n => (n.skippedOnly == some true) == skip
    let goals := group.flatMap fun n => ev.c.goals[n.id]?.getD #[]
    let i := if skip then 0 else 1
    unless group.size == (if skip then 1 else 2) && goals.size == group.size &&
        ChoiceHistory.certify ev.p ev.graph #[{cursor := src, action := some (.choose i)}] #[] false goals do
      invalid s!"visit choice {i} does not match the follow-up guards"

private def writers (g : Solver.Graph) (k : Slot) :=
  g.nodes.toList.filterMap fun n => if n.ins.op.destination == some k then some n.pos else none

def noLaterWrite (p : Program) (g : Solver.Graph) (a : Cursor) (k : Slot) :=
  let ws := writers g k
  GlobalInvariants.checkProgramAt p (fun sc pc i =>
    i.op.destination != some k || ws.contains ⟨sc,pc⟩) (fun _ _ _ => true) &&
  FormulaTruth.check p g (ChoiceHistory.producers [{cursor := a}] ws (.lit 0) true [])

/-- At any instruction writing the slot, the first test cannot already
have occurred in this play. The graph only proposes the set of writers. -/
theorem noLaterWrite_sound {p g a k s m h c i} (ok : noLaterWrite p g a k)
    (run : FormulaTruth.Run p [{id := "producer", site := {cursor := a}}] s m h)
    (pos : s.cursor = some c) (fetch : p.fetch c = some i) (dest : i.op.destination = some k) :
    h.current.observed.contains "producer" = false := by
  obtain ⟨cover,proof⟩ := Bool.and_eq_true_iff.mp ok
  have mem := GlobalInvariants.checkProgramAt_sound cover (by intros; rfl) fetch
  have hit : c ∈ writers g k := by simpa [dest] using mem
  have eq := ChoiceHistory.producers_sound proof run hit pos
  simp [Expr.eval] at eq
  exact eq.1

/-- Prove both polarities at the repeat. Also ask the reverse history
question at every possible writer, including idempotent writes. -/
def repeated (ev : Evidence) (sectionId : Option String := none) : Check Unit := do
  let (_,gate) ← one (ev.c.nodes.toArray.filter fun (id,n) => n.repeatObservation.isSome &&
    sectionId.all (fun sec => ev.c.sectionsByNode[id]? == some sec)) "repeated test"
  atSite ev gate 421 196
  unless gate.conditionFormula.isSome do invalid "missing repeated formula"
  let first ← branch ev.c (← role ev "condition" 421 22) true
  let a ← pos ev 421 22
  let b ← pos ev 421 196
  let site ← directSite ev first a
  let some (.test e _) := (ev.p.fetch a).map Instr.op | invalid "missing first test"
  let some (.test f _) := (ev.p.fetch b).map Instr.op | invalid "missing repeat test"
  unless gate.repeatObservation == some first.id && site.branch == some (e,true) && e == f &&
      FormulaTruth.check ev.p ev.graph (ChoiceHistory.producers [site] [b] f true [9,1089,410]) do
    invalid "repeated test disagrees with the earlier observation"
  for k in Solver.readSlots e do
    unless noLaterWrite ev.p ev.graph a k do invalid "possible write after the first observation"

private def sideTarget (ev : Evidence) : Check Unit := do
  let side ← role ev "selection" 414 722
  let gate ← directSite ev (← parent ev.c side) (← pos ev 414 720)
  let test := Expr.bin .gt (.read ⟨.g,20⟩) (.lit 0)
  unless gate.branch == some (test,true) && side.sideTarget == some true &&
      (ev.p.fetch (← pos ev 414 720)).map Instr.op ==
        some (.test test 330) &&
      (ev.p.fetch (← pos ev 414 732)).map Instr.op == some (.set ⟨.f,802⟩ (.read ⟨.g,20⟩)) do
    invalid "side target must be the persistent counter menu"
  dispatch ev (← pos ev 414 722) (some 1) [] {dst := {cursor := (← pos ev 414 732)}}

private def eventTarget (ev : Evidence) : Check Unit := do
  let event ← role ev "option" 420 291
  unless event.eventTarget == some true &&
      (ev.p.fetch (← pos ev 420 291)).map Instr.op == some (.call 555 0) do
    invalid "event target must enter the gamebook"

/-- The internal jump shows the first question. The next physical menu
is instead the retry prompt, on every round and for every incoming stack. -/
def returns (ev : Evidence) (table : Guide.Menus) : Check Unit := do
  let retry ← pos ev 555 283
  let start ← pos ev 555 20
  let hidden ← one (table.hidden.filter fun m => m.scene == "seen0555.ss" && m.menuLine == 283) "retry prompt"
  let some (.menu _ opts) := (ev.p.fetch retry).map Instr.op | invalid "missing retry prompt"
  unless opts.size == 2 && hidden.scriptMenuId == scriptKey 555 283 do invalid "wrong retry menu"
  dispatch ev retry (some 0) [] {dst := {cursor := start}}
  dispatch ev retry (some 1) [] {dst := {cursor := SubEvent.Book.joinPoint}} [SubEvent.Book.joinPoint]
  let mut links : Std.HashSet String := {}
  for (pc,ds) in SubEvent.Book.stages do
    let menu := Cursor.mk 555 pc
    for (i,dst) in ds.enum do
      unless dst == retry.pc do continue
      let (_,answer) ← one (ev.c.nodes.toArray.filter fun (id,_) =>
        (ev.c.goals[id]?.getD #[]).any fun o =>
          o.cursor == menu && o.action == some (.choose i)) s!"gamebook answer {pc}/{i}"
      let n ← child ev.c answer
      let z ← one (sitesFor ev.c n.id) s!"return site at {n.id}"
      let j ← one n.jumps s!"retry link at {n.id}"
      atSite ev (← resolve ev.c j.target) 555 20
      unless j.kind == .menuReturn && j.internal == some true &&
          table.returnMenus[n.id]? == some hidden.scriptMenuId &&
          ev.c.sectionsByNode[n.id]? == hidden.sectionId do invalid s!"wrong return menu at {n.id}"
      dispatch ev menu (some i) [] {dst := z.site}
      dispatch ev z.site.cursor none [] {dst := {cursor := retry}}
      unless !links.contains n.id do invalid s!"duplicate retry card {n.id}"
      links := links.insert n.id
  unless table.returnMenus.size == links.size do invalid "wrong set of retry links"

/-- Scope declarations, never the catalog used to resolve their dependencies.
Select by the expected owner even when the annotation itself is missing. -/
def check (ev : Evidence) (table : Guide.Menus) (sectionId : Option String := none) : Check Unit := do
  let owns := fun id => sectionId.all (fun sec => ev.c.sectionsByNode[id]? == some sec)
  let nodes := ev.c.nodes.toArray.filter fun (id,_) => owns id
  let active := fun sec => sectionId.all (· == sec)
  if active "after-story" then
    discard <| one (nodes.filter fun (_,n) => n.requiresVisit.isSome) "visit prerequisite"
    visit ev
  if active "public/apr-14" then
    discard <| one (nodes.filter fun (_,n) => n.sideTarget.isSome) "side target"
    sideTarget ev
  if active "public/apr-20" then
    discard <| one (nodes.filter fun (_,n) => n.eventTarget.isSome) "event target"
    eventTarget ev
    returns ev {table with returnMenus := table.returnMenus.filter fun id _ => owns id}
  if active "public/apr-21" then repeated ev sectionId

end Clannad.Verify.RouteGuidance.Annotations
