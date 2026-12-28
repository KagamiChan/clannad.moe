import Clannad.RoutePartition

namespace Clannad.Verify
open RoutePartition

private def answerSlot : Slot := ⟨.f,1089⟩
private def menu (n : Nat) : Op :=
  .menu answerSlot ((List.range n).map fun i => (⟨i,some i⟩ : Choice)).toArray

private def sceneAt (id pc : Nat) (ops : List Op) : Scene :=
  let pad := List.replicate pc (Op.go pc)
  ⟨id,#[],.flat ((pad ++ ops).map fun op => (⟨1,op⟩ : Instr)).toArray⟩

private def fixture (scenes : List Scene) (entry : Nat) : Program :=
  ⟨scenes,#[⟨1,entry,.lit 1⟩],⟨.g,0⟩,#[],#[]⟩

/-- VM mutations preserve the later menu visit but change which answer
can reach the award. Neither visit-only nor wrong-day cuts suffice. -/
private def library (pc answer : Nat) :=
  fixture [sceneAt 415 pc [menu 2,.jump 416 190],
    sceneAt 416 190 [menu 2,.test (.bin .eq (.read answerSlot) (.lit answer)) 193,
      .jump 4800 104,.returnmenu],
    sceneAt 4800 104 [.returnmenu]] 415

private def april (followAnswer : Nat) :=
  fixture [sceneAt 418 204 [menu 2,.jump 419 123],
    sceneAt 419 123 [menu 3,.test (.bin .eq (.read answerSlot) (.lit 2)) 132,
      .set ⟨.f,1110⟩ (.lit 19),.go 130,.returnmenu,.returnmenu,.returnmenu,
      .call 5418 140,.jump 5430 2670,.returnmenu],
    sceneAt 5418 140 [menu 2,.test (.bin .eq (.read answerSlot) (.lit followAnswer)) 143,
      .ret,.returnmenu],sceneAt 5430 2670 [.returnmenu]] 418

def routePartitionTests : IO Unit := do
  let accepts := fun p => RouteDeadline.check p (Solver.buildGraph p #[])
  for pc in [214,373] do
    unless accepts (library pc 0) .library && !accepts (library pc 1) .library do
      throw (IO.userError s!"Library recovery answer was not enforced at 415:{pc}")
  unless accepts (april 1) .later && !accepts (april 0) .later do
    throw (IO.userError "April recovery accepted the wrong follow-up answer")

  -- The same terminal VM state is reached by both arms. A target
  -- dependent on the previous choice must distinguish the histories.
  let p := fixture [sceneAt 1 0 [menu 2,.set answerSlot (.lit 0),.returnmenu]] 1
  let s : State := {cursor := some ⟨1,0⟩}
  let goal : Goal := #[{
    id := "award",site := {cursor := ⟨1,2⟩},
    prior := some #[{cursor := ⟨1,0⟩,action := some (.choose 0)}]}]
  let some (u,m) := withHistory p s {} [.choose 0,.advance] | throw (IO.userError "Missing left arm")
  let some (v,n) := withHistory p s {} [.choose 1,.advance] | throw (IO.userError "Missing right arm")
  unless u == v && finishes p goal (u,m) .advance {} &&
      !finishes p goal (v,n) .advance {} && !finishes p goal (u,m) (.choose 0) {} &&
      !finishes p goal (u,m) .advance s do
    throw (IO.userError "Route cone mixed histories or accepted an invalid final step")

end Clannad.Verify
