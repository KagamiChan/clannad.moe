import Clannad.SkillPanels
import Clannad.SaveFork
import Clannad.Generated.Program

namespace Clannad.Verify
open Planner Planner.Save Planner.Save.Reach

/-- The two answers have separate witnesses. Only one of them can
share a checkpoint with the unlocked continuation. -/
def savePointTests : IO Unit := do
  let dom : Domains := .ofList [("q",#["left","right"])]
  let pick := fun v => {(default : Gate) with kind := "history", key := some "q", accepts := some #[some v]}
  let unlock := {(default : Gate) with kind := "clear", flag := some 9, «matches» := some true}
  let tests : Array Test := #[⟨pick "left",1,0⟩,⟨pick "right",1,0⟩,⟨unlock,2,0⟩]
  let check : M Bool := do
    let some roots ← compile dom #[] tests | return false
    let left ← picked dom "q" "left"
    let right ← picked dom "q" "right"
    let unlocked ← both left (← guards dom #[unlock])
    let some swapped ← compile dom #[] (tests.set! 2 ⟨unlock,3,0⟩) | return false
    return exactRoot roots 4 unlocked && !exactRoot swapped 4 unlocked &&
      !exactRoot roots 1 unlocked && !exactRoot roots 0 unlocked &&
      (← both roots[2]! roots[3]!) == 0 && (← both roots[2]! roots[4]!) == unlocked &&
      unlocked != 0 && right != 0 &&
      !(← initial (← guards dom #[unlock]) #[] 0) &&
      (← initial (← guards dom #[unlock]) #[] 0 #[] true) &&
      !(← initial unlocked #[] 0 #[] true) &&
      (← compile dom #["q"] tests).isNone &&
      (← compile dom #[] (tests.set! 0 ⟨pick "left",2,0⟩)).isNone
  unless Id.run (check.run' {}) do throw (IO.userError "invalid save continuation intersection")
  let start : Frame := {current := .ofList [("q","left")]}
  unless evaluate tests start == #[false,true,true,false,false] &&
      evaluate tests {start with regs := Store.write [] ⟨.g,9⟩ 1} == #[false,true,true,false,true] do
    throw (IO.userError "save recovery ignored the checkpoint store")
  let unknown := evaluate tests start (·.kind == "history")
  unless unknown == #[false,true,false,false,false] do
    throw (IO.userError "unknown history accepted a single winning child")
  let retry : Frame := {current := start.current.insert "q" "right"}
  unless evaluate tests retry == #[false,true,false,true,false] &&
      !timing {(default : Planner.Node) with pick := some ("q","right")} tests &&
      !timing {(default : Planner.Node) with id := "q", seen := some true} tests do
    throw (IO.userError "mixed checkpoint visits or admitted a self-writing menu")
  let clear : Test := ⟨{unlock with flag := some 4},0,1⟩
  unless Twins.binding #[clear] 2 .orb && !Twins.binding #[clear] 1 .orb &&
      !Twins.binding #[{clear with yes := 1}] 2 .orb do
    throw (IO.userError "displayed an orb on a repeat clear")
  -- The May 4 edit needs both the earlier fork and the unclaimed orb.
  -- Neither projection alone may serve as its complete preimage.
  let derivatives : M Bool := do
    let fork ← picked dom "q" "left"
    let fresh ← guards dom #[{clear.gate with «matches» := some false}]
    let prior ← both fork fresh
    let edit := Twins.boundRoot .orb ⟨3504,64⟩ 1 prior
    let free := Twins.boundRoot .ryou ⟨3504,64⟩ 1 fork
    return edit prior && !edit fresh && !edit fork && free 0 && !free fork
  unless Id.run (derivatives.run' {}) do
    throw (IO.userError "accepted a losing free answer or lost rewind history/progress")
  -- Make an omitted register decide whether the suffix returns to title.
  let p := Generated.program
  let broken := {p with sceneTable := p.sceneList.map fun sc =>
    if sc.id == 3505 then
      let code := sc.code
      let op := Op.test (.read ⟨.f,17⟩) 607
      {sc with stream := .flat (code.set! 455 {code[455]! with op})}
    else sc}
  unless Twins.check p && !Twins.certify broken .ryou do
    throw (IO.userError "a hidden branch invalidated the checkpoint quotient")

  let changePanel := fun (pc : Nat) (op : Op) =>
    {p with sceneTable := p.sceneList.map fun sc =>
      if sc.id == 1003 then
        let code := sc.code
        {sc with stream := .flat (code.set! pc {code[pc]! with op})}
      else sc}
  -- Return option 1 to the menu instead of joining the caller.
  unless SkillPanels.April23.verifyExits p &&
      !SkillPanels.April23.verifyExits (changePanel 164 (.go 31)) do
    throw (IO.userError "April 23 exit certificate missed a forced retry")
  -- The MAX retry still loops, but no longer preserves the skill level.
  let preserves := fun prog => MenuPath.check prog SkillPanels.April23.header (some 0)
    SkillPanels.April23.maxRegs SkillPanels.April23.retry
  unless preserves p && !preserves (changePanel 34 (.set ⟨.f,100⟩ (.lit 1))) do
    throw (IO.userError "April 23 retry certificate missed a lost MAX level")

end Clannad.Verify
