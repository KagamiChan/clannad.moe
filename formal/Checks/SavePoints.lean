import Clannad.SavePoints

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

end Clannad.Verify
