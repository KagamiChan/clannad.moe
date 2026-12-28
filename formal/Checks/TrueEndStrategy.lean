import Clannad.TrueEndStrategy

namespace Clannad.Verify
open Generated TrueEndStrategy

/-- Mutate only the VM, leaving the selected script and its obligations intact.
Check the affected leg directly so unrelated global audits cannot mask a miss. -/
def trueEndStrategyTests : IO Unit := do
  unless TrueEndStrategy.check program do
    throw (IO.userError "rejected the Steam title strategy")
  let reject := fun (k : Nat) (count : Int) (scene pc : Nat) (op : Op) => do
    let changed := program.sceneList.map fun sc =>
      if sc.id == scene then {sc with stream := .flat (sc.code.set! pc ⟨0,op⟩)} else sc
    if certify {program with sceneTable := changed} k count then
      throw (IO.userError s!"strategy accepted a broken G{k} run at {scene}:{pc}")
  reject 55 0 6514 355 (.set (g 55) (.lit 0))
  reject 32 8 6729 113 (.event .epilogue)
  reject 7 0 6800 4326 (.test (.bin .lt (.read (g 0)) (.lit 13)) 4350)
  reject 33 9 6802 2589 (.event .epilogue)
  reject 10 12 6802 2643 (.event .epilogue)
  reject 43 0 6801 2105 (.jump 6802 0)
  reject 34 0 6803 31 (.go 32)
  reject 45 0 6803 375 (.event .epilogue)

end Clannad.Verify
