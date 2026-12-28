import Clannad.SchoolGraduation
import Clannad.Generated.Program

namespace Clannad.Verify
open Generated

private def change (scene pc : Nat) (op : Op) : Program :=
  {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == scene then
      let code := sc.code
      {sc with stream := .flat (code.set! pc {code[pc]! with op})}
    else sc}

def schoolGraduationTests : IO Unit := do
  unless SchoolGraduation.frame program && SchoolArchive.audit program do
    throw (IO.userError "rejected the original school transfer or story frame")
  if SchoolArchive.audit (change 6800 7 (.set ⟨.f,14⟩ (.read ⟨.g,58⟩))) then
    throw (IO.userError "accepted a swapped twins source")
  if SchoolArchive.audit (change 6514 350 (.go 351)) then
    throw (IO.userError "accepted a forced overwrite after refusal")
  if SchoolGraduation.frame (change 6800 7368 (.set ⟨.f,14⟩ (.lit 0))) then
    throw (IO.userError "accepted a pre-ceremony twins clobber")
  if SchoolGraduation.frame (change 7100 1350 (.nar none)) then
    throw (IO.userError "accepted a missing story invitation")
  if SchoolArchive.audit (change 6800 4362 (.call 7100 0)) then
    throw (IO.userError "accepted a story entry into the school-only helper")
  let bad := change 6426 493 (.go 681)
  if SchoolGraduation.factors bad (Solver.buildGraph bad #[]) then
    throw (IO.userError "accepted an inconsistent April 26 projection")

end Clannad.Verify
