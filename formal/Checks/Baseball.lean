import Clannad.Baseball
import Clannad.Generated.Program

namespace Checks.Baseball
open Clannad Clannad.Verify.Baseball

/-- Change one instruction while keeping the hallway and all guide bindings intact. -/
private def edit (scene pc : Nat) (op : Op) (p := Generated.program) : Program :=
  { p with sceneTable := p.sceneList.map fun sc =>
    if sc.id != scene then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})} }

def run : IO Unit := do
  unless check Generated.program do throw (IO.userError "baseball baseline failed")
  let reject := fun (test : Program → Bool) (sc pc : Nat) (op : Op) => do
    if test (edit sc pc op) then throw (IO.userError s!"baseball accepted mutation at {sc}:{pc}")
  reject invitations 428 281 (.go 298)
  reject invitations 428 455 (.set ⟨.f,846⟩ (.lit 1))
  reject game 429 296 (.set ⟨.f,849⟩ (.lit 1))
  for pc in [1431,1469,1496] do
    reject game 429 pc (.set ⟨.f,851⟩ (.bin .add (.read ⟨.f,851⟩) (.lit 2)))
  -- Move a run into the next instruction, preserving the final deficit.
  let moved := edit 429 1432 (.set ⟨.f,851⟩ (.bin .add (.read ⟨.f,851⟩) (.lit 1)))
    (edit 429 1431 (.nar none))
  if game moved then throw (IO.userError "baseball missed a relocated scoring play")
  reject game 429 1627 (.test (.bin .le (.read ⟨.f,851⟩) (.lit 0)) 1652)
  for pc in [55,56,57,58] do reject grant 9999 pc (.nar none)
  for i in [42,119] do reject writers 429 1743 (.set ⟨.g,i⟩ (.lit 1))

end Checks.Baseball
