import Clannad.SaveCompleteness
import Clannad.Generated.Program

namespace Clannad.Verify
open Generated SaveCompleteness

private def replaceOp (scene pc : Nat) (op : Op) : Program :=
  {program with sceneTable := program.sceneList.map fun sc =>
    if sc.id == scene then
      let code := sc.code
      {sc with stream := .flat (code.set! pc {code[pc]! with op})}
    else sc}

def saveCompletenessTests (d : Guide.SaveData) : IO Unit := do
  unless partition program d && school d.bindings.school do
    throw (IO.userError "rejected the Steam save partition or decoder")
  let b := d.bindings
  let omitted := {b with targets := b.targets.filter (·.id != "gunfight_0760")}
  if partition program {d with bindings := omitted} then
    throw (IO.userError "accepted a missing shared Steam target")
  let redirect := {b with steamState := {b.steamState with ending := 45, finalFlag := 44}}
  if partition program {d with bindings := redirect} then
    throw (IO.userError "confused True End outcomes with the same register set")
  let leak := Op.set ⟨.f,29⟩ (.bin .add (.lit 1) (.read ⟨.g,41⟩))
  if partition (replaceOp 6800 14 leak) d then
    throw (IO.userError "accepted a nested read from an output register")
  if partition (replaceOp 6900 913 (.set ⟨.g,1⟩ (.lit 1))) d then
    throw (IO.userError "accepted a progress write on the narration branch")
  if partition (replaceOp 6502 484 (.go 488)) d then
    throw (IO.userError "accepted a movie branch bypassing the join")
  let missing := replaceOp 6426 701 (.nar none)
  if SchoolGraduation.factors missing (Solver.buildGraph missing #[]) then
    throw (IO.userError "accepted a Mei visit without either recorded decision")
  let badEntry := {program.entries[0]! with guard := .read ⟨.g,21⟩}
  if partition {program with entries := program.entries.set! 0 badEntry} d then
    throw (IO.userError "accepted a presentation-dependent title entry")
  let mutate := fun (id : String) (edit : Guide.SchoolRecord → Guide.SchoolRecord) => {b.school with records := b.school.records.map fun r =>
    if r.question == id then (edit r) else r}
  if school (mutate "nagisa_0110" fun r => {r with answers := r.answers.reverse}) then
    throw (IO.userError "accepted a fallback shadowing the positive Mei answer")
  if school (mutate "nagisa_1280" fun r =>
      {r with answers := r.answers.map fun a => {a with require := none}}) then
    throw (IO.userError "accepted overlapping Kouko sources")

end Clannad.Verify
