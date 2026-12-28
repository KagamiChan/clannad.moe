import Clannad.Generated.Program
import Clannad.YukineCast

namespace Checks.YukineCast
open Clannad Clannad.YukineCast

private def edit (scene pc : Nat) (op : Op) : Program :=
  { Generated.program with sceneTable := Generated.program.sceneList.map fun sc =>
    if sc.id != scene then sc else
      {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})} }

def run : IO Unit := do
  unless writers Generated.program &&
      check Generated.program (spellRules ++ storageRules ++ girlfriendRules) do
    throw (IO.userError "Yukine priority baseline failed")
  let reject := fun rules sc pc op => do
    if check (edit sc pc op) rules then
      throw (IO.userError s!"Yukine priority accepted mutation at {sc}:{pc}")
  -- Let a refusal cast the spell, skip the independent Fuko encounter,
  -- drop Misae, or award Nagisa priority only when both are eligible.
  reject spellRules 5423 143 (.go 144)
  reject spellRules 5423 157 (.go 184)
  reject spellRules 5423 249 (.go 272)
  reject spellRules 5423 188 (.test (.bin .and (.bin .eq (.read ⟨.f,2⟩) (.lit 0))
    (.bin .and (.read ⟨.f,209⟩) (.bin .eq (.read ⟨.f,214⟩) (.lit 0)))) 210)
  -- Bypass the next question on refusal, ignore the spell, or lose the
  -- final substitution after declining all four nominations.
  reject storageRules 5424 462 (.go 491)
  reject storageRules 5424 494 (.go 499)
  reject storageRules 5424 968 (.go 969)
  -- Confuse an empty initial list with exhaustion, accept an ineligible
  -- twin, skip Tomoyo after refusal, or record the wrong actual partner.
  reject girlfriendRules 7400 220 (.go 604)
  reject girlfriendRules 7400 125 (.go 126)
  reject girlfriendRules 7400 355 (.go 459)
  reject girlfriendRules 7400 571 (.set ⟨.f,620⟩ (.lit 4))
  if writers (edit 423 258 (.set ⟨.f,507⟩ (.lit 1))) then
    throw (IO.userError "accepted spurious recovery after returning from the spell")

end Checks.YukineCast
