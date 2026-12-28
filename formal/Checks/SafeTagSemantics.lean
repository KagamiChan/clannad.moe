import Clannad.SafeTagSemantics
import Clannad.Verify.Planner

namespace Clannad.Verify

open SafeTag

def safeTagTests (table : Guide.Menus) : IO Unit := do
  let shared := fun (v : Int) => ({
    cursor := ⟨429,1651⟩,
    scope := some (.bin .eq (.read ⟨.f,851⟩) (.lit v),true)} : Observation)
  let family := fun v => [("one",shared 1),("two",shared v)]
  unless partition (family 2) && !partition (family 1) &&
      decode (family 2) {cursor := some ⟨429,1651⟩, regs := [(⟨.f,851⟩,2)]} .advance == some "two" &&
      decode (family 2) {cursor := some ⟨429,1651⟩, regs := [(⟨.f,851⟩,2)]} .interrupt == none do
    throw (IO.userError "ending partition accepted an overlap or an interrupted observation")
  let debit : Observation := {cursor := ⟨6429,151⟩}
  let some tag := label debit | throw (IO.userError "missing wish tag")
  let gate : Planner.EndingSummaryGate := {kind := "orbs", minimum := some 1, «matches» := some true}
  let wish := fun ids => ({
    id := "wish", sectionId := "route", endingKind := "wish",
    gates := #[gate,{kind := "choice",menuId := some "nagisa_0110",choiceIds := some ids}],
    conditionCards := #[], awards := #[]} : Planner.EndingSummary)
  unless Planner.tagAgrees table (wish #[none,some "nagisa_0130"]) tag &&
      !Planner.tagAgrees table (wish #[some "nagisa_0130"]) tag &&
      !Planner.tagAgrees table (wish #[some "nagisa_0120"]) tag do
    throw (IO.userError "wish lost its bypass or accepted the opposite companion answer")
  let some full := label {cursor := ⟨6803,0⟩} | throw (IO.userError "missing full-balance tag")
  let agrees := fun g => Planner.tagAgrees table {(wish #[]) with gates := #[g]} full
  let eq : Planner.EndingSummaryGate := {kind := "orbs", exact := some 13, «matches» := some true}
  unless agrees eq && !agrees {eq with exact := some 12} && !agrees {eq with «matches» := some false} &&
      !agrees {gate with minimum := some 13} do
    throw (IO.userError "full-balance qualifier accepted a shifted, reversed or weak bound")

end Clannad.Verify
