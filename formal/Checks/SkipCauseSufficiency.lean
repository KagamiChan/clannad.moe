import Clannad.Generated.Program
import Clannad.SkipCauseSufficiency

namespace Clannad.Verify
open Generated Guide

/-- Isolate separation from structural validation, coverage and replay.
No later branch is assumed. The graph includes both sides of each mutation. -/
def skipCauseSufficiencyTests (c : Catalog) (cs : SkipCauses) : IO Unit := do
  let g := Solver.buildGraph program #[]
  let accepts := fun (menu : String) (data : SkipCauses) =>
    (SkipCauseSufficiency.spec program c data menu #[] false false).any (SkipBypass.check program g)
  -- Taking 0120 permits 0260. Substituting it for the upstream 0130
  -- leaves the direct bypass 0250 untouched.
  let upstream := cs.causes["apr15_0140"]!
  let wrong := {upstream with explicitBypasses := some #[⟨"apr15_0110","apr15_0120",none⟩]}
  unless accepts "apr15_0260" cs &&
      !accepts "apr15_0260" ⟨cs.causes.insert "apr15_0140" wrong⟩ do
    throw (IO.userError "flattened bypass failed to distinguish opposite choices")
  -- Both 0310 and 0320 can reach 0550. Missing only one answer
  -- cannot justify a skip even though missing all three entrances can.
  let cause := cs.causes["apr18_0550"]!
  let partialCause := {cause with entrances := cause.entrances.filter (·.ref.nodeId != "apr18_0320")}
  unless accepts "apr18_0550" cs &&
      !accepts "apr18_0550" ⟨cs.causes.insert "apr18_0550" partialCause⟩ do
    throw (IO.userError "incomplete entrance conjunction did not fail separation")

end Clannad.Verify
