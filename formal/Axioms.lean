import Steam.Opportunities
import Steam.Diagram
import Clannad
import Clannad.Report
import Clannad.Certificate
import Clannad.AfterStory
import Kanon.Catalog
import Air.Catalog
import Steam.Goals
import Steam.Coverage
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let roots := [
    ``Clannad.Verify.checkFormulaWitness_sound,
    ``Clannad.replayVisits_sound,
    ``Steam.Diagram.check_sound,
    ``Steam.Opportunities.certified_iff,
    ``Steam.checkPlan_shortest,
    ``Steam.Required.check_sound,
    ``Steam.Required.optional_sound,
    ``Steam.Reduction.check_sound,
    ``Steam.Reduction.required_sound,
    ``Steam.Reduction.optional_sound,
    ``Steam.Catalog.checkReduction_sound,
    ``Steam.Catalog.required_sound,
    ``Steam.Catalog.optional_sound,
    ``Air.guideHandoff_sound,
    ``Air.handoff_spec,
    ``Air.bird_sound,
    ``Air.bird_completion,
    ``Air.chain_sound,
    ``Steam.Reduction.atExit_spec,
    ``Steam.checkTerminal_sound,
    ``Steam.checkTerminals_sound,
    ``Kanon.scoreEdges_sound,
    ``Kanon.scorePost_spec,
    ``Kanon.score15,
    ``Kanon.score19,
    ``Kanon.january18,
    ``Kanon.clearHistories,
    ``Kanon.delayedChoice,
    ``Kanon.clearPersistence,
    ``Air.Carry.projected,
    ``Air.Carry.restored,
    ``Air.Carry.detour_iff,
    ``Air.Carry.admitted_iff,
    ``Clannad.checkWitness_sound,
    ``Clannad.replay_sound,
    ``Clannad.replayTrace_sound,
    ``Clannad.checkCertificate_sound,
    ``Clannad.checkMapped_sound,
    ``Clannad.checkFork_sound,
    ``Clannad.ArmExclusion.excludes_sound,
    ``Clannad.ReadFlow.check_sound,
    ``Clannad.checkDirect_sound,
    ``Clannad.Ending.checkEndingCard_sound,
    ``Clannad.Verify.checkRun_sound,
    ``Clannad.Verify.carryCheck_sound,
    ``Clannad.Verify.TrackedHistory.run_sound,
    ``Clannad.Verify.guardFrame_sound,
    ``Clannad.Verify.GuardHistory.run_sound,
    ``Clannad.Verify.checkChoiceGuardHistory_sound,
    ``Clannad.Verify.savedVisit_sound,
    ``Clannad.Verify.siblingChoiceCheck_sound,
    ``Clannad.Verify.checkBadgeEnter_sound,
    ``Clannad.Verify.checkBadgeExit_sound,
    ``Clannad.Verify.siblingSkipCheck_sound,
    ``Clannad.Ending.all_presentations,
    ``Clannad.Ending.every_presentation_reachable,
    ``Clannad.Ending.afterStory_reached,
    ``Clannad.Mutation.blocked_afterStory]
  for root in roots do
    let some _ := env.find? root | throwError "missing audited root {root}"
    logInfo m!"{root}: axioms {← collectAxioms root}"
  let allowed := #[``propext, ``Quot.sound, ``Classical.choice]
  let mut audited := 0
  for (name, info) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[modIdx.toNat]!
    unless [`Clannad, `Kanon, `Air, `Steam].any (·.isPrefixOf modName) do continue
    if info.isTheorem then
      let deps ← collectAxioms name
      unless deps.all allowed.contains do throwError "{name}: forbidden axiom in {deps}"
      audited := audited + 1
  logInfo m!"Audited {audited} game and verification theorems."
