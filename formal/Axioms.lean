import Clannad.TitleQuotient
import Clannad.AutoDag
import Clannad.CounterLoop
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

open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[``propext, ``Quot.sound, ``Classical.choice]

private def auditedPrefixes : List Name :=
  [`Clannad, `Kanon, `Air, `Steam]

private def isAuditedModule (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some modIdx =>
    let modName := env.header.moduleNames[modIdx.toNat]!
    auditedPrefixes.any (·.isPrefixOf modName)
  | none => false

private def auditEnv (roots : List Name) (includeTheorem : Environment → Name → Bool)
    (allowed : Array Name := allowedAxioms) : CommandElabM (Nat × Nat) := do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let checkTarget (state : CollectAxioms.State) (name : Name) :
      CommandElabM CollectAxioms.State := do
    let (_, state) := ((CollectAxioms.collect name).run env).run state
    unless state.axioms.all allowed.contains do
      throwError "{name}: forbidden axiom in {← collectAxioms name}"
    return state
  for root in roots do
    let some _ := env.find? root | throwError "missing audited root {root}"
    state ← checkTarget state root
  let mut audited := 0
  for (name, info) in env.constants.toList do
    if info.isTheorem && includeTheorem env name then
      state ← checkTarget state name
      audited := audited + 1
  return (roots.length, audited)

private def expectAuditError (label : String) (action : CommandElabM (Nat × Nat))
    (expectedSubstrings : List String) : CommandElabM Unit := do
  try
    let _ ← action
  catch e =>
    let msg : String ← e.toMessageData.toString
    for needle in expectedSubstrings do
      unless (msg.splitOn needle).length > 1 do
        throwError "regression test '{label}' failed with unexpected error: {msg} (missing '{needle}')"
    return
  throwError "regression test '{label}' unexpectedly succeeded"

private def runNegativeTests : CommandElabM Unit := withoutModifyingEnv do
  let trueType := mkConst ``True
  let trueIntro := mkConst ``True.intro
  let sorryTerm := mkApp2 (mkConst ``sorryAx [Level.zero]) trueType (mkConst ``Bool.false)
  let pairLeft (a b : Expr) : Expr :=
    mkApp3 (mkConst ``And.left) trueType trueType
      (mkApp4 (mkConst ``And.intro) trueType trueType a b)
  let cleanHelperName := `AxiomsRegression.cleanHelper
  let cleanRootName := `AxiomsRegression.cleanRoot
  let sorryLeafName := `AxiomsRegression.sorryLeaf
  let sorryThmName := `AxiomsRegression.sorryTheorem
  let customAxName := `AxiomsRegression.customAx
  let customLeafName := `AxiomsRegression.customLeaf
  let customThmName := `AxiomsRegression.customTheorem
  let decls : List Declaration := [
    .defnDecl {
      name := cleanHelperName, levelParams := [], type := trueType, value := trueIntro,
      hints := .abbrev, safety := .safe
    },
    .thmDecl {
      name := cleanRootName, levelParams := [], type := trueType, value := mkConst cleanHelperName
    },
    .defnDecl {
      name := sorryLeafName, levelParams := [], type := trueType, value := sorryTerm,
      hints := .abbrev, safety := .safe
    },
    .thmDecl {
      name := sorryThmName, levelParams := [], type := trueType,
      value := pairLeft (mkConst sorryLeafName) (mkConst cleanHelperName)
    },
    .axiomDecl {
      name := customAxName, levelParams := [], type := trueType, isUnsafe := false
    },
    .defnDecl {
      name := customLeafName, levelParams := [], type := trueType, value := mkConst customAxName,
      hints := .abbrev, safety := .safe
    },
    .thmDecl {
      name := customThmName, levelParams := [], type := trueType,
      value := pairLeft (mkConst customLeafName) (mkConst cleanHelperName)
    }
  ]
  let mut env ← getEnv
  for decl in decls do
    match env.addDecl (← getOptions) decl with
    | .ok next => env := next
    | .error err => throwError "failed to build regression fixture: {err.toMessageData (← getOptions)}"
  setEnv env
  expectAuditError "transitive sorryAx in namespace theorem"
    (auditEnv [cleanRootName] (fun _ n => n == sorryThmName))
    [sorryThmName.toString, "sorryAx"]
  expectAuditError "transitive custom axiom in namespace theorem"
    (auditEnv [cleanRootName] (fun _ n => n == customThmName))
    [customThmName.toString, customAxName.toString]
  expectAuditError "transitive sorryAx in audited root"
    (auditEnv [cleanRootName, sorryThmName] (fun _ _ => false))
    [sorryThmName.toString, "sorryAx"]
  expectAuditError "missing audited root"
    (auditEnv [`AxiomsRegression.missingRoot] (fun _ _ => false))
    ["missing audited root", "AxiomsRegression.missingRoot"]

run_cmd do
  let roots := [
    ``Clannad.TitleGuards.Diagram.joint_eval_iff,
    ``Clannad.TitleGuards.Steam.title_guard_quotient,
    ``Clannad.AutoDag.automatic_total_or_stuck,
    ``Clannad.AutoDag.interrupt_exit,
    ``Clannad.KleeneLoop.first_return_decomposition,
    ``Clannad.KleeneLoop.Scene1003.reduced_paths,
    ``Clannad.KleeneLoop.Scene1003.can_repeat,
    ``Clannad.KleeneLoop.Scene1503.collapse,
    ``Clannad.KleeneLoop.Scene1503.repeatable,
    ``Clannad.Verify.checkFormulaWitness_sound,
    ``Clannad.Verify.checkSkippedOnlyWitness_sound,
    ``Clannad.Verify.checkSkipBypassWitness_sound,
    ``Clannad.Verify.checkSkipEntranceWitness_sound,
    ``Clannad.replayVisits_sound,
    ``Steam.Diagram.check_sound,
    ``Steam.Opportunities.certified_iff,
    ``Steam.Required.greatest_fixed_point,
    ``Steam.Required.meet_paths,
    ``Steam.Required.batch_sound,
    ``Steam.checkPlanWith_requirements,
    ``Steam.checkPlan_shortest,
    ``Steam.Required.disconnects_sound,
    ``Steam.Required.check_sound,
    ``Steam.Required.optional_sound,
    ``Steam.Reduction.check_sound,
    ``Steam.Reduction.batch_sound,
    ``Steam.Reduction.required_sound,
    ``Steam.Reduction.optional_sound,
    ``Steam.Catalog.checkReduction_sound,
    ``Steam.Catalog.batch_sound,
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
    ``Clannad.ArmExclusion.dispatch_decreases,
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
    ``Clannad.Verify.checkOptionGroup_sound,
    ``Clannad.Verify.EventNecessity.eval_sound,
    ``Clannad.Verify.siblingSkipCheck_sound,
    ``Clannad.Farkas.refute,
    ``Clannad.Ending.models_iff,
    ``Clannad.Ending.exclusive_monologues,
    ``Clannad.Ending.all_presentations,
    ``Clannad.Ending.every_presentation_reachable,
    ``Clannad.Ending.afterStory_reached,
    ``Clannad.Mutation.blocked_afterStory,
    ``Clannad.GlobalInvariants.checkMonotone_sound,
    ``Clannad.GlobalInvariants.progress_monotone,
    ``Clannad.GlobalInvariants.progress_binary,
    ``Clannad.GlobalInvariants.checkAchievements_sound,
    ``Clannad.GlobalInvariants.achievements_bounds,
    ``Clannad.GlobalInvariants.achievements_conservation,
    ``Clannad.GlobalInvariants.checkLightOrbs_sound,
    ``Clannad.GlobalInvariants.lightOrbs_bounds,
    ``Clannad.GlobalInvariants.lightOrbs_conservation,
    ``Clannad.GlobalInvariants.thirteen_orbs_permanent_gen,
    ``Clannad.GlobalInvariants.thirteen_orbs_permanent,
    ``Clannad.GlobalInvariants.checkEndings_sound,
    ``Clannad.GlobalInvariants.allLights_requires_13_orbs,
    ``Clannad.GlobalInvariants.trueEnd_scene_requires_13_orbs,
    ``Clannad.GlobalInvariants.trueEnd_requires_13_orbs,
    ``Clannad.GlobalInvariants.trueEnd_flag_requires_clear,
    ``Clannad.GlobalInvariants.titleMode_prerequisites,
    ``Clannad.GlobalInvariants.LinearRow.conserve,
    ``Clannad.EntryBound.route_bound,
    ``Clannad.EntryBound.afterStory_entries,
    ``Clannad.EntryBound.trueEnd_title_entries,
    ``Clannad.EntryBound.afterStory_minimum,
    ``Clannad.EntryBound.trueEnd_title_minimum,
    ``Clannad.Verify.checkPersistentSpan_sound,
    ``Clannad.Verify.checkOrderedRunFrom_sound,
    ``Clannad.Verify.checkPersistent_sound]
  let (rootCount, audited) ← auditEnv roots isAuditedModule
  runNegativeTests
  logInfo m!"Audited {rootCount} roots and {audited} game and verification theorems."
