import Clannad.BigStep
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
import Clannad.Verify.Diagnose
import Clannad.Verify.Progress
import Clannad.Verify.ChoiceImpact
import Checks.AxiomAudit

run_cmd do
  let roots := [
    ``Clannad.BigStep.run_sound,
    ``Clannad.AutoDag.automatic_total_or_stuck,
    ``Clannad.KleeneLoop.first_return_decomposition,
    ``Clannad.KleeneLoop.Scene1003.reduced_paths,
    ``Clannad.KleeneLoop.Scene1003.can_repeat,
    ``Clannad.KleeneLoop.Scene1503.collapse,
    ``Clannad.KleeneLoop.Scene1503.repeatable,
    ``Clannad.Verify.checkFormulaObservation_sound,
    ``Clannad.Verify.refuteFormula_no_state,
    ``Clannad.Verify.refuteFormula_sound,
    ``Clannad.Verify.Progress.refutes_sound,
    ``Clannad.Verify.Planner.checkAfterGates_iff,
    ``Clannad.Verify.Planner.schoolGates_all,
    ``Clannad.Verify.ChoiceImpact.excludesEffect_sound,
    ``Clannad.Verify.refuteContributions_sound,
    ``Clannad.Verify.refuteEndingExclusion_sound,
    ``Clannad.Verify.refuteSavedChoice_sound,
    ``Clannad.Verify.refuteReachableFormula_sound,
    ``Clannad.Verify.refuteSkippedOnly_sound,
    ``Clannad.Verify.checkSkippedOnlyWitness_sound,
    ``Clannad.Verify.checkSkipBypassWitness_sound,
    ``Clannad.Verify.checkSkipEntranceWitness_sound,
    ``Steam.Diagram.check_sound,
    ``Steam.Opportunities.certified_iff,
    ``Steam.Required.greatest_fixed_point,
    ``Steam.Required.meet_paths,
    ``Steam.Required.batch_sound,
    ``Steam.checkPlanWith_requirements,
    ``Steam.checkPlan_shortest,
    ``Steam.Reduction.Formula.guarded_write,
    ``Steam.Reduction.Formula.support_write,
    ``Steam.Reduction.Formula.project_eval,
    ``Steam.Reduction.check_sound,
    ``Steam.Reduction.batch_sound,
    ``Steam.Catalog.checkReduction_sound,
    ``Steam.Catalog.batch_sound,
    ``Air.guideHandoff_sound,
    ``Air.bird_sound,
    ``Air.bird_completion,
    ``Air.chain_sound,
    ``Steam.checkTerminals_sound,
    ``Kanon.score15,
    ``Kanon.score19,
    ``Kanon.january18,
    ``Kanon.clearHistories,
    ``Kanon.delayedChoice,
    ``Kanon.clearPersistence,
    ``Air.Carry.projected,
    ``Air.Carry.detour_iff,
    ``Air.Carry.admitted_iff,
    ``Clannad.replay_sound,
    ``Clannad.replayTrace_sound,
    ``Clannad.checkCertificate_sound,
    ``Clannad.checkMapped_sound,
    ``Clannad.checkFork_sound,
    ``Clannad.ArmExclusion.excludes_sound,
    ``Clannad.ReadFlow.check_sound,
    ``Clannad.checkDirect_sound,
    ``Clannad.Ending.checkEndingCard_sound,
    ``Clannad.Verify.carryCheck_sound,
    ``Clannad.Verify.TrackedHistory.run_sound,
    ``Clannad.Verify.GuardHistory.run_sound,
    ``Clannad.Verify.checkChoiceGuardHistory_sound,
    ``Clannad.Verify.savedVisit_sound,
    ``Clannad.Verify.siblingChoiceCheck_sound,
    ``Clannad.Verify.checkBadgeEnter_sound,
    ``Clannad.Verify.checkBadgeExit_sound,
    ``Clannad.Verify.checkOptionGroup_sound,
    ``Clannad.Verify.siblingSkipCheck_sound,
    ``Clannad.Farkas.refute,
    ``Clannad.Ending.models_iff,
    ``Clannad.Ending.exclusive_monologues,
    ``Clannad.Ending.distinct_templates,
    ``Clannad.Ending.all_presentations,
    ``Clannad.Ending.every_presentation_reachable,
    ``Clannad.Ending.afterStory_reached,
    ``Clannad.Mutation.blocked_afterStory,
    ``Clannad.GlobalInvariants.progress_monotone,
    ``Clannad.GlobalInvariants.progress_binary,
    ``Clannad.GlobalInvariants.achievements_bounds,
    ``Clannad.GlobalInvariants.achievements_conservation,
    ``Clannad.GlobalInvariants.lightOrbs_bounds,
    ``Clannad.GlobalInvariants.lightOrbs_conservation,
    ``Clannad.GlobalInvariants.thirteen_orbs_permanent,
    ``Clannad.GlobalInvariants.allLights_requires_13_orbs,
    ``Clannad.GlobalInvariants.trueEnd_scene_requires_13_orbs,
    ``Clannad.GlobalInvariants.trueEnd_requires_13_orbs,
    ``Clannad.GlobalInvariants.trueEnd_flag_requires_clear,
    ``Clannad.GlobalInvariants.titleMode_prerequisites,
    ``Clannad.EntryBound.route_bound,
    ``Clannad.EntryBound.afterStory_minimum,
    ``Clannad.EntryBound.trueEnd_title_minimum,
    ``Clannad.Verify.checkPersistent_sound]
  AxiomAudit.run [`Clannad, `Kanon, `Air, `Steam] roots
