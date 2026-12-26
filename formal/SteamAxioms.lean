import Steam.Opportunities
import Steam.Diagram
import Kanon.Catalog
import Air.Catalog
import Steam.Goals
import Steam.Coverage
import Checks.AxiomAudit

run_cmd do
  let roots := [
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
    ``Steam.Guard.inventory_sound,
    ``Steam.Guard.witnessed,
    ``Steam.Guard.excluded,
    ``Steam.Event.reachable_iff,
    ``Steam.Event.vm_iff,
    ``Steam.Reduction.batch_sound,
    ``Steam.Catalog.checkReduction_sound,
    ``Steam.Catalog.batch_sound,
    ``Air.guideHandoff_sound,
    ``Air.bird_sound,
    ``Air.handoff_spec,
    ``Air.bird_guard,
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
    ``Air.Carry.admitted_iff]
  AxiomAudit.run [`Kanon, `Air, `Steam] roots
