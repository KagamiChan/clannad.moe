import Checks.Parallel
import Clannad.Generated.Program
import Clannad.Verify.Planner

namespace Clannad.Verify
open Planner

/-- Restrict one automatic ending to the first of two reachable progress
states. The same association must pass there and fail when the later
checkpoint is included, even if another witness follows it. -/
private def lateContradiction (c : Catalog) (table : Guide.Menus) (db : Corpus) (g : Export)
    (baseSuggestions : BaseSuggestions) : IO Unit := do
  let pos ← IO.ofExcept (atLine Generated.program 6803 48)
  let points := db.pool[pos]?.getD #[]
  let cleared := fun (pt : Checkpoint) => pt.path.state.regs.read ⟨.g,34⟩ != 0
  let some first := points.find? (!cleared ·) | throw (IO.userError "missing pre-clear checkpoint")
  let some later := points.find? cleared | throw (IO.userError "missing post-clear checkpoint")
  let target := "after_story_1740"
  let sites := c.goals[target]!.map fun o =>
    {o with scope := requireGuard o.scope (.read ⟨.g,34⟩,false)}
  let restricted := {c with goals := c.goals.insert target sites}
  let id := "fork/after_story_1680/after_story_1700/after_story_1860/after_story_1690/after_story_1740"
  let check := fun visits status => do
    let sample : Corpus := {pool := ({} : Std.HashMap Cursor (Array Checkpoint)).insert pos visits,
                            observations := db.observations}
    let samplePrep := Planner.prepareWithSuggestions Generated.program restricted #[] table sample baseSuggestions
    let results := Planner.evaluatePure samplePrep {g with hints := #[]} (.fork id)
    unless results.any (fun f => f.id == id && f.status == status) do
      throw (IO.userError s!"expected {status} for {id}")
  check #[first] "PASS"
  check #[first,later,first] "ERROR"

/-- Each model mutation and regenerated compiler mutant must contradict its
own executed witness, even if unrelated findings would also reject a run. -/
def plannerTests (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (g : Export) : IO Unit := do
  let forkFaultId := "fork/after_story_1680/after_story_1700/after_story_1860/after_story_1690/after_story_1760"
  let faults : Array (String × String × EvalScope) := #[
    ("fork", forkFaultId, .fork forkFaultId),
    ("polarity", "tomoyo_0900/tomoyo_0910", .observation),
    ("repeat", "repeat/tomoyo_0930", .award "tomoyo_0930"),
    ("repeat-orb", "repeat/tomoyo_0930", .award "tomoyo_0930"),
    ("scope", "pick/apr22_0610", .observation),
    ("resume", "resume/tomoyo_0330/tomoyo_0170=tomoyo_0180,tomoyo_0300=-/orbs/0/clears/-", .observation)
  ]
  IO.FS.withTempDir fun dir => do
    let mut batchArgs := #["../scripts/planner/planner-negative.ts", "--batch", "planner-graph.json"]
    for i in [:faults.size] do
      let (fault,_,_) := faults[i]!
      let file := dir / s!"candidate-{i}.json"
      batchArgs := batchArgs.push fault |>.push file.toString
    let batchTask ← IO.asTask (IO.Process.output {
      cmd := "node"
      args := batchArgs
    })
    try
      let prep ← Planner.prepare Generated.program c book table db
      let failures := (← Planner.evaluate prep g).filter (·.status != "PASS")
      unless failures.isEmpty do
        for f in failures do IO.println s!"{f.status} {f.id}: {f.message}"
        throw (IO.userError "planner baseline failed")
      -- The VM contradicts the missing first-clear effect in every case.
      -- A missing prior or fork prevents a repeat check, while a missing
      -- continuation contradicts the witnessed bypass.
      let card := "tomoyo_0930"
      let some ch := book.find? (fun ch => (ch.clearAwards.getD #[]).any (·.cardId == card))
        | throw (IO.userError s!"missing award {card}")
      let broken := {g with hints := #[], forks := {}, nodes := g.nodes.map fun n =>
        if n.id == card then {n with award := none} else n}
      let checkMissingEdge := fun target repeatStatus => do
        let partialChapter := {ch with edges := ch.edges.filter (·.to != target)}
        let sample := Planner.prepareWithSuggestions Generated.program c #[partialChapter] table
          {db with observations := #[]} prep.baseSuggestions
        let results := Planner.evaluatePure sample broken (.award card)
        unless results.any (fun f => f.id == "award/" ++ card && f.status == "ERROR") &&
            results.any (fun f => f.id == "repeat/" ++ card && f.status == repeatStatus) do
          throw (IO.userError s!"incorrect award verdicts without edge to {target}")
      let missingEdgeTargets : Array (String × String) := #[
        (card, "EVIDENCE_GAP"),
        ("tomoyo_0922", "EVIDENCE_GAP"),
        ("tomoyo_0931", "ERROR")
      ]
      let missingEdgeTasks ← missingEdgeTargets.mapM fun (target, repeatStatus) =>
        IO.asTask (checkMissingEdge target repeatStatus)
      let lateTask ← IO.asTask (lateContradiction c table db g prep.baseSuggestions)
      -- A matching After Story history cannot witness a probe that supplies
      -- zero orbs or no clears. Neither default is a wildcard.
      let some after := g.resumes.find? (·.start == "after_story_0430")
        | throw (IO.userError "missing After Story progress probe")
      let probes := #[{after with orbs := 0}, {after with clears := #[]}]
      let progressTask ← IO.asTask do
        let probePrep := Planner.prepareWithSuggestions Generated.program c #[] table
          {observations := db.observations} prep.baseSuggestions
        let progress := Planner.evaluatePure probePrep {g with resumes := probes, hints := #[]} .observation
        for probe in probes do
          unless progress.any (fun f => f.id == resumeId probe && f.status == "EVIDENCE_GAP") do
            throw (IO.userError s!"unexpected progress witness for {resumeId probe}")
      let rejectMsg := fun (candidate : Export) (id : String) (scope : EvalScope) => do
        let some f := (Planner.evaluatePure prep candidate scope).find? (fun f => f.id == id && f.status == "ERROR")
          | throw (IO.userError s!"missing planner contradiction: {id}")
        return s!"Rejected {id}: {f.message}"
      let mutate := fun (id : String) (change : Array Edge → Array Edge) =>
        {g with nodes := g.nodes.map fun n => if n.id != id then n else {n with edges := change n.edges}}
      let reversed := mutate "tomoyo_0900" fun edges => edges.map fun e =>
        {e with gates := e.gates.map fun gates => gates.map fun gate =>
          {gate with «matches» := gate.matches.map (!·)}}
      let some r := g.resumes.find? (fun r =>
        r.current == #[("apr16_0080",some "apr16_0090"),("apr22_0600",none)])
        | throw (IO.userError "missing shared-menu join probe")
      let mutations : Array (Export × String × EvalScope) := #[
        ({g with nodes := g.nodes.map fun n =>
          if n.id == "fuuko_0190" then {n with seen := none} else n}, "exit/fuuko_0190", .observation),
        (reversed, "tomoyo_0900/tomoyo_0910", .observation),
        (mutate "tomoyo_0921" (·.filter (·.to != "tomoyo_0923")), "repeat/tomoyo_0930", .award "tomoyo_0930"),
        (mutate "apr22_0610" (·.filter (·.to != "apr22_0630")), "apr22_0610/apr22_0630", .observation),
        (mutate "fuuko_0820" (·.map fun e => {e with gates := none}), "fuuko_0820/fuuko_0830", .observation),
        (mutate "after_story_1540" (·.map fun e => {e with gates := none}), "after_story_1540/after_story_1550", .observation),
        ({g with resumes := #[{r with accepted := true}]}, resumeId r, .observation)
      ]
      let mutationTasks ← mutations.mapM fun (candidate,id,scope) =>
        IO.asTask (rejectMsg candidate id scope)
      for task in missingEdgeTasks do
        IO.wait task >>= IO.ofExcept
      IO.wait lateTask >>= IO.ofExcept
      IO.wait progressTask >>= IO.ofExcept
      for task in mutationTasks do
        IO.println (← IO.wait task >>= IO.ofExcept)
      -- Negative control for blocked routeDeadlines: claiming apr15_0040 ("Ignore her") blocks Kotomi must fail.
      let falseBlockedBook := book.map fun ch =>
        if ch.sectionId != "public/apr-15" then ch else
        {ch with nodes := ch.nodes.map fun n =>
          if n.id != "apr15_0050" then n else
          {n with routeDeadlines := n.routeDeadlines.map fun dls => dls.map fun dl =>
            if dl.kind == "blocked" then
              {dl with «when» := some (.picked ⟨"public/apr-15", "apr15_0040"⟩)}
            else dl}}
      let badBlocked := Planner.deadlineFindings falseBlockedBook {} db
      unless badBlocked["deadline/apr15_0050/1:apr15_0060:kotomi"]?.any (·.status == "ERROR") do
        throw (IO.userError "false blocked deadline on apr15_0050 (when apr15_0040) was accepted")

      let result ← IO.wait batchTask >>= IO.ofExcept
      unless result.exitCode == 0 do throw (IO.userError s!"fault regeneration failed: {result.stderr}")
      let outputs ← runIndexed faults.size (Array.range faults.size) 3 fun i => do
        let (fault,id,scope) := faults[i]!
        let file := dir / s!"candidate-{i}.json"
        let candidate ← Planner.load file
        if ← file.pathExists then IO.FS.removeFile file
        let some f := (← Planner.evaluate prep candidate (scope := scope)).find? (fun f => f.id == id && f.status == "ERROR")
          | throw (IO.userError s!"missing planner contradiction: {id}")
        return s!"Regenerated {fault}: Rejected {id}: {f.message}"
      for line in outputs do IO.println line
    catch e =>
      let _ ← IO.wait batchTask
      throw e

end Clannad.Verify
