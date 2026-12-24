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
        ({g with resumes := #[{r with accepted := true}]}, resumeId r, .observation),
        ({g with endingSummaries := g.endingSummaries.filter (·.id != "after_story_0590")},
          "endingSummary/after_story_0590", .endingSummary),
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "fujibayashi_0680" then {s with endingKind := "bad"} else s},
          "endingSummary/fujibayashi_0680", .endingSummary),
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_0590" then {s with awards := s.awards.map fun a => {a with flag := a.flag + 1}} else s},
          "endingSummary/after_story_0590", .endingSummary),
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "nagisa_2010" then {s with awards := #[]} else s},
          "endingSummary/nagisa_2010", .endingSummary),
        -- Reject fake choice gate using existing nodes not on paths to target
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "kappei_0270" then
            {s with gates := s.gates.push {kind := "choice", menuId := some "kappei_0180", choiceIds := some #[some "kappei_0190"]}}
          else s},
          "endingSummary/kappei_0270", .endingSummary),
        -- Reject non-global boundary orbs gate on Ushio Ending (replay path has 13 orbs)
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_1860" then
            {s with gates := s.gates.push {kind := "orbs", exact := some 13, «matches» := some false}}
          else s},
          "endingSummary/after_story_1860", .endingSummary),
        -- Reject incomplete clearTargets on shared clear flag 2
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "nagisa_1330" then
            {s with gates := s.gates.map fun gt =>
              if gt.kind == "clear" && gt.flag == some 2 then {gt with targetIds := some #["fuuko_1700"]} else gt}
          else s},
          "endingSummary/nagisa_1330", .endingSummary),
        -- Reject conditionCard that exists in the same section but is not on any path to target
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "kotomi_0890" then
            {s with conditionCards := s.conditionCards.push {cardId := "kotomi_0650", branchId := "kotomi_0660"}}
          else s},
          "endingSummary/kotomi_0890", .endingSummary),
        -- Reject inverted conditionCard polarity on Kotomi Bad Ending 4 (Yes branch 0670 instead of No branch 0660)
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "kotomi_0920" then
            {s with conditionCards := s.conditionCards.map fun cc =>
              if cc.cardId == "kotomi_0650" then {cc with branchId := "kotomi_0670"} else cc}
          else s},
          "endingSummary/kotomi_0920", .endingSummary),
        -- Reject ambiguous conditionCard polarity on Ushio Ending (both Yes 1630 and No 1640 reach after_story_1860)
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_1860" then
            {s with conditionCards := s.conditionCards.push {cardId := "after_story_1620", branchId := "after_story_1640"}}
          else s},
          "endingSummary/after_story_1860", .endingSummary),
        -- Reject replay-only choice gate presented as unconditional on Ushio Ending
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_1860" then
            {s with gates := s.gates.push {kind := "choice", menuId := some "after_story_1680", choiceIds := some #[some "after_story_1700"]}}
          else s},
          "endingSummary/after_story_1860", .endingSummary),
        -- Reject replay-only choice gate presented as unconditional on True Ending
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_1740" then
            {s with gates := s.gates.push {kind := "choice", menuId := some "after_story_1680", choiceIds := some #[some "after_story_1690"]}}
          else s},
          "endingSummary/after_story_1740", .endingSummary),
        -- Reject incomplete alternatives that omit a reachable ending path on Ushio Ending
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_1860" then
            {s with alternatives := some #[#[{kind := "choice", menuId := some "after_story_1680", choiceIds := some #[some "after_story_1700"]}],
              #[{kind := "choice", menuId := some "after_story_1800", choiceIds := some #[some "after_story_1810"]}]]}
          else s},
          "endingSummary/after_story_1860", .endingSummary),
        -- Reject conditional orb award (Fuko's orb) falsely marked unconditional on Ushio Ending
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "after_story_1860" then
            {s with awards := s.awards.map fun a =>
              if a.cardId == "after_story_1830" then {a with conditional := none, firstClearOnly := some true} else a}
          else s},
          "endingSummary/after_story_1860", .endingSummary),
        -- Reject conditional orb award (Misae's orb) falsely marked unconditional on Tomoyo Good Ending
        ({g with endingSummaries := g.endingSummaries.map fun s =>
          if s.id == "tomoyo_0950" then
            {s with awards := s.awards.map fun a =>
              if a.cardId == "tomoyo_0930" then {a with conditional := none, firstClearOnly := some true} else a}
          else s},
          "endingSummary/tomoyo_0950", .endingSummary)
      ]
      let mutationTasks ← mutations.mapM fun (candidate,id,scope) =>
        IO.asTask (rejectMsg candidate id scope)
      for task in missingEdgeTasks do
        IO.wait task >>= IO.ofExcept
      IO.wait lateTask >>= IO.ofExcept
      IO.wait progressTask >>= IO.ofExcept
      for task in mutationTasks do
        IO.println (← IO.wait task >>= IO.ofExcept)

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
