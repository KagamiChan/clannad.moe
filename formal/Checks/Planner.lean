import Clannad.Generated.Program
import Clannad.Verify.Planner

namespace Clannad.Verify
open Planner

/-- Restrict one automatic ending to the first of two reachable progress
states. The same association must pass there and fail when the later
checkpoint is included, even if another witness follows it. -/
private def lateContradiction (c : Catalog) (table : Guide.Menus) (db : Corpus) (g : Export) : IO Unit := do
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
    let results := Planner.compare Generated.program restricted {g with hints := #[]} #[] table sample
    unless results.any (fun f => f.id == id && f.status == status) do
      throw (IO.userError s!"expected {status} for {id}")
  check #[first] "PASS"
  check #[first,later,first] "ERROR"

/-- Each model mutation and regenerated compiler mutant must contradict its
own executed witness, even if unrelated findings would also reject a run. -/
def plannerTests (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (g : Export) : IO Unit := do
  let check := fun candidate => Planner.compare Generated.program c candidate book table db
  let failures := (check g).filter (·.status != "PASS")
  unless failures.isEmpty do
    for f in failures do IO.println s!"{f.status} {f.id}: {f.message}"
    throw (IO.userError "planner baseline failed")
  lateContradiction c table db g
  -- A matching After Story history cannot witness a probe that supplies
  -- zero orbs or no clears. Neither default is a wildcard.
  let some after := g.resumes.find? (·.start == "after_story_0430")
    | throw (IO.userError "missing After Story progress probe")
  let probes := #[{after with orbs := 0}, {after with clears := #[]}]
  let progress := Planner.compare Generated.program c {g with resumes := probes, hints := #[]} #[] table
    {observations := db.observations}
  for probe in probes do
    unless progress.any (fun f => f.id == resumeId probe && f.status == "EVIDENCE_GAP") do
      throw (IO.userError s!"unexpected progress witness for {resumeId probe}")
  let reject := fun (candidate : Export) (id : String) => do
    let some f := (check candidate).find? (fun f => f.id == id && f.status == "ERROR")
      | throw (IO.userError s!"missing planner contradiction: {id}")
    IO.println s!"Rejected {id}: {f.message}"
  let mutate := fun (id : String) (change : Array Edge → Array Edge) =>
    {g with nodes := g.nodes.map fun n => if n.id != id then n else {n with edges := change n.edges}}
  reject {g with nodes := g.nodes.map fun n =>
    if n.id == "fuuko_0190" then {n with seen := none} else n} "exit/fuuko_0190"
  let reversed := mutate "tomoyo_0900" fun edges => edges.map fun e =>
    {e with gates := e.gates.map fun gates => gates.map fun gate =>
      {gate with «matches» := gate.matches.map (!·)}}
  reject reversed "tomoyo_0900/tomoyo_0910"
  reject (mutate "tomoyo_0921" (·.filter (·.to != "tomoyo_0923"))) "repeat/tomoyo_0930"
  reject (mutate "apr22_0610" (·.filter (·.to != "apr22_0630"))) "apr22_0610/apr22_0630"
  let some r := g.resumes.find? (fun r =>
    r.current == #[("apr16_0080",some "apr16_0090"),("apr22_0600",none)])
    | throw (IO.userError "missing shared-menu join probe")
  reject {g with resumes := #[{r with accepted := true}]} (resumeId r)

  IO.FS.withTempDir fun dir => do
    let file := dir / "candidate.json"
    for (fault,id) in [
        ("fork","fork/after_story_1680/after_story_1700/after_story_1860/after_story_1690/after_story_1760"),
        ("polarity","tomoyo_0900/tomoyo_0910"),
        ("repeat","repeat/tomoyo_0930"),
        ("repeat-orb","repeat/tomoyo_0930"),
        ("scope","pick/apr22_0610"),
        ("resume","resume/tomoyo_0330/tomoyo_0170=tomoyo_0180,tomoyo_0300=-/orbs/0/clears/-")] do
      let result ← IO.Process.output {cmd := "node", args := #["../scripts/planner/planner-negative.ts",file.toString,fault,"planner-graph.json"]}
      unless result.exitCode == 0 do throw (IO.userError s!"{fault} regeneration failed: {result.stderr}")
      let candidate ← Planner.load file
      IO.FS.removeFile file
      IO.print s!"Regenerated {fault}: "
      reject candidate id

end Clannad.Verify
