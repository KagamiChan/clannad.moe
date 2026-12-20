import Clannad.Verify.Planner

namespace Clannad.Verify
open Planner

/-- Each model mutation and regenerated compiler mutant must contradict its
own executed witness, even if unrelated findings would also reject a run. -/
def plannerTests (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (g : Export) : IO Unit := do
  let check := fun candidate => Planner.compare c candidate book table db
  let failures := (check g).filter (·.status != "PASS")
  unless failures.isEmpty do
    for f in failures do IO.println s!"{f.status} {f.id}: {f.message}"
    throw (IO.userError "planner baseline failed")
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
  reject (mutate "tomoyo_0910" (·.filter (·.to != "tomoyo_0931"))) "repeat/tomoyo_0930"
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
        ("scope","fork/apr22_0600/apr22_0610/kappei_0240/apr22_0620/fujibayashi_0490"),
        ("resume","resume/tomoyo_0330/tomoyo_0170=tomoyo_0180,tomoyo_0300=-")] do
      let result ← IO.Process.output {cmd := "node", args := #["../scripts/planner-negative.ts",file.toString,fault]}
      unless result.exitCode == 0 do throw (IO.userError s!"{fault} regeneration failed: {result.stderr}")
      let candidate ← Planner.load file
      IO.FS.removeFile file
      IO.print s!"Regenerated {fault}: "
      reject candidate id

end Clannad.Verify
