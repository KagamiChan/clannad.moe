import Clannad.Verify.Planner

namespace Clannad.Verify
open Planner

/-- Mutate the freshly regenerated output. Each case must contradict its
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

end Clannad.Verify
