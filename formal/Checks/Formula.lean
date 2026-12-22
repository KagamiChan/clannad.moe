import Clannad.Generated.Program
import Clannad.Verify.Formula

namespace Clannad.Verify
open Generated Lean Guide

def formulaTests (book : Array Section) (table : Menus) (db : Corpus) : IO Unit := do
  for kind in ["all","any","unknown"] do
    let json := Json.mkObj [("kind",toJson kind),("items",.arr #[])]
    if (fromJson? (α := ConditionFormula) json).isOk then
      throw (IO.userError s!"accepted malformed formula {kind}")
  let c ← IO.ofExcept (catalog program book table)
  let nodes := (book.flatMap (·.nodes)).filter (·.conditionFormula.isSome)
  unless nodes.size == 32 do throw (IO.userError s!"unexpected formula count {nodes.size}")
  for n in nodes do
    let #[row] := formulaFindings program c n db | throw (IO.userError s!"missing formula {n.id}")
    unless row.status == "PASS" do throw (IO.userError s!"{n.id}: {row.message}")
  let reject := fun (id : String) (f : ConditionFormula) => do
    let n := c.nodes[id]!
    let rows := formulaFindings program c {n with conditionFormula := some f} db
    unless rows.any (fun r => r.status == "ERROR" && r.message.startsWith "trace ") do
      throw (IO.userError s!"no counterexample for {id}: {repr f}")
  let some nagisa := c.nodes["apr26_0011"]!.conditionFormula | throw (IO.userError "missing corridor guard")
  reject "apr26_0011" (.not nagisa)
  -- Each disjunct must be decisive on its own, including the observed card.
  for id in ["apr21_0560","apr18_0260","apr22_0820","yukine_0160"] do
    let some (.any #[a,b]) := c.nodes[id]!.conditionFormula | throw (IO.userError id)
    reject id a
    reject id b
  let some (.any #[.observed event,other]) := c.nodes["yukine_0160"]!.conditionFormula
    | throw (IO.userError "unexpected Yukine formula")
  reject "yukine_0160" (.any #[.not (.observed event),other])
  let some (.all #[.not (.all #[x,y]),z]) := c.nodes["apr20_0280"]!.conditionFormula
    | throw (IO.userError "unexpected April 20 formula")
  reject "apr20_0280" (.all #[.all #[.not x,.not y],z])
  let some (.all #[a,.not b]) := c.nodes["apr19_0080"]!.conditionFormula
    | throw (IO.userError "unexpected April 19 formula")
  reject "apr19_0080" (.all #[a,b])
  let some (.any #[.all #[_,follow],fuko]) := c.nodes["apr18_0260"]!.conditionFormula
    | throw (IO.userError "unexpected April 18 formula")
  reject "apr18_0260" (.any #[follow,fuko])
  IO.println s!"{nodes.size} condition formulas: both outcomes replayed, all corpus guards agree, mutations rejected."

end Clannad.Verify
