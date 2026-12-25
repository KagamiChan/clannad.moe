import Clannad.Generated.Program
import Clannad.Verify.Formula
import Clannad.Verify.EndingSpec
import Clannad.Verify.History

namespace Clannad.Verify
open Generated Lean Guide

def formulaTests (book : Array Section) (table : Menus) (db : Corpus) : IO Unit := do
  for kind in ["all","any","unknown"] do
    let json := Json.mkObj [("kind",toJson kind),("items",.arr #[])]
    if (fromJson? (α := ConditionFormula) json).isOk then
      throw (IO.userError s!"accepted malformed formula {kind}")
  for bad in [
    Json.mkObj [("kind",toJson "orbs")],
    Json.mkObj [("kind",toJson "orbs"),("minimum",toJson 1),("maximum",toJson 2)],
    Json.mkObj [("kind",toJson "atLeast"),("minimum",toJson 1),("items",.arr #[])],
    Json.mkObj [("kind",toJson "atLeast"),("minimum",toJson 0),("items",.arr #[Json.mkObj [("kind",toJson "flag"),("flag",toJson 1)]])],
    Json.mkObj [("kind",toJson "atLeast"),("minimum",toJson 2),("items",.arr #[Json.mkObj [("kind",toJson "flag"),("flag",toJson 1)]])]
  ] do
    if (fromJson? (α := ConditionFormula) bad).isOk then
      throw (IO.userError s!"accepted malformed formula {bad.compress}")
  let c ← IO.ofExcept (catalog program book table)
  let nodes := (book.flatMap (·.nodes)).filter (·.conditionFormula.isSome)
  unless nodes.size == 59 do throw (IO.userError s!"unexpected formula count {nodes.size}")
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
  let some afterKouko := c.nodes["after_story_1540"]!.conditionFormula
    | throw (IO.userError "missing after_story_1540 formula")
  reject "after_story_1540" (.not afterKouko)
  let some (.all fukoItems) := c.nodes["fuuko_0820"]!.conditionFormula
    | throw (IO.userError "unexpected fuuko_0820 formula")
  reject "fuuko_0820" (.not (.all fukoItems))
  if let some (ConditionFormula.atLeast _ group0) := fukoItems[0]? then
    reject "fuuko_0820" (.all (fukoItems.set! 0 (.atLeast 7 group0)))
  else
    throw (IO.userError "missing atLeast group in fuuko_0820")
  -- Binary condition cards without any formal predicate must be rejected by chapterHistory.
  let some afterCh := book.find? (·.sectionId == "after-story")
    | throw (IO.userError "missing after-story section")
  let strippedAfter := { afterCh with nodes := afterCh.nodes.map fun n =>
    if n.id == "after_story_1540" then { n with conditionFormula := none } else n }
  let histRows ← historyFindings program c #[strippedAfter] db {}
  unless histRows.any (fun r => r.id == "after_story_1540" && r.status == "ERROR") do
    throw (IO.userError "historyFindings failed to reject unmodeled binary condition after_story_1540")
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
  -- Persistent flag, spend, orb counter, atLeast threshold, and stage-matched formulas.
  reject "apr14_0050" (.not (.flag 20))
  reject "after_story_0541" (.flag 7)
  let some (.all #[req,notSpent,hasOrb]) := c.nodes["nagisa_1270"]!.conditionFormula
    | throw (IO.userError "unexpected Nagisa spend formula")
  reject "nagisa_1270" (.all #[req,hasOrb])
  reject "nagisa_1270" (.not (.all #[req,notSpent,hasOrb]))
  reject "after_story_0460" (.orbs (some 12) none none)
  reject "after_story_1620" (.orbs none none (some 12))
  let some (.atLeast 6 points) := c.nodes["kotomi_0650"]!.conditionFormula
    | throw (IO.userError "unexpected Kotomi threshold formula")
  reject "kotomi_0650" (.atLeast 5 points)
  reject "kotomi_0650" (.atLeast 7 points)
  for id in ["fuuko_1660","nagisa_0980","nagisa_1100","nagisa_1600"] do
    let some f := c.nodes[id]!.conditionFormula | throw (IO.userError id)
    reject id (.not f)
  -- EndingSpec parsing, full-book PASS, and negative mutation checks.
  for bad in [
    Json.mkObj [],
    Json.mkObj [("orbAward", Json.mkObj [("kind", toJson "unknown")])],
    Json.mkObj [("orbAward", Json.mkObj [("kind", toJson "spend"), ("flag", toJson 32), ("minOrbs", toJson 0)])]
  ] do
    if (fromJson? (α := EndingSpec) bad).isOk then
      throw (IO.userError s!"accepted malformed EndingSpec {bad.compress}")
  let mut endingCount := 0
  for ch in book do
    for n in ch.nodes do
      if n.endingMeta.isSome then
        endingCount := endingCount + 1
        let #[row] := endingSpecFindings program c ch n db
          | throw (IO.userError s!"missing endingSpec finding for {n.id}")
        unless row.status == "PASS" do
          throw (IO.userError s!"endingSpec {n.id}: {row.status} {row.message}")
  unless endingCount == 51 do
    throw (IO.userError s!"unexpected endingSpec count {endingCount}")
  let rejectEnding := fun (sectionId id : String) (mutate : EndingSpec → EndingSpec) => do
    let some ch := book.find? (·.sectionId == sectionId)
      | throw (IO.userError s!"missing section {sectionId}")
    let some n := ch.nodes.find? (·.id == id)
      | throw (IO.userError s!"missing node {id}")
    let some meta := n.endingMeta
      | throw (IO.userError s!"missing endingMeta on {id}")
    let rows := endingSpecFindings program c ch { n with endingMeta := some { meta with endingSpec := mutate meta.endingSpec } } db
    unless rows.any (·.status == "ERROR") do
      throw (IO.userError s!"endingSpec mutation not rejected for {id}")
  rejectEnding "after-story" "after_story_0590" fun spec =>
    { spec with requires := some (.observed ⟨"after-story", "after_story_0480"⟩) }
  rejectEnding "after-story" "after_story_0590" fun spec =>
    { spec with requires := some (.orbs (some 14) none none) }
  rejectEnding "after-story" "after_story_0590" fun spec =>
    { spec with orbAward := some (.firstClear ⟨"after-story", "after_story_0560"⟩ 8) }
  rejectEnding "fujibayashi" "fujibayashi_0680" fun spec =>
    { spec with requires := some (.picked ⟨"fujibayashi", "fujibayashi_0420"⟩) }
  rejectEnding "sunohara" "sunohara_0570" fun spec =>
    { spec with orbAward := some (.noneOnReplay "nagisa" 9) }
  rejectEnding "after-story" "after_story_1740" fun spec =>
    match spec.replayBranch with
    | some rb =>
      { spec with replayBranch := some { rb with replay := { rb.replay with requires := .picked ⟨"after-story", "after_story_1700"⟩ } } }
    | none => spec
  IO.println s!"{nodes.size} condition formulas and {endingCount} ending specs: all verified, mutations rejected."

end Clannad.Verify
