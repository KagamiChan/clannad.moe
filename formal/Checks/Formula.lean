import Clannad.Generated.Program
import Clannad.Verify.Formula
import Clannad.Verify.History
import Clannad.Verify.Menus

namespace Clannad.Verify
open Generated Lean Guide

def kotomiScoreTests : IO Unit := do
  unless KotomiScore.check program do
    throw (IO.userError "Impression certificate rejected the generated VM")
  let k : Slot := ⟨.f,416⟩
  for (id,pc,op) in [
      (4505,145,Op.go 144), (4505,145,.set k (.lit 0)),
      (4419,237,.set k (.bin .sub (.read k) (.lit 1))),
      (4419,237,.set k (.bin .add (.read k) (.lit 1))),
      (4415,218,.set ⟨.f,400⟩ (.lit 0)), (416,177,.go 178),
      (419,198,.call 4419 0), (4512,614,.go 615),
      (4505,145,.test (.read k) 156),
      (4505,340,.test (.bin .or (.bin .eq (.read ⟨.f,414⟩) (.lit 1))
        (.bin .le (.read k) (.lit 6))) 386)] do
    let some sc := program.sceneList.find? (·.id == id)
      | throw (IO.userError s!"missing scene {id}")
    let changed := {sc with stream := Code.flat (sc.code.set! pc ⟨sc.code[pc]!.line,op⟩)}
    let mutant := {program with sceneTable := program.sceneList.map fun s =>
      if s.id == id then changed else s}
    if KotomiScore.closed mutant then
      throw (IO.userError s!"accepted Impression mutation at {id}:{pc} ({repr op})")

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
  -- Keep true hits while removing the independent negative observations.
  -- Neither a reached prompt nor a reached target is enough to prove its rule.
  let menu ← IO.ofExcept (atLine program 417 446)
  let alt ← IO.ofExcept (atLine program 417 434)
  let gate ← IO.ofExcept (atLine program 7100 60)
  let visits := (db.promptVisits[menu]?.getD #[]).filter (·.source == alt)
  let hits := (db.availabilityGuardHits[gate]?.getD #[]).filter fun (regs,_,_) =>
    regs.read ⟨.f,1089⟩ != 0
  let variant ← IO.ofExcept (atLine program 5422 404)
  let positives := (db.availabilityGuardHits[variant]?.getD #[]).filter fun (regs,_,_) =>
    regs.read ⟨.f,202⟩ == 1
  if visits.isEmpty || hits.isEmpty || positives.isEmpty then throw (IO.userError "missing positive availability controls")
  let oneSided := {db with promptVisits := db.promptVisits.insert menu visits
                           availabilityGuardHits := (db.availabilityGuardHits.insert gate hits).insert variant positives}
  let rows := menuAvailabilityFindings program c table oneSided
  for id in ["0417:446/apr17_0080/altPrompt/0", "apr20_0120", "5422:406/apr22_0530"] do
    unless rows.any (fun r => r.id == id && r.status == "EVIDENCE_GAP" && r.message.startsWith "missing negative") do
      throw (IO.userError s!"one-sided availability evidence accepted at {id}")
  -- A tautology passes every menu visit. Isolate the binding so sibling
  -- exclusivity cannot mask a missing decision-equivalence check.
  let some m := table.bindings.find? (·.scriptMenuId == "5422:406")
    | throw (IO.userError "missing conditional binding")
  let some f := m.availability | throw (IO.userError "missing binding formula")
  let bad := {m with availability := some (.any #[f,.not f])}
  let isolated := {table with bindings := #[bad], nodeAvailability := {}}
  for (evidence,why) in [(db,"trace "),(({} : Corpus),"cannot certify")] do
    let findings := menuAvailabilityFindings program c isolated evidence
    unless findings.any (fun r => r.id == "5422:406/apr22_0530" && r.status == "ERROR" &&
        r.message.startsWith why) do
      throw (IO.userError s!"weakened menu availability did not fail with {why}")
  let nodes := (book.flatMap (·.nodes)).filter (·.conditionFormula.isSome)
  unless nodes.size == 61 do throw (IO.userError s!"unexpected formula count {nodes.size}")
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
  -- Only this declaration is under test. Keep its outgoing edges and the full catalog.
  let some target := afterCh.nodes.find? (·.id == "after_story_1540")
    | throw (IO.userError "missing after_story_1540")
  let strippedAfter := {afterCh with nodes := #[{target with conditionFormula := none}]}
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
  -- A wrong point total can leave the threshold decision unchanged.
  let high := db.formulaHits["kotomi_0670"]!.map fun h => {h with impression := h.impression + 1}
  let wrongScore := {db with formulaHits := db.formulaHits.insert "kotomi_0670" high}
  unless (formulaFindings program c c.nodes["kotomi_0650"]! wrongScore).any (·.status == "ERROR") do
    throw (IO.userError "accepted an extra affection point above the threshold")
  for id in ["fuuko_1660","nagisa_0980","nagisa_1100","nagisa_1600"] do
    let some f := c.nodes[id]!.conditionFormula | throw (IO.userError id)
    reject id (.not f)
  IO.println s!"{nodes.size} condition formulas: both outcomes replayed, all corpus guards agree, mutations rejected."

end Clannad.Verify
