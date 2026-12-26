import Clannad.Generated.Program
import Clannad.Verify.SkipCauses

namespace Clannad.Verify
open Generated Lean Guide

private def replaceNode (book : Array Section) (targetId : String) (f : Node → Node) : Array Section :=
  book.map fun ch =>
    {ch with nodes := ch.nodes.map fun n => if n.id == targetId then f n else n}

private def checkSkipCandidates (book : Array Section) (c : Catalog) (causes : SkipCauses) : IO Unit := do
  let tasks := skipCausesTasks program c book causes {}
  let check := fun (work : Array Clannad.Verify.Task) (key : String × String)
      (observations : Array (Array ReplayEvent)) (expected : Array (Nat × Nat)) => do
    let some scan := (work.find? (·.key == key)).bind (·.indexed)
      | throw (IO.userError s!"missing skip candidate scanner for {key}")
    let hits := (scan {observations}).map fun h => (h.trace, h.start)
    unless hits == expected do
      throw (IO.userError s!"{key}: expected {expected}, got {hits}")
  let card := fun id step => ReplayEvent.cards "public/apr-15" #[id] step
  let entrance := card "apr15_0120"
  let menu := card "apr15_0140"
  -- Separate groups at a single instruction share the same strict prefix.
  check tasks ("skipEntranceWitness", "apr15_0140/apr15_0120")
    #[#[entrance 1, menu 1, .enter [], menu 3], #[entrance 1, menu 2]] #[(1, 2)]
  let bypass := card "apr15_0250"
  let rejoin := card "apr15_0290"
  check tasks ("skipBypassWitness", "apr15_0260/apr15_0250")
    #[#[bypass 1, rejoin 1, menu 2, rejoin 3], #[bypass 1, card "apr15_0260" 2, rejoin 3],
      #[bypass 1, .enter [], rejoin 3, bypass 4, menu 5, rejoin 5]] #[(2, 5)]
  let seen := ReplayEvent.cards "gunfight" #["gunfight_0080"] 1
  let branch := fun i => ReplayEvent.cards "gunfight" #["gunfight_0380"] i
  let key := ("skippedOnlyWitness", "gunfight_0380")
  check tasks key #[#[seen, branch 1, branch 2, .enter [], branch 4]] #[(0, 1), (0, 4)]
  -- Put the same branch across a run boundary to exercise loaded history.
  let cross := {c with sectionsByNode := c.sectionsByNode.insert key.2 "after-story"}
  check (skipCausesTasks program cross book causes {}) key
    #[#[.transfer false, branch 1], #[seen, .transfer true, .enter [], .transfer false, branch 4],
      #[.transfer true, .enter [], branch 2, .transfer false, branch 4, .enter [], branch 6]] #[(2, 4)]

def skipBypassTests (book : Array Section) (c : Catalog) (causes : SkipCauses) : IO Unit := do
  checkSkipCandidates book c causes
  let id := "after_story_1170"
  let guards := c.goals[id]!.map fun o =>
    {o with scope := some (.bin .ge (.read ⟨.g,0⟩) (.lit 14),true)}
  let bad := {c with goals := c.goals.insert id guards}
  let key := ("skippedOnlyWitness", id)
  unless (skipCausesTasks program c book causes {}).any (·.key == key) &&
      !(skipCausesTasks program bad book causes {}).any (·.key == key) &&
      (skipCausesFindings program bad book book causes {}).any
        (fun r => r.kind == "skippedOnly" && r.id == id && r.status == "ERROR") do
    throw (IO.userError "impossible skipped-only scope was not rejected before search")
  -- 1. Reject malformed SkipCause JSON
  let badNot := Json.mkObj [("kind", toJson "other"), ("expr", Json.mkObj [("kind", toJson "any"), ("items", .arr #[])])]
  if (fromJson? (α := SkipCause) badNot).isOk then
    throw (IO.userError "accepted skip cause with non-'not' kind")
  let emptyItems := Json.mkObj [("kind", toJson "not"), ("bypasses", Json.null), ("expr", Json.mkObj [("kind", toJson "any"), ("items", .arr #[])])]
  if (fromJson? (α := SkipCause) emptyItems).isOk then
    throw (IO.userError "accepted skip cause with empty expr items")
  let fields := [
    ("kind", toJson "not"),
    ("expr", Json.mkObj [
      ("kind", toJson "any"),
      ("items", .arr #[Json.mkObj [
        ("kind", toJson "picked"),
        ("ref", Json.mkObj [("sectionId", toJson "after-story"), ("nodeId", toJson "after_story_0100")]),
        ("parentId", toJson "after_story_0080")
      ]])
    ])
  ]
  if (fromJson? (α := SkipCause) (Json.mkObj fields)).isOk then
    throw (IO.userError "accepted skip cause without bypasses field")
  if (fromJson? (α := SkipCause) (Json.mkObj (("bypasses", .arr #[]) :: fields))).isOk then
    throw (IO.userError "accepted skip cause with empty bypasses array")

  let findings := fun data => skipCausesFindings program c book book data {}
  for row in findings causes do
    if row.status == "ERROR" then throw (IO.userError row.message)
  let reject := fun (id : String) (bs : Option (Array SkipBypass)) (reason : String) => do
    let cause := causes.causes[id]!
    let rows := findings ⟨causes.causes.insert id {cause with explicitBypasses := bs}⟩
    unless rows.any (fun r => r.kind == "skipCause" && r.id == id && r.status == "ERROR" &&
        r.message.startsWith s!"{id}: {reason}") do
      throw (IO.userError s!"expected {reason} for {id}")
  let #[exit] := causes.causes["apr15_0140"]!.bypasses
    | throw (IO.userError "expected one apr15_0140 bypass")
  reject "apr15_0140" (some #[exit, ⟨"apr15_0090", "apr15_0110", none⟩]) "invalid or duplicate bypass"
  reject "apr15_0140" (some #[]) "missing bypass"
  reject "apr17_0540" none "missing explicit bypass"
  let #[chain] := causes.causes["apr15_0260"]!.bypasses
    | throw (IO.userError "expected one apr15_0260 bypass")
  unless chain.skipped == some "apr15_0140" do throw (IO.userError "missing apr15_0140 chain")
  reject "apr15_0260" (some #[{chain with skipped := none}]) "invalid skipped reference"

def skipCausesTests (book : Array Section) (table : Menus) (causes : SkipCauses) (db : Corpus) : IO Unit := do
  -- 2. Positive verification on the real dataset and corpus
  let c ← IO.ofExcept (catalog program book table)
  for id in #["apr15_0120", "gunfight_0380"] do
    let expected := (Array.range db.observations.size).filter fun i =>
      db.observations[i]!.any fun
        | .cards _ ids _ => ids.contains id
        | _ => false
    unless db.cardTraces[id]? == some expected do
      throw (IO.userError s!"{id}: card index lost tape order or repeated a trace")
  let rows := skipCausesFindings program c book book causes db false
  let skippedOnlyRows := rows.filter (·.kind == "skippedOnly")
  let skipCauseRows := rows.filter (·.kind == "skipCause")
  unless skippedOnlyRows.size == 4 do
    throw (IO.userError s!"expected 4 skippedOnly rows, got {skippedOnlyRows.size}")
  unless skipCauseRows.size == 49 do
    throw (IO.userError s!"expected 49 skipCause rows, got {skipCauseRows.size}")
  for row in rows do
    unless row.status == "PASS" do
      throw (IO.userError s!"{row.kind} {row.id}: expected PASS, got {row.status}: {row.message}")

  -- 3. Negative: skippedOnly with choiceRef must be rejected
  let withChoiceRef := replaceNode book "after_story_1170" fun n =>
    {n with choiceRef := some ⟨"after-story", "after_story_0830"⟩}
  let cChoiceRef ← IO.ofExcept (catalog program withChoiceRef table)
  let rowsChoiceRef := skipCausesFindings program cChoiceRef withChoiceRef withChoiceRef causes db false
  unless rowsChoiceRef.any (fun r => r.kind == "skippedOnly" && r.id == "after_story_1170" && r.status == "ERROR") do
    throw (IO.userError "did not reject skippedOnly node with choiceRef")

  -- 4. Negative: skippedOnly with includesSkipped must be rejected
  let withIncSkipped := replaceNode book "after_story_1170" fun n =>
    {n with includesSkipped := some true}
  let cIncSkipped ← IO.ofExcept (catalog program withIncSkipped table)
  let rowsIncSkipped := skipCausesFindings program cIncSkipped withIncSkipped withIncSkipped causes db false
  unless rowsIncSkipped.any (fun r => r.kind == "skippedOnly" && r.id == "after_story_1170" && r.status == "ERROR") do
    throw (IO.userError "did not reject skippedOnly node with includesSkipped")

  -- 5. Negative: non-exclusive skippedOnly (mark a choice-reachable sibling as skippedOnly)
  let some gunfightCh := book.find? (·.sectionId == "gunfight")
    | throw (IO.userError "missing gunfight chapter")
  let some siblingId := (gunfightCh.edges.find? fun e => e.fromId == "gunfight_0360" && e.to != "gunfight_0380").map (·.to)
    | throw (IO.userError "missing sibling of gunfight_0380")
  let nonExclusiveBook := replaceNode book siblingId fun n =>
    {n with choiceRef := none, includesSkipped := none, skippedOnly := some true}
  let cNonExcl ← IO.ofExcept (catalog program nonExclusiveBook table)
  let rowsNonExcl := skipCausesFindings program cNonExcl nonExclusiveBook nonExclusiveBook causes db false
  unless rowsNonExcl.any (fun r => r.kind == "skippedOnly" && r.id == siblingId && r.status == "ERROR" && r.message.startsWith "trace ") do
    throw (IO.userError s!"did not reject non-exclusive skippedOnly on {siblingId}")

  -- 6. Negative: wrong bypass node (non-edge target)
  let some cApr15 := causes.causes["apr15_0140"]?
    | throw (IO.userError "missing apr15_0140 cause")
  let badBypassCauses : SkipCauses :=
    ⟨causes.causes.insert "apr15_0140" {cApr15 with explicitBypasses := some #[⟨"apr15_0110", "apr15_0200", none⟩]}⟩
  let rowsBadBypass := skipCausesFindings program c book book badBypassCauses db false
  unless rowsBadBypass.any (fun r => r.kind == "skipCause" && r.id == "apr15_0140" && r.status == "ERROR") do
    throw (IO.userError "did not reject invalid bypass edge on apr15_0140")

  -- 7. Negative: missing bypass (drop one of several exits from apr19_0230)
  let some cApr19 := causes.causes["apr19_0230"]?
    | throw (IO.userError "missing apr19_0230 cause")
  let droppedBypassCauses : SkipCauses :=
    ⟨causes.causes.insert "apr19_0230" {cApr19 with explicitBypasses := some (cApr19.bypasses.extract 1 cApr19.bypasses.size)}⟩
  let rowsDroppedBypass := skipCausesFindings program c book book droppedBypassCauses db false
  unless rowsDroppedBypass.any (fun r => r.kind == "skipCause" && r.id == "apr19_0230" && r.status == "ERROR" && r.message.startsWith "apr19_0230: missing bypass ") do
    throw (IO.userError "did not reject missing bypass on apr19_0230")

  -- 8. Negative: broken chained skipped reference
  let some cApr15_260 := causes.causes["apr15_0260"]?
    | throw (IO.userError "missing apr15_0260 cause")
  let brokenChainCauses : SkipCauses :=
    ⟨causes.causes.insert "apr15_0260" {cApr15_260 with explicitBypasses := some (cApr15_260.bypasses.map fun b => {b with skipped := some "nonexistent_menu"})}⟩
  let rowsBrokenChain := skipCausesFindings program c book book brokenChainCauses db false
  unless rowsBrokenChain.any (fun r => r.kind == "skipCause" && r.id == "apr15_0260" && r.status == "ERROR") do
    throw (IO.userError "did not reject broken chained skipped reference on apr15_0260")

  -- 9. Negative: cyclic chained skipped reference (apr15_0140 <-> apr15_0260)
  let cyclicCauses : SkipCauses :=
    ⟨causes.causes.insert "apr15_0140" {cApr15 with explicitBypasses := some (cApr15.bypasses.map fun b => {b with skipped := some "apr15_0260"})}⟩
  let rowsCyclic := skipCausesFindings program c book book cyclicCauses db false
  unless rowsCyclic.any (fun r => r.kind == "skipCause" && r.id == "apr15_0140" && r.status == "ERROR") do
    throw (IO.userError "did not reject cyclic chained skip cause")

  -- 10. Negative: missing entrance cut (drop one entrance from apr16_0410)
  let some cApr16 := causes.causes["apr16_0410"]?
    | throw (IO.userError "missing apr16_0410 cause")
  let missingEntCauses : SkipCauses :=
    ⟨causes.causes.insert "apr16_0410" {cApr16 with entrances := cApr16.entrances.extract 0 1}⟩
  let rowsMissingEnt := skipCausesFindings program c book book missingEntCauses db false
  unless rowsMissingEnt.any (fun r => r.kind == "skipCause" && r.id == "apr16_0410" && r.status == "ERROR" && r.message.startsWith "trace ") do
    throw (IO.userError "did not reject missing entrance cut on apr16_0410")

  -- 11. Negative: missing skip cause for skip-badged branch
  let missingCause : SkipCauses := {causes := causes.causes.erase "apr15_0140"}
  let rowsMissingCause := skipCausesFindings program c book book missingCause db false
  unless rowsMissingCause.any (fun r => r.status == "ERROR" && (r.message.splitOn "missing skip cause").length > 1) do
    throw (IO.userError "did not reject missing skip cause for apr15_0140")

  -- 12. Negative: unused skip cause
  let some (unusedMenu, _) := c.menuPairs.find? fun (m, _) => !causes.causes.contains m
    | throw (IO.userError "no unused menu found for negative test")
  let unusedCauses : SkipCauses := {causes := causes.causes.insert unusedMenu cApr15}
  let rowsUnused := skipCausesFindings program c book book unusedCauses db false
  unless rowsUnused.any (fun r => r.kind == "skipCause" && r.id == unusedMenu && r.status == "ERROR" && (r.message.splitOn "unused skip cause").length > 1) do
    throw (IO.userError s!"did not reject unused skip cause {unusedMenu}")

  IO.println s!"{skippedOnlyRows.size} skippedOnly branches and {skipCauseRows.size} skip causes verified; all negative mutations rejected."

end Clannad.Verify
