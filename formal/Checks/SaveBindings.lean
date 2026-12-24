import Clannad.Generated.Program
import Clannad.Verify.SaveBindings

namespace Clannad.Verify
open Generated Guide

private def isRejected (r : Finding) : Bool :=
  r.status == "ERROR" || r.status == "EVIDENCE_GAP"

def saveBindingsTests (book : Array Section) (table : Menus) (saveData : SaveData) (db : Corpus) : IO Unit := do
  let c ← IO.ofExcept (catalog program book table)

  -- 1. Positive verification on the real steam-achievements.json and save-bindings.json
  let rows := saveBindingsFindings program c saveData db
  let achRows := rows.filter (·.kind == "steamAchievement")
  let targetRows := rows.filter (·.kind == "saveTarget")
  let eventRows := rows.filter (·.kind == "saveEvent")
  let clearRows := rows.filter (·.kind == "saveClear")
  unless achRows.size == 22 do
    throw (IO.userError s!"expected 22 steamAchievement rows, got {achRows.size}")
  unless targetRows.size >= 7 do
    throw (IO.userError s!"expected at least 7 saveTarget rows, got {targetRows.size}")
  unless eventRows.size >= 5 do
    throw (IO.userError s!"expected at least 5 saveEvent rows, got {eventRows.size}")
  unless clearRows.size == 4 do
    throw (IO.userError s!"expected 4 saveClear rows (unlock, counter, spend, replay), got {clearRows.size}")
  for row in rows do
    unless row.status == "PASS" do
      throw (IO.userError s!"{row.kind} {row.id}: expected PASS, got {row.status}: {row.message}")

  -- 2. Negative control 1: swap targetId between ACH_FUKO (fuuko_1700, G[104]) and ACH_KOTOMI (kotomi_0950, G[105])
  let swappedAchs := saveData.achievements.map fun a =>
    if a.id == "ACH_FUKO" then { a with targetId := some "kotomi_0950" }
    else if a.id == "ACH_KOTOMI" then { a with targetId := some "fuuko_1700" }
    else a
  let rowsSwapAch := saveBindingsFindings program c { saveData with achievements := swappedAchs } db
  unless rowsSwapAch.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_FUKO/G104" && isRejected r) do
    throw (IO.userError "did not reject swapped targetId on ACH_FUKO/G104")
  unless rowsSwapAch.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_KOTOMI/G105" && isRejected r) do
    throw (IO.userError "did not reject swapped targetId on ACH_KOTOMI/G105")

  -- 3. Negative control 2: swap both: [35] and both: [42] between after_story_1860 and gunfight_0760
  let swappedTargets := saveData.bindings.targets.map fun t =>
    if t.id == "after_story_1860" then { t with both := some #[42] }
    else if t.id == "gunfight_0760" then { t with both := some #[35] }
    else t
  let rowsSwapTarget := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with targets := swappedTargets } } db
  unless rowsSwapTarget.any (fun r => r.kind == "saveTarget" && r.id == "after_story_1860/G42" && isRejected r) do
    throw (IO.userError "did not reject swapped flag G[42] on after_story_1860")
  unless rowsSwapTarget.any (fun r => r.kind == "saveTarget" && r.id == "gunfight_0760/G35" && isRejected r) do
    throw (IO.userError "did not reject swapped flag G[35] on gunfight_0760")

  -- 4. Negative control 3: mutate 64HIT counter.minimum on G[1010] from 64 to 999
  let mutatedEvents := saveData.bindings.events.map fun ev =>
    if ev.key == "64HIT" then
      { ev with counter := ev.counter.map fun ctr => { ctr with minimum := 999 } }
    else ev
  let rowsBadCounter := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with events := mutatedEvents } } db
  unless rowsBadCounter.any (fun r => r.kind == "saveEvent" && r.id == "64HIT/counter/G1010" && isRejected r) do
    throw (IO.userError "did not reject mutated 64HIT counter.minimum (64 -> 999)")

  -- 5. Negative control 4: mutate unlock metadata (drop unlock: true from flag 1)
  let mutatedUnlock := saveData.bindings.clears.map fun cl =>
    if cl.flag == 1 then { cl with unlock := none } else cl
  let rowsBadUnlock := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with clears := mutatedUnlock } } db
  unless rowsBadUnlock.any (fun r => r.kind == "saveClear" && r.id == "unlock" && isRejected r) do
    throw (IO.userError "did not reject dropped unlock flag on G[1]")

  -- 6. Negative control 5: mutate tape counter maximum (7 -> 9)
  let mutatedMax := saveData.bindings.clears.map fun cl =>
    if cl.flag == 20 then { cl with maximum := some 9 } else cl
  let rowsBadMax := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with clears := mutatedMax } } db
  unless rowsBadMax.any (fun r => r.kind == "saveClear" && r.id == "counter/G20" && isRejected r) do
    throw (IO.userError "did not reject mutated tape counter maximum (7 -> 9)")

  -- 7. Negative control 6: mutate ACH_ALL_LIGHTS requiredOrbs (13 -> 12)
  let mutatedOrbs := saveData.achievements.map fun a =>
    if a.id == "ACH_ALL_LIGHTS" then { a with requiredOrbs := some 12 } else a
  let rowsBadOrbs := saveBindingsFindings program c { saveData with achievements := mutatedOrbs } db
  unless rowsBadOrbs.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_ALL_LIGHTS/G115" && isRejected r) do
    throw (IO.userError "did not reject mutated ACH_ALL_LIGHTS requiredOrbs (13 -> 12)")

  IO.println s!"{achRows.size} Steam achievements, {targetRows.size} targets, {eventRows.size} events, and {clearRows.size} clear metadata checks verified; all negative controls rejected."

end Clannad.Verify
