import Clannad.Gamebook
import Clannad.Generated.Program
import Clannad.Quiz
import Clannad.Verify.SaveBindings

namespace Clannad.Verify
open Generated Guide

private def isRejected (r : Finding) : Bool :=
  r.status == "ERROR" || r.status == "EVIDENCE_GAP"

def nameEquivTests : IO Unit := do
  let mutate := fun (scene pc : Nat) (op : Op) =>
    let changed := program.sceneList.map fun sc =>
      if sc.id == scene then
        {sc with stream := .flat (sc.code.set! pc {sc.code[pc]! with op})}
      else sc
    NameEquiv.check {program with sceneTable := changed}
  unless mutate 2417 157 (.nar none) do
    throw (IO.userError "rejected a cosmetic narration change")
  let reject := fun (scene pc : Nat) (op : Op) => do
    if mutate scene pc op then
      throw (IO.userError s!"accepted name-dependent effect at {scene}:{pc}: {repr op}")
  reject 2417 157 (.set ⟨.g,1⟩ (.lit 1))
  reject 2417 157 (.set ⟨.f,8⟩ (.lit 1))
  reject 2417 157 (.menu ⟨.f,1089⟩ #[])
  reject 2417 157 (.syscom false)
  reject 2417 158 (.go 168)
  reject 2417 158 (.go 155)
  reject 5418 128 (.set ⟨.g,1⟩ (.read ⟨.f,1090⟩))
  reject 6514 346 (.nar none)
  reject 6514 345 (.call 6514 350)

def gamebookTests : IO Unit := do
  unless Gamebook.check program do throw (IO.userError "rejected the original Gamebook")
  let reject := fun (pc : Nat) (op : Op) => do
    let changed := program.sceneList.map fun sc =>
      if sc.id == 555 then {sc with stream := .flat (sc.code.set! pc ⟨0,op⟩)} else sc
    if Gamebook.check {program with sceneTable := changed} then
      throw (IO.userError s!"accepted invalid Gamebook operation at 555:{pc}: {repr op}")
  reject 97 (.set ⟨.g,120⟩ (.lit 1))
  reject 80 (.go 146)
  reject 87 (.go 135)
  reject 134 (.event .epilogue)
  reject 135 (.test (.bin .eq (.read ⟨.g,120⟩) (.lit 0)) 137)
  reject 137 (.nar none)
  reject 140 (.event .epilogue)
  reject 148 (.call 555 0)
  reject 148 (.syscom false)
  reject 151 (.set ⟨.g,123⟩ (.lit 1))

private def quizTests : IO Unit := do
  unless Quiz.bridge program do throw (IO.userError "rejected the original Misae grant")
  let reject := fun (scene pc : Nat) (op : Op) => do
    let changed := program.sceneList.map fun sc =>
      if sc.id == scene then {sc with stream := .flat (sc.code.set! pc ⟨0,op⟩)} else sc
    if Quiz.bridge {program with sceneTable := changed} then
      throw (IO.userError s!"accepted invalid Misae settlement at {scene}:{pc}: {repr op}")
  reject 7500 1488 (.set ⟨.g,13⟩ (.lit 0))
  reject 7500 1488 (.set ⟨.g,13⟩ (.lit 1))
  reject 414 0 (.dialog ⟨.g,109⟩)
  reject 7500 2868 (.go 2871)
  reject 7500 2870 (.go 2871)
  reject 7500 2871 (.nar none)
  reject 7500 2872 (.set ⟨.g,123⟩ (.lit 1))
  reject 9999 36 (.nar none)

def masterTests : IO Unit := do
  quizTests
  unless Master.closed program do throw (IO.userError "rejected the original Master program")
  let reject := fun (scene pc : Nat) (op : Op) => do
    let changed := program.sceneList.map fun sc =>
      if sc.id == scene then {sc with stream := .flat (sc.code.set! pc ⟨0,op⟩)} else sc
    if Master.closed {program with sceneTable := changed} then
      throw (IO.userError s!"accepted invalid Master operation at {scene}:{pc}: {repr op}")
  reject 1430 0 (.set ⟨.g,22⟩ (.lit 1))
  reject 1430 0 (.dialog ⟨.g,117⟩)
  reject 1430 0 (.set ⟨.f,0⟩ (.read ⟨.g,22⟩))
  reject 1430 545 (.nar none)
  reject 1430 545 (.test (.bin .eq (.read ⟨.g,117⟩) (.lit 0)) 547)
  for (scene,pc) in [(1430,539),(1430,542),(1430,546),(1430,547),(2508,170),(2513,97),(2513,96)] do
    reject scene pc (.event .epilogue)
  reject 2513 87 (.test (.bin .eq (.read ⟨.g,117⟩) (.lit 1)) 98)

def trueEndTests : IO Unit := do
  let rows := scene6803.code
  let replace := fun (changed : Array Instr) =>
    {program with sceneTable := program.sceneList.map fun sc =>
      if sc.id == 6803 then {sc with stream := .flat changed} else sc}
  let reject : String → Array Instr → IO Unit := fun label changed => do
    if TrueEnd.scene (replace changed) then
      throw (IO.userError s!"accepted invalid True End transition: {label}")
  unless TrueEnd.closed (replace rows) do throw (IO.userError "rejected the original True End scene")
  let extra := Scene.mk 99012 #[] (.flat #[⟨0,.set ⟨.g,34⟩ (.lit 1)⟩])
  if TrueEnd.closed {program with sceneTable := extra :: program.sceneList} then
    throw (IO.userError "accepted a second G34 writer")
  reject "G43 after the first epilogue narration" (rows.swapIfInBounds 87 91)
  reject "reversed G34 gate" (rows.set! 212 ⟨0,.test (.bin .ne (.read ⟨.g,34⟩) (.lit 0)) 217⟩)
  for (pc,label) in [(208,"missing G116"),(375,"missing G45"),(207,"unguarded repeat grant"),
      (209,"missing G123 increment"),(218,"lost post-grant interrupt")] do
    reject label (rows.set! pc ⟨0,.event .epilogue⟩)
  reject "G123 increment on repeat" (rows.set! 207 ⟨0,.test (.bin .eq (.read ⟨.g,116⟩) (.lit 0)) 209⟩)

def slotSceneTests (c : Catalog) (data : SaveData) : IO Unit := do
  let scenes := data.bindings.slotScenes
  let rows := SlotScenes.findings program c scenes
  unless rows.size == 1 && rows.all (·.status == "PASS") do
    throw (IO.userError s!"slot inventory: {rows.map fun r => (r.id,r.message)}")
  -- 2416 has no guide anchor. 4422 is called from April 22 under the
  -- route gate. 6426 and 7600 lose all and one alternative respectively.
  let changed := (scenes.filter (·.scene != 4999)).map fun row =>
    match row.scene with
    | 2416 => {row with sections := #["tomoyo"]}
    | 4422 => {row with sections := #["public/apr-22"]}
    | 6426 => {row with sections := #["nagisa"]}
    | 7600 => {row with sections := row.sections.pop}
    | _ => row
  let bad := {data with bindings := {data.bindings with slotScenes := changed}}
  let errors := saveBindingsFindings program c bad {}
  for scene in [2416,4422,4999,6426,7600] do
    unless errors.any (fun r => r.kind == "slotScene" && r.id == toString scene && r.status == "ERROR") do
      throw (IO.userError s!"accepted invalid slot binding for {scene} without a corpus")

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
  unless clearRows.size == 6 do
    throw (IO.userError s!"expected 6 saveClear rows (school, unlock, cycle, counter, spend, replay), got {clearRows.size}")
  for row in rows do
    unless row.status == "PASS" do
      throw (IO.userError s!"{row.kind} {row.id}: expected PASS, got {row.status}: {row.message}")

  -- Each invalid declaration must fail before replay evidence is consulted.
  let wrongDay := saveData.achievements.map fun a =>
    if a.kind == .prologue then {a with nodeId := some "apr15_0010"} else a
  let wrongFlags := saveData.bindings.events.map fun ev =>
    if ev.key == "Master" then {ev with both := some #[23,117]}
    else {ev with realLive := some #[]}
  let invalid := saveBindingsFindings program c
    {achievements := wrongDay, bindings := {saveData.bindings with events := wrongFlags}} {}
  for (kind,id) in [("steamAchievement","ACH_PROLOGUE/G101"), ("saveEvent","Master/G23"),
      ("saveEvent","Master/G117"), ("saveEvent","64HIT")] do
    unless invalid.any (fun r => r.kind == kind && r.id == id && r.status == "ERROR") do
      throw (IO.userError s!"accepted invalid {kind} {id} without a corpus")

  -- Keep the same orb inventory but swap two real award sites.
  let swap := fun (a : ClearAward) =>
    {a with flag := if a.flag == 3 then 5 else if a.flag == 5 then 3 else a.flag}
  let swapped := book.map fun ch => {ch with clearAwards := ch.clearAwards.map (·.map swap)}
  let swappedCatalog ← IO.ofExcept (catalog program swapped table)
  let badAwards := saveBindingsFindings program swappedCatalog saveData {}
  for flag in [3,5] do
    unless badAwards.any (fun r => r.kind == "saveClear" && r.id == s!"orb/G{flag}" && r.status == "ERROR") do
      throw (IO.userError s!"accepted swapped first-clear award G[{flag}] without a corpus")

  -- The End returns to the retry menu without reaching the Steam grant.
  let wrongBook := saveData.achievements.map fun a =>
    if a.id == "ACH_GAMEBOOK" then {a with targetId := some "apr20_0690"} else a
  unless (saveBindingsFindings program c {saveData with achievements := wrongBook} {}).any
      (fun r => r.id == "ACH_GAMEBOOK/G120" && r.status == "ERROR" &&
        r.message.startsWith "cannot certify the target card") do
    throw (IO.userError "accepted The End as the gamebook achievement")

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
  unless rowsBadOrbs.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_ALL_LIGHTS/G115" && r.status == "ERROR") do
    throw (IO.userError "did not reject mutated ACH_ALL_LIGHTS requiredOrbs (13 -> 12)")

  -- 8. Negative control 7: swap achievement IDs ACH_KYOU (G[106]) and ACH_TOMOYO (G[107])
  let swappedIds := saveData.achievements.map fun a =>
    if a.id == "ACH_KYOU" then { a with id := "ACH_TOMOYO" }
    else if a.id == "ACH_TOMOYO" then { a with id := "ACH_KYOU" }
    else a
  let rowsSwapIds := saveBindingsFindings program c { saveData with achievements := swappedIds } db
  unless rowsSwapIds.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_TOMOYO/G106" && r.status == "ERROR") do
    throw (IO.userError "did not reject swapped achievement ID ACH_TOMOYO on G[106]")
  unless rowsSwapIds.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_KYOU/G107" && r.status == "ERROR") do
    throw (IO.userError "did not reject swapped achievement ID ACH_KYOU on G[107]")

  -- 9. Missing witness vs contradiction: cardRuns > 0 && flagRuns == 0 must be EVIDENCE_GAP, not ERROR
  let cardOnlyDb : Corpus := { observations := #[#[.enter {}, .cards "fuuko" #["fuuko_1700"] 0]] }
  let rowsCardOnly := saveBindingsFindings program c saveData cardOnlyDb
  unless rowsCardOnly.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_FUKO/G104" && r.status == "EVIDENCE_GAP") do
    throw (IO.userError "expected EVIDENCE_GAP for ACH_FUKO/G104 when only fuuko_1700 was observed without G[104]")

  -- 10. Missing witness vs contradiction: requiredOrbs == 1 witnessed only at G[0] == 2 is EVIDENCE_GAP; at G[0] == 0 is ERROR
  let orbTwoDb : Corpus := { observations := #[#[.enter {}, .global 0 2, .global 114 1]] }
  let rowsOrbTwo := saveBindingsFindings program c saveData orbTwoDb
  unless rowsOrbTwo.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_FIRST_LIGHT/G114" && r.status == "EVIDENCE_GAP") do
    throw (IO.userError "expected EVIDENCE_GAP for ACH_FIRST_LIGHT/G114 when witnessed only at G[0] == 2")
  let orbZeroDb : Corpus := { observations := #[#[.enter {}, .global 0 0, .global 114 1]] }
  let rowsOrbZero := saveBindingsFindings program c saveData orbZeroDb
  unless rowsOrbZero.any (fun r => r.kind == "steamAchievement" && r.id == "ACH_FIRST_LIGHT/G114" && r.status == "ERROR") do
    throw (IO.userError "expected ERROR for ACH_FIRST_LIGHT/G114 when witnessed at G[0] == 0")

  -- 11. Negative control 8: drop all-achievements entry (must report ERROR rather than defaulting aggFlag)
  let noAggAchs := saveData.achievements.filter (·.kind != .allAchievements)
  let rowsNoAgg := saveBindingsFindings program c { saveData with achievements := noAggAchs } db
  unless rowsNoAgg.any (fun r => r.kind == "steamAchievement" && r.id == "all-achievements" && r.status == "ERROR") do
    throw (IO.userError "did not reject missing all-achievements entry")

  -- 12. Negative control 9: drop counter on hit64 event (must report ERROR rather than skipping)
  let noCounterEvents := saveData.bindings.events.map fun ev =>
    if ev.fact == "hit64" then { ev with counter := none } else ev
  let rowsNoCounter := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with events := noCounterEvents } } db
  unless rowsNoCounter.any (fun r => r.kind == "saveEvent" && r.id == "64HIT/counter" && r.status == "ERROR") do
    throw (IO.userError "did not reject missing counter on hit64 event")

  -- 13. Partial-corpus regression: observing G[1010] < 64 alongside tomoyo_0520 is EVIDENCE_GAP, not ERROR
  let partialCounterDb : Corpus := {
    observations := #[#[.enter {}, .cards "tomoyo" #["tomoyo_0520"] 0, .global 1010 10]]
  }
  let rowsPartialCounter := saveBindingsFindings program c saveData partialCounterDb
  unless rowsPartialCounter.any (fun r => r.kind == "saveEvent" && r.id == "64HIT/counter/G1010" && r.status == "EVIDENCE_GAP") do
    throw (IO.userError "expected EVIDENCE_GAP for 64HIT/counter/G1010 when corpus only witnesses G[1010] < 64 with tomoyo_0520")

  -- 14. Negative control 10: deleting 64HIT event or counter/spend/replay clears row produces ERROR
  let no64HitEvents := saveData.bindings.events.filter (·.key != "64HIT")
  let rowsNo64Hit := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with events := no64HitEvents } } db
  unless rowsNo64Hit.any (fun r => r.kind == "saveEvent" && r.id == "64HIT" && r.status == "ERROR") do
    throw (IO.userError "did not reject deleted 64HIT event")

  let noCounterClear := saveData.bindings.clears.filter (·.kind != .counter)
  let rowsNoCounterClear := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with clears := noCounterClear } } db
  unless rowsNoCounterClear.any (fun r => r.kind == "saveClear" && r.id == "counter" && r.status == "ERROR") do
    throw (IO.userError "did not reject deleted counter clear entry")

  let noSpendClear := saveData.bindings.clears.filter (·.kind != .spend)
  let rowsNoSpendClear := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with clears := noSpendClear } } db
  unless rowsNoSpendClear.any (fun r => r.kind == "saveClear" && r.id == "spend" && r.status == "ERROR") do
    throw (IO.userError "did not reject deleted spend clear entry")

  let noReplayClear := saveData.bindings.clears.filter (·.replay != some true)
  let rowsNoReplayClear := saveBindingsFindings program c
    { saveData with bindings := { saveData.bindings with clears := noReplayClear } } db
  unless rowsNoReplayClear.any (fun r => r.kind == "saveClear" && r.id == "replay" && r.status == "ERROR") do
    throw (IO.userError "did not reject deleted replay clear entry")

  IO.println s!"{achRows.size} Steam achievements, {targetRows.size} targets, {eventRows.size} events, and {clearRows.size} clear metadata checks verified; all negative controls rejected."

end Clannad.Verify
