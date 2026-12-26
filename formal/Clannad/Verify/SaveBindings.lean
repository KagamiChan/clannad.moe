import Clannad.RapCounter
import Clannad.AchievementRoute
import Clannad.AutoDag
import Clannad.SaveProgress
import Clannad.SchoolArchive
import Clannad.Verify.Task

namespace Clannad.Verify
open Lean Guide

/-- RealLive-only save flags omitted from Steam Siglus bytecode (`G[16]` for
`fujibayashi_0490` and `G[17]` for `gunfight_0760`). -/
def realLiveOnlyTargetFlags : Array (String × Nat) := #[
  ("fujibayashi_0490", 16),
  ("gunfight_0760", 17)
]

private def isRealLiveOnlyTargetFlag (targetId : String) (flag : Nat) : Bool :=
  realLiveOnlyTargetFlags.contains (targetId, flag)

/-- Audited Steam app `324160` (build `6751983`) achievement API names indexed
by Siglus global flag `G[101..122]` (`@アチーブメント(flag - 100)`).
The scene scripts (`SceneZH.pck`) address achievements only by integer slot
`G[101..122]`; string API names are bound in the Steamworks app schema. -/
def steamAchievementIds : Array (Nat × String) := #[
  (101, "ACH_PROLOGUE"),
  (102, "ACH_SCENARIO_CLEAR"),
  (103, "ACH_NAGISA"),
  (104, "ACH_FUKO"),
  (105, "ACH_KOTOMI"),
  (106, "ACH_KYOU"),
  (107, "ACH_TOMOYO"),
  (108, "ACH_YUKINE"),
  (109, "ACH_MISAE"),
  (110, "ACH_MEI"),
  (111, "ACH_KAPPEI"),
  (112, "ACH_KOUMURA"),
  (113, "ACH_RYOU"),
  (114, "ACH_FIRST_LIGHT"),
  (115, "ACH_ALL_LIGHTS"),
  (116, "ACH_TRUE_END"),
  (117, "ACH_FUKO_MASTER"),
  (118, "ACH_TOMOYO_FINAL_WEAPON"),
  (119, "ACH_FURUKAWA_BAKERS"),
  (120, "ACH_GAMEBOOK"),
  (121, "ACH_JET_SAITOU"),
  (122, "ACH_SUNOHARA_BADEND")
]

private def steamAchievementId? (flag : Nat) : Option String :=
  (steamAchievementIds.find? (·.1 == flag)).map (·.2)

/-- Read-only summary of one Steam achievement guarded write-site in a scene. -/
private structure AchievementSite where
  scene : Nat
  pc : Nat
  flag : Nat
  deriving BEq, Repr, Inhabited

/-- Check the exact Steam achievement unlock block at `code[pc]`:
  `test (G[flag] == 0)`
  `set G[flag] 1`
  `set G[aggCounter] (G[aggCounter] + 1)`
  `test (G[aggCounter] == totalOthers)`
  `set G[aggFlag] 1` -/
private def isAchievementBlock (code : Array Instr) (pc flag aggCounter aggFlag totalOthers : Nat) : Bool :=
  if h : 1 ≤ pc ∧ pc + 3 < code.size then
    let guardOk := match code[pc - 1].op with
      | .test (.bin .eq (.read s) (.lit 0)) _ => s == ⟨.g, flag⟩
      | _ => false
    let setOk := code[pc].op == .set ⟨.g, flag⟩ (.lit 1)
    let incOk := code[pc + 1].op == .set ⟨.g, aggCounter⟩ (.bin .add (.read ⟨.g, aggCounter⟩) (.lit 1))
    let aggGuardOk := match code[pc + 2].op with
      | .test (.bin .eq (.read s) (.lit n)) _ => s == ⟨.g, aggCounter⟩ && n == Int.ofNat totalOthers
      | _ => false
    let aggSetOk := code[pc + 3].op == .set ⟨.g, aggFlag⟩ (.lit 1)
    guardOk && setOk && incOk && aggGuardOk && aggSetOk
  else false

/-- Index global assignments once in scene/PC order. Retain the original
code for guarded blocks, including when two scene records share an ID. -/
private abbrev FlagWrites := Std.HashMap Nat (Array (Cursor × Array Instr))

private def indexWrites (p : Program) : FlagWrites := Id.run do
  let mut writes : FlagWrites := {}
  for scene in p.scenes do
    let code := scene.code
    for h : pc in [:code.size] do
      let .set ⟨.g, flag⟩ _ := code[pc].op | continue
      writes := writes.alter flag fun old => some ((old.getD #[]).push (⟨scene.id, pc⟩, code))
  return writes

private def flagOneWriteSites (writes : FlagWrites) (flag : Nat) : Array Cursor :=
  (writes[flag]?.getD #[]).filterMap fun (pos, code) =>
    if code[pos.pc]!.op == .set ⟨.g, flag⟩ (.lit 1) then some pos else none

private def guardedAchievementSites (writes : FlagWrites) (flag aggCounter aggFlag totalOthers : Nat) :
    Array Cursor :=
  (writes[flag]?.getD #[]).filterMap fun (pos, code) =>
    if isAchievementBlock code pos.pc flag aggCounter aggFlag totalOthers then some pos else none

/-- Collect all `G[aggCounter]` write-sites and inspect whether each is a valid
achievement increment feeding `G[aggFlag]`. -/
private def inspectAggregateSites (p : Program) (aggCounter aggFlag totalOthers : Nat) :
    Except String (Array AchievementSite × Array Cursor) := do
  let mut incSites : Array AchievementSite := #[]
  let mut aggSites : Array Cursor := #[]
  let counterSlot : Slot := ⟨.g, aggCounter⟩
  let aggSlot : Slot := ⟨.g, aggFlag⟩
  for scene in p.scenes do
    let code := scene.code
    for pc in [:code.size] do
      match code[pc]!.op with
      | .set dst val =>
        if dst == aggSlot then
          if val != .lit 1 then
            throw s!"scene {scene.id} pc {pc}: G[{aggFlag}] written with non-1 value"
          aggSites := aggSites.push ⟨scene.id, pc⟩
        if dst == counterSlot then
          unless val == .bin .add (.read counterSlot) (.lit 1) do
            throw s!"scene {scene.id} pc {pc}: G[{aggCounter}] modified by non-increment expression"
          unless pc >= 2 && pc + 2 < code.size do
            throw s!"scene {scene.id} pc {pc}: G[{aggCounter}] increment missing surrounding achievement block"
          let .set prevDst (.lit 1) := code[pc - 1]!.op
            | throw s!"scene {scene.id} pc {pc}: G[{aggCounter}] increment not preceded by achievement flag write"
          unless prevDst.bank == .g do
            throw s!"scene {scene.id} pc {pc}: G[{aggCounter}] preceded by non-G register write"
          unless isAchievementBlock code (pc - 1) prevDst.index aggCounter aggFlag totalOthers do
            throw s!"scene {scene.id} pc {pc}: G[{prevDst.index}] block does not match guarded aggregate pattern"
          incSites := incSites.push ⟨scene.id, pc - 1, prevDst.index⟩
      | _ => pure ()
  return (incSites, aggSites)

/-- Check that every `.call 9079 0` in the program is preceded within a short
local window by incrementing `G[0]` (`G[0] := G[0] + 1`). -/
private def allOrbGainCallsIncrementG0 (p : Program) : Except String Nat := do
  let mut calls := 0
  let g0 : Slot := ⟨.g, 0⟩
  for scene in p.scenes do
    let code := scene.code
    for pc in [:code.size] do
      if code[pc]!.op == .call 9079 0 then
        calls := calls + 1
        let start := if pc >= 6 then pc - 6 else 0
        let mut foundInc := false
        for j in [start:pc] do
          if code[j]!.op == .set g0 (.bin .add (.read g0) (.lit 1)) then
            foundInc := true
        unless foundInc do
          throw s!"scene {scene.id} pc {pc}: call 9079 0 without preceding G[0] increment"
  if calls == 0 then throw "no call 9079 0 found in program"
  return calls

/-- Check whether `expr` reads the given slot anywhere. -/
private def exprReadsSlot (slot : Slot) : Expr → Bool
  | .lit _ => false
  | .read s => s == slot
  | .bin _ a b => exprReadsSlot slot a || exprReadsSlot slot b

/-- Extract all `G[f] == 1` conjuncts from an expression. -/
private def extractEqOneGFlags (e : Expr) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for term in conjuncts e do
    match term with
    | .bin .eq (.read ⟨.g, f⟩) (.lit 1) =>
      unless out.contains f do out := out.push f
    | _ => pure ()
  return out.qsort (· < ·)

private structure SaveCorpusScan where
  cardRuns : Std.HashMap String Nat := {}
  flagOneRuns : Std.HashMap Nat Nat := {}
  flagOneWithCard : Std.HashMap (Nat × String) Nat := {}
  flagWriteCount : Std.HashMap Nat Nat := {}
  flagMaxWritten : Std.HashMap Nat Int := {}
  counterWithCard : Std.HashMap (Nat × String) Int := {}
  orbAchG0Values : Std.HashMap Nat (Array Int) := {}
  spendEnabledValues : Std.HashMap (Nat × Nat) (Array Int) := {}
  deriving Inhabited

/-- Single pass over `db.observations` collecting per-run co-occurrence of
watched guide cards, persistent flag writes, counter maxima, orb counts at
achievement unlock, and spend-flag values at enabled-orb unlock. -/
private def scanSaveCorpus (watchedCards : Std.HashSet String)
    (watchedOneFlags : Std.HashSet Nat)
    (watchedCounters : Std.HashSet Nat)
    (orbAchFlags : Std.HashSet Nat)
    (spendPairs : Array (Nat × Nat))
    (db : Corpus) : SaveCorpusScan := Id.run do
  let mut scan : SaveCorpusScan := {}
  -- Only orb and spend checks read the register file. All other claims
  -- consume write events directly, including repeated writes of one value.
  let mut spendTargets : Std.HashMap Nat (Array Nat) := {}
  let mut live : Std.HashSet Nat := {0}
  for (spFlag, enFlag) in spendPairs do
    live := live.insert spFlag
    spendTargets := spendTargets.alter enFlag fun old => some ((old.getD #[]).push spFlag)
  let flushRun := fun (scan : SaveCorpusScan)
      (cards : Std.HashSet String)
      (ones : Std.HashSet Nat)
      (counters : Std.HashMap Nat Int) => Id.run do
    let mut s := scan
    for cid in cards do
      s := { s with cardRuns := s.cardRuns.insert cid ((s.cardRuns[cid]?.getD 0) + 1) }
    for f in ones do
      s := { s with flagOneRuns := s.flagOneRuns.insert f ((s.flagOneRuns[f]?.getD 0) + 1) }
      for cid in cards do
        let key := (f, cid)
        s := { s with flagOneWithCard := s.flagOneWithCard.insert key ((s.flagOneWithCard[key]?.getD 0) + 1) }
    for (cf, maxVal) in counters do
      for cid in cards do
        let key := (cf, cid)
        let next := match s.counterWithCard[key]? with
          | some prev => max prev maxVal
          | none => maxVal
        s := { s with counterWithCard := s.counterWithCard.insert key next }
    return s
  for events in db.observations do
    let mut regs : Store := {}
    let mut runCards : Std.HashSet String := {}
    let mut runOnes : Std.HashSet Nat := {}
    let mut runCounters : Std.HashMap Nat Int := {}
    let mut inRun := false
    for ev in events do
      match ev with
      | .enter initRegs =>
        if inRun then
          scan := flushRun scan runCards runOnes runCounters
        regs := initRegs
        runCards := {}
        runOnes := {}
        runCounters := {}
        inRun := true
      | .cards _ ids _ =>
        inRun := true
        for id in ids do
          if watchedCards.contains id then
            runCards := runCards.insert id
      | .global flag value =>
        inRun := true
        if live.contains flag then regs := regs.write ⟨.g, flag⟩ value
        if watchedOneFlags.contains flag && value == 1 then
          runOnes := runOnes.insert flag
        if watchedCounters.contains flag then
          scan := { scan with
            flagWriteCount := scan.flagWriteCount.insert flag ((scan.flagWriteCount[flag]?.getD 0) + 1)
            flagMaxWritten := scan.flagMaxWritten.insert flag (match scan.flagMaxWritten[flag]? with
              | some prev => max prev value
              | none => value) }
          let nextRun := match runCounters[flag]? with
            | some prev => max prev value
            | none => value
          runCounters := runCounters.insert flag nextRun
        if orbAchFlags.contains flag && value == 1 then
          let g0 := regs.read ⟨.g, 0⟩
          scan := { scan with orbAchG0Values := scan.orbAchG0Values.insert flag ((scan.orbAchG0Values[flag]?.getD #[]).push g0) }
        if value == 1 then
          for spFlag in spendTargets[flag]?.getD #[] do
            let spVal := regs.read ⟨.g, spFlag⟩
            let key := (spFlag, flag)
            scan := { scan with spendEnabledValues := scan.spendEnabledValues.insert key ((scan.spendEnabledValues[key]?.getD #[]).push spVal) }
      | _ => pure ()
    if inRun then
      scan := flushRun scan runCards runOnes runCounters
  return scan

private def checkCoOccurrence (scan : SaveCorpusScan) (flag : Nat) (nodeId : String)
    (requireExactFlagScope : Bool) : Except (Bool × String) Nat := do
  let joint := scan.flagOneWithCard[(flag, nodeId)]?.getD 0
  let flagRuns := scan.flagOneRuns[flag]?.getD 0
  let cardRuns := scan.cardRuns[nodeId]?.getD 0
  if joint == 0 then
    if flagRuns > 0 then
      throw (true, s!"unlock-path mismatch: G[{flag}] := 1 ({flagRuns} run(s)) and {nodeId} ({cardRuns} run(s)) never co-occurred in the same run")
    else if cardRuns > 0 then
      throw (false, s!"no checked run witnessed G[{flag}] := 1 (observed {nodeId} in {cardRuns} run(s))")
    else
      throw (false, s!"no checked run witnessed G[{flag}] := 1 or {nodeId}")
  if requireExactFlagScope && flagRuns > joint then
    throw (true, s!"G[{flag}] := 1 was written in {flagRuns - joint} run(s) without observing {nodeId}")
  return joint

private def coOccurrenceFinding (kind id : String) (okMsg : Nat → String)
    (res : Except (Bool × String) Nat) : Finding :=
  match res with
  | .ok n => finding kind id "PASS" (okMsg n) none
  | .error (true, msg) => finding kind id "ERROR" msg none
  | .error (false, msg) => finding kind id "EVIDENCE_GAP" msg none

/-- Intra-scene reachability from `menuPc + 1` to `targetPc` with the menu
result slot fixed to `chosenOpt`. Follows `.test` branches on `menuSlot`
deterministically, branches both ways on other tests, and stops at any later
`.menu` overwriting `menuSlot` or at scene exits. -/
private def optionReachesSite (code : Array Instr) (menuPc : Nat) (menuSlot : Slot)
    (chosenOpt : Int) (targetPc : Nat) : Bool := Id.run do
  let n := code.size
  if menuPc + 1 >= n || targetPc >= n then return false
  let mut visited : Array Bool := Array.mkArray n false
  let mut stack : Array Nat := #[menuPc + 1]
  while !stack.isEmpty do
    let pc := stack.back!
    stack := stack.pop
    if pc == targetPc then return true
    if pc >= n || visited[pc]! then continue
    visited := visited.set! pc true
    match code[pc]!.op with
    | .go dst =>
      stack := stack.push dst
    | .test (.bin .eq (.read s) (.lit v)) falseDst =>
      if s == menuSlot then
        if chosenOpt == v then stack := stack.push (pc + 1)
        else stack := stack.push falseDst
      else
        stack := stack.push (pc + 1)
        stack := stack.push falseDst
    | .test (.bin .ne (.read s) (.lit v)) falseDst =>
      if s == menuSlot then
        if chosenOpt != v then stack := stack.push (pc + 1)
        else stack := stack.push falseDst
      else
        stack := stack.push (pc + 1)
        stack := stack.push falseDst
    | .test _ falseDst =>
      stack := stack.push (pc + 1)
      stack := stack.push falseDst
    | .menu s _ =>
      if s != menuSlot then stack := stack.push (pc + 1)
    | .set s _ =>
      if s != menuSlot then stack := stack.push (pc + 1)
    | .ret | .jump _ _ | .returnmenu => pure ()
    | _ =>
      stack := stack.push (pc + 1)
  return false

/-- Verify that an option node `tid` directly controls `site` in the same scene:
`site.pc` is reachable from `tid`'s menu when `tid`'s option index is chosen,
and unreachable for every other option index of that menu. -/
private def verifyOptionControlsAchievement (p : Program) (c : Catalog) (tid : String)
    (flag : Nat) (site : Cursor) : Except String Nat := do
  let goals := c.goals[tid]?.getD #[]
  let some scene := p.scenes.find? (·.id == site.scene)
    | throw s!"missing scene {site.scene}"
  let code := scene.code
  for g in goals do
    if g.cursor.scene == site.scene && g.cursor.pc < site.pc then
      if let some (.choose optIdx) := g.action then
        if let .menu menuSlot opts := code[g.cursor.pc]!.op then
          if optIdx < opts.size then
            let reachesChosen := optionReachesSite code g.cursor.pc menuSlot (Int.ofNat optIdx) site.pc
            let reachesOther := (Array.range opts.size).any fun other =>
              other != optIdx && optionReachesSite code g.cursor.pc menuSlot (Int.ofNat other) site.pc
            if reachesChosen && !reachesOther then
              return g.cursor.pc
  throw s!"option {tid} does not uniquely control G[{flag}] write-site scene {site.scene}:{site.pc}"

private def verifySteamAchievements (writes : FlagWrites) (p : Program) (c : Catalog) (saveData : Guide.SaveData)
    (scan : SaveCorpusScan) : Array Finding := Id.run do
  let mut rows : Array Finding := #[]
  let achs := saveData.achievements
  let aggEntries := achs.filter (·.kind == .allAchievements)
  let otherEntries := achs.filter (·.kind != .allAchievements)
  if aggEntries.size != 1 then
    rows := rows.push (finding "steamAchievement" "all-achievements" "ERROR"
      s!"expected exactly 1 all-achievements entry, found {aggEntries.size}" none)
    return rows
  let aggFlag := aggEntries[0]!.flag
  let aggCounter := 123
  let totalOthers := otherEntries.size
  for a in achs do
    let rowId := s!"{a.id}/G{a.flag}"
    let expectedId? := steamAchievementId? a.flag
    if let some expectedId := expectedId? then
      if a.id != expectedId then
        rows := rows.push (finding "steamAchievement" rowId "ERROR"
          s!"achievement ID {a.id} does not match audited Steam app 324160 binding {expectedId} for G[{a.flag}]" none)
        continue
    let pushChecked := fun (rows : Array Finding) (row : Finding) =>
      if row.status == "PASS" && expectedId?.isNone then
        rows.push (finding "steamAchievement" rowId "EVIDENCE_GAP"
          s!"no audited Steamworks achievement ID binding for G[{a.flag}]" none)
      else
        rows.push row
    if AchievementCard.required a.flag || a.flag == 118 || a.flag == 121 then
      let certified := fun id =>
        let cards := sitesFor c id
        match a.flag with
        | 118 => AchievementRoute.checkCombo p cards (writeOnlySites p c id)
        | 121 => AchievementRoute.checkJet p cards
        | flag => AchievementCard.check p cards flag
      unless a.kind == .target && a.targetId.any certified do
        rows := rows.push (finding "steamAchievement" rowId "ERROR"
          s!"cannot certify the target card for G[{a.flag}]" none)
        continue
    match a.kind with
    | .prologue =>
      match a.nodeId with
      | none =>
        rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" "prologue achievement missing nodeId" none)
      | some nid =>
        if !c.nodes.contains nid then
          rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" s!"unknown guide node {nid}" none)
        else
          let sites := guardedAchievementSites writes a.flag aggCounter aggFlag totalOthers
          if sites.size != 1 then
            rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
              s!"expected 1 guarded write-site for G[{a.flag}], found {sites.size}" none)
          else
            let site := sites[0]!
            rows := pushChecked rows (coOccurrenceFinding "steamAchievement" rowId
              (fun n => s!"verified guarded write-site scene {site.scene}:{site.pc} and {n} joint run(s) with {nid}")
              (checkCoOccurrence scan a.flag nid true))
    | .target =>
      match a.targetId with
      | none =>
        rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" "target achievement missing targetId" none)
      | some tid =>
        if !c.nodes.contains tid then
          rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" s!"unknown guide target {tid}" none)
        else
          let sites := guardedAchievementSites writes a.flag aggCounter aggFlag totalOthers
          if sites.size != 1 then
            rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
              s!"expected 1 guarded write-site for G[{a.flag}], found {sites.size}" none)
          else
            let site := sites[0]!
            match checkCoOccurrence scan a.flag tid false with
            | .ok n =>
              rows := pushChecked rows (finding "steamAchievement" rowId "PASS"
                s!"verified guarded write-site scene {site.scene}:{site.pc} and {n} joint run(s) with {tid}" none)
            | .error (isErr, msg) =>
              let isOptionTarget := (c.nodes[tid]?.map (·.kind)) == some "option"
              let flagRuns := scan.flagOneRuns[a.flag]?.getD 0
              let cardRuns := scan.cardRuns[tid]?.getD 0
              if isOptionTarget && flagRuns == 0 && cardRuns > 0 then
                match verifyOptionControlsAchievement p c tid a.flag site with
                | .error cfgMsg =>
                  rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" cfgMsg none)
                | .ok menuPc =>
                  rows := pushChecked rows (finding "steamAchievement" rowId "PASS"
                    s!"verified guarded write-site scene {site.scene}:{site.pc} uniquely controlled by option {tid} (menu scene {site.scene}:{menuPc}, {cardRuns} run(s))" none)
              else
                rows := pushChecked rows (finding "steamAchievement" rowId (if isErr then "ERROR" else "EVIDENCE_GAP") msg none)
    | .orbs =>
      match a.requiredOrbs with
      | none =>
        rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" "orb achievement missing requiredOrbs" none)
      | some req =>
        if req == 0 then
          rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" "requiredOrbs must be positive" none)
        else
          let sites := guardedAchievementSites writes a.flag aggCounter aggFlag totalOthers
          let in9079 := sites.filter (·.scene == 9079)
          if sites.size != 1 || in9079.size != 1 then
            rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
              s!"expected 1 guarded write-site for G[{a.flag}] in seen9079, found {sites.size} ({in9079.size} in seen9079)" none)
          else
            let site := in9079[0]!
            let some scene9079 := p.scenes.find? (·.id == 9079)
              | do
                rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" "missing scene 9079" none)
                continue
            let code := scene9079.code
            if req == 1 then
              match allOrbGainCallsIncrementG0 p with
              | .error msg =>
                rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" msg none)
              | .ok callCount =>
                -- Ensure this site is NOT gated by a higher exact-orb equality test.
                let higherGuard := site.pc >= 2 && match code[site.pc - 2]!.op with
                  | .test (.bin .eq (.read ⟨.g, 0⟩) (.lit n)) _ => n > 1
                  | _ => false
                if higherGuard then
                  rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
                    s!"G[{a.flag}] in seen9079 is guarded by G[0] > 1, contradicting requiredOrbs=1" none)
                else
                  let g0s := scan.orbAchG0Values[a.flag]?.getD #[]
                  if g0s.isEmpty then
                    rows := pushChecked rows (finding "steamAchievement" rowId "EVIDENCE_GAP"
                      s!"no checked run witnessed G[{a.flag}] := 1 in seen9079" none)
                  else if g0s.any (· < 1) then
                    rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
                      s!"G[{a.flag}] := 1 witnessed with G[0] < 1" none)
                  else if !g0s.contains 1 then
                    rows := pushChecked rows (finding "steamAchievement" rowId "EVIDENCE_GAP"
                      s!"G[{a.flag}] := 1 witnessed with G[0] >= 1, but never witnessed at G[0] == 1" none)
                  else
                    rows := pushChecked rows (finding "steamAchievement" rowId "PASS"
                      s!"verified seen9079:{site.pc} ({callCount} orb-gain callers) and {g0s.size} unlock witness(es) including G[0]==1" none)
            else
              let guardOk := site.pc >= 2 && match code[site.pc - 2]!.op with
                | .test (.bin .eq (.read ⟨.g, 0⟩) (.lit n)) _ => n == Int.ofNat req
                | _ => false
              if !guardOk then
                rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
                  s!"seen9079:{site.pc} missing exact G[0] == {req} guard for G[{a.flag}]" none)
              else
                let g0s := scan.orbAchG0Values[a.flag]?.getD #[]
                if g0s.isEmpty then
                  rows := pushChecked rows (finding "steamAchievement" rowId "EVIDENCE_GAP"
                    s!"no checked run witnessed G[{a.flag}] := 1 with G[0] == {req}" none)
                else if g0s.any (· != Int.ofNat req) then
                  rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
                    s!"G[{a.flag}] := 1 witnessed with G[0] != {req}" none)
                else
                  rows := pushChecked rows (finding "steamAchievement" rowId "PASS"
                    s!"verified seen9079:{site.pc} guard G[0]=={req} and {g0s.size} unlock witness(es)" none)
    | .allAchievements =>
      match inspectAggregateSites p aggCounter a.flag totalOthers with
      | .error msg =>
        rows := pushChecked rows (finding "steamAchievement" rowId "ERROR" msg none)
      | .ok (incSites, aggSites) =>
        let declaredFlags := (otherEntries.map (·.flag)).qsort (· < ·)
        let vmFlags := (incSites.map (·.flag)).qsort (· < ·)
        let distinctScenes := (aggSites.foldl (fun (s : Std.HashSet Nat) pos => s.insert pos.scene) {}).size
        let sitesIn9079 := (aggSites.filter (·.scene == 9079)).size
        if aggSites.size != totalOthers then
          rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
            s!"expected {totalOthers} G[{a.flag}] write-sites, found {aggSites.size}" none)
        else if incSites.size != totalOthers || vmFlags != declaredFlags then
          rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
            s!"G[{aggCounter}] increment flags {vmFlags} do not match declared achievements {declaredFlags}" none)
        else if distinctScenes != 20 || sitesIn9079 != 2 then
          rows := pushChecked rows (finding "steamAchievement" rowId "ERROR"
            s!"expected 20 distinct scenes (2 sites in seen9079), found {distinctScenes} scenes ({sitesIn9079} in seen9079)" none)
        else
          rows := pushChecked rows (finding "steamAchievement" rowId "PASS"
            s!"verified all {aggSites.size} G[{a.flag}] write-sites across {distinctScenes} scenes (2 in seen9079) with guard G[{aggCounter}]=={totalOthers}" none)
  return rows

private def verifySaveTargets (writes : FlagWrites) (c : Catalog) (saveData : Guide.SaveData)
    (scan : SaveCorpusScan) : Array Finding := Id.run do
  let mut rows : Array Finding := #[]
  for t in saveData.bindings.targets do
    if !c.nodes.contains t.id then
      rows := rows.push (finding "saveTarget" t.id "ERROR" s!"unknown guide target {t.id}" none)
      continue
    for f in t.both.getD #[] do
      let rowId := s!"{t.id}/G{f}"
      let sites := flagOneWriteSites writes f
      if sites.isEmpty then
        rows := rows.push (finding "saveTarget" rowId "ERROR" s!"no VM write-site setting G[{f}] := 1" none)
      else
        rows := rows.push (coOccurrenceFinding "saveTarget" rowId
          (fun n => s!"verified G[{f}] := 1 ({sites.size} site(s)) and {n} exact joint run(s) with {t.id}")
          (checkCoOccurrence scan f t.id true))
    if t.steam == some true then
      let rowId := s!"{t.id}/steam"
      match saveData.achievements.find? (fun a => a.kind == .target && a.targetId == some t.id) with
      | none =>
        rows := rows.push (finding "saveTarget" rowId "ERROR"
          s!"target {t.id} has steam=true without a matching target achievement in steam-achievements.json" none)
      | some a =>
        let sites := flagOneWriteSites writes a.flag
        if sites.isEmpty then
          rows := rows.push (finding "saveTarget" rowId "ERROR"
            s!"no VM write-site setting Steam flag G[{a.flag}] := 1" none)
        else
          rows := rows.push (coOccurrenceFinding "saveTarget" rowId
            (fun n => s!"verified Steam target flag G[{a.flag}] ({a.id}) with {n} joint run(s)")
            (checkCoOccurrence scan a.flag t.id false))
    for f in t.realLive.getD #[] do
      let rowId := s!"{t.id}/realLive/G{f}"
      let sites := (writes[f]?.getD #[]).map Prod.fst
      if isRealLiveOnlyTargetFlag t.id f then
        if !sites.isEmpty then
          rows := rows.push (finding "saveTarget" rowId "ERROR"
            s!"RealLive-only flag G[{f}] unexpectedly appeared in Steam VM ({sites.size} write-site(s))" none)
        else
          rows := rows.push (finding "saveTarget" rowId "PASS"
            s!"excluded RealLive-only flag G[{f}] (confirmed 0 write-sites in Steam bytecode)" none)
      else
        if sites.isEmpty then
          rows := rows.push (finding "saveTarget" rowId "ERROR"
            s!"undeclared RealLive-only flag G[{f}] has 0 write-sites in Steam bytecode" none)
        else
          rows := rows.push (coOccurrenceFinding "saveTarget" rowId
            (fun n => s!"verified RealLive flag G[{f}] with {n} joint run(s)")
            (checkCoOccurrence scan f t.id true))
  return rows

/-- Find the max-update counter site where `G[counterFlag]` is updated from
some register `src` under guard `G[counterFlag] < src`, and check that `steamFlag`
in the same scene is guarded by `threshold <= src`. -/
private def verifyEventCounterInVM (writes : FlagWrites) (counterFlag steamFlag : Nat) (expectedMin : Nat) :
    Except String (Nat × Nat × Slot) := do
  let counterSlot : Slot := ⟨.g, counterFlag⟩
  let mut found : Option (Nat × Nat × Slot) := none
  for (pos, code) in writes[counterFlag]?.getD #[] do
    let pc := pos.pc
    if pc == 0 then continue
    let .set _ (.read src) := code[pc]!.op | continue
    let .test (.bin .lt (.read gSlot) (.read src')) _ := code[pc - 1]!.op | continue
    unless gSlot == counterSlot && src' == src do continue
    -- Verify steamFlag write in the same scene is guarded by `expectedMin <= src`.
    let mut steamWritePc : Option Nat := none
    for j in [:code.size] do
      if code[j]!.op == .set ⟨.g, steamFlag⟩ (.lit 1) then
        steamWritePc := some j
    let some swPc := steamWritePc
      | throw s!"scene {pos.scene}: counter G[{counterFlag}] updated from {repr src}, but Steam flag G[{steamFlag}] not written in scene"
    let searchStart := swPc - 8
    let mut thresholdFound : Option Int := none
    for j in [searchStart:swPc] do
      match code[j]!.op with
      | .test (.bin .le (.lit n) (.read r)) _
      | .test (.bin .ge (.read r) (.lit n)) _ =>
        if r == src then thresholdFound := some n
      | _ => pure ()
    match thresholdFound with
    | none =>
      throw s!"scene {pos.scene}: missing threshold guard on {repr src} before G[{steamFlag}] := 1"
    | some n =>
      if n != Int.ofNat expectedMin then
        throw s!"scene {pos.scene}: VM threshold {n} on {repr src} does not match declared minimum {expectedMin}"
      found := some (pos.scene, pc, src)
  match found with
  | some info => return info
  | none => throw s!"no max-update counter site found for G[{counterFlag}] in VM"

private abbrev SaveCheck := Except (String × String)

private def invalidSave {α : Type} (msg : String) : SaveCheck α := throw ("ERROR", msg)
private def missingSave {α : Type} (msg : String) : SaveCheck α := throw ("EVIDENCE_GAP", msg)

/-- One rank unit per advance, plus the final boundary inspection.
    A permitted external answer starts a new segment exactly once. -/
private def inspections (s : State) := AutoDag.rank AutoDag.certificate s + 1

/-- Follow only VM-driven steps. Never answer another menu to complete the
claimed automatic effect. -/
def advanceUntil (p : Program) (start : State) (stop : Cursor) : SaveCheck State := do
  let mut s := start
  for _ in [:inspections start] do
    if s.cursor == some stop then return s
    let some next := transition p s .advance
      | invalidSave s!"input or title before {stop.scene}:{stop.pc}"
    s := next
  missingSave s!"automatic rank exceeded before {stop.scene}:{stop.pc}"

private def pairedChoice (p : Program) (c : Catalog) (id : String) : SaveCheck (Cursor × Nat × Nat) := do
  let #[site] := c.goals[id]?.getD #[] | invalidSave s!"expected a single choice at {id}"
  let some (.choose pick) := site.action | invalidSave s!"expected a menu choice at {id}"
  let some (.menu _ opts) := (p.fetch site.cursor).map Instr.op | invalidSave s!"no menu at {id}"
  unless opts.size == 2 && pick < 2 do invalidSave s!"expected two options at {id}"
  return (site.cursor, pick, 1-pick)

/-- The route already binds each earlier choice to an arm in the combo.
Resolve those arms independently of the text and measure the counter between
each branch instruction and its rejoin point. -/
private def comboGates (p : Program) (c : Catalog) (target : String) :
    SaveCheck (String × Array (Cursor × Expr × Cursor)) := do
  let some ch := c.sectionsByNode[target]?.bind (c.chapters[·]?) | invalidSave s!"unknown combo {target}"
  let #[edge] := ch.edges.filter (·.to == target) | invalidSave "expected one combo activation choice"
  let some (.choices groups (some prior) _ _) := c.nodes[target]?.bind (·.targetRule)
    | invalidSave "expected combo choice groups and prior clear"
  let mut gates : Array (Cursor × Expr × Cursor) := #[]
  for group in groups do
    let mut sites := #[]
    for id in group do
      let refs := ch.nodes.filter fun n => n.choiceRef.any (·.nodeId == id)
      let #[arm] := (refs.flatMap fun n => c.goals[n.id]?.getD #[]).filter (·.branch.any (·.2))
        | invalidSave s!"no unique positive combo branch for {id}"
      unless sites.contains arm.cursor do sites := sites.push arm.cursor
    let #[pos] := sites | invalidSave s!"choices {group} must control the same bonus"
    let some (.test expr endPc) := (p.fetch pos).map Instr.op
      | invalidSave s!"missing combo test for {group}"
    unless endPc > pos.pc do invalidSave "expected a forward bonus branch"
    gates := gates.push (pos,expr,{pos with pc := endPc})
  unless gates.any (fun (_,e,_) => exprReadsSlot ⟨.g,prior⟩ e) do
    invalidSave s!"no bonus reads prior clear G[{prior}]"
  return (edge.fromId, gates)

private def verifyCombo (p : Program) (c : Catalog) (db : Corpus) (target : String)
    (ctr : SaveCounter) (score : Slot) (record : Cursor) : SaveCheck String := do
  let (activation, gates) ← comboGates p c target
  let mut earned := Array.mkArray gates.size false
  let mut skipped := Array.mkArray gates.size false
  let mut pairs := 0
  let bonus := Int.ofNat ctr.bonus
  if bonus == 0 then invalidSave "empty combo bonus"
  for id in #[ctr.recordChoice, activation] do
    let (menu, pick, other) ← pairedChoice p c id
    let starts := db.atSite menu
    if starts.isEmpty then missingSave s!"no legal combo choice at {id}"
    for path in starts do
      let start := path.state
      let some chosen := transition p start (.choose pick) | invalidSave s!"invalid combo option at {id}"
      let some declined := transition p start (.choose other) | invalidSave s!"invalid alternative at {id}"
      let base ← advanceUntil p declined record
      let mut s := chosen
      let mut extra := bonus
      if id == activation then
        for i in [:gates.size] do
          let (pos,expr,stop) := gates[i]!
          let before ← advanceUntil p s pos
          let taken := expr.eval before.regs != 0
          s ← advanceUntil p before stop
          let delta := s.regs.read score - before.regs.read score
          if delta != (if taken then bonus else 0) then
            invalidSave s!"{pos.scene}:{pos.pc} took={taken} changed score by {delta}, expected bonus {bonus}"
          if taken then
            earned := earned.set! i true
            extra := extra + bonus
          else skipped := skipped.set! i true
      let final ← advanceUntil p s record
      if final.regs.read score - base.regs.read score != extra then
        invalidSave s!"{id}: incorrect score difference between sibling choices (expected {extra})"
      pairs := pairs + 1
  unless earned.all id && skipped.all id do missingSave "missing a taken or skipped combo bonus"
  return s!"checked {pairs} sibling pairs and both outcomes of {gates.size} bonuses of {bonus} hits"

private def verifySaveEvents (writes : FlagWrites) (p : Program) (c : Catalog) (saveData : Guide.SaveData)
    (db : Corpus) (scan : SaveCorpusScan) : Array Finding := Id.run do
  let mut rows : Array Finding := #[]
  for expectedKey in #["Master", "64HIT"] do
    unless saveData.bindings.events.any (·.key == expectedKey) do
      rows := rows.push (finding "saveEvent" expectedKey "ERROR"
        s!"missing expected save event {expectedKey} in save-bindings.json" none)
  for ev in saveData.bindings.events do
    if !c.nodes.contains ev.target then
      rows := rows.push (finding "saveEvent" ev.key "ERROR" s!"unknown guide target {ev.target}" none)
      continue
    let steamAch? := saveData.achievements.find? fun a => a.kind == .target && a.targetId == some ev.target
    match steamAch? with
    | none =>
      rows := rows.push (finding "saveEvent" s!"{ev.key}/steam" "ERROR"
        s!"event {ev.key} target {ev.target} has no matching Steam achievement" none)
    | some a =>
      let sites := flagOneWriteSites writes a.flag
      if sites.isEmpty then
        rows := rows.push (finding "saveEvent" s!"{ev.key}/steam" "ERROR"
          s!"no VM write-site for Steam flag G[{a.flag}]" none)
      else
        rows := rows.push (coOccurrenceFinding "saveEvent" s!"{ev.key}/steam"
          (fun n => s!"verified Steam event flag G[{a.flag}] ({a.id}) with {n} joint run(s) for {ev.target}")
          (checkCoOccurrence scan a.flag ev.target true))
    for f in ev.both.getD #[] ++ ev.realLive.getD #[] do
      let rowId := s!"{ev.key}/G{f}"
      let sites := flagOneWriteSites writes f
      if sites.isEmpty then
        rows := rows.push (finding "saveEvent" rowId "ERROR" s!"no VM write-site setting G[{f}] := 1" none)
      else
        rows := rows.push (coOccurrenceFinding "saveEvent" rowId
          (fun n => s!"verified G[{f}] := 1 ({sites.size} site(s)) and {n} exact joint run(s) with {ev.target}")
          (checkCoOccurrence scan f ev.target true))
    match ev.counter with
    | none =>
      if ev.fact == "hit64" then
        rows := rows.push (finding "saveEvent" s!"{ev.key}/counter" "ERROR"
          s!"event {ev.key} (fact={ev.fact}) is missing required counter declaration" none)
    | some ctr =>
      let rowId := s!"{ev.key}/counter/G{ctr.flag}"
      match steamAch? with
      | none =>
        rows := rows.push (finding "saveEvent" rowId "ERROR"
          s!"cannot verify counter G[{ctr.flag}] without Steam achievement for {ev.target}" none)
      | some a =>
        match verifyEventCounterInVM writes ctr.flag a.flag ctr.minimum with
        | .error msg =>
          rows := rows.push (finding "saveEvent" rowId "ERROR" msg none)
        | .ok (sceneId, pc, src) =>
          let bonusId := s!"{ev.key}/bonus"
          match verifyCombo p c db ev.target ctr src ⟨sceneId, pc-1⟩ with
          | .error (status, msg) => rows := rows.push (finding "saveEvent" bonusId status msg none)
          | .ok msg => rows := rows.push (finding "saveEvent" bonusId "PASS" msg none)
          match scan.counterWithCard[(ctr.flag, ev.target)]? with
          | none =>
            rows := rows.push (finding "saveEvent" rowId "EVIDENCE_GAP"
              s!"no checked run witnessed G[{ctr.flag}] write with {ev.target}" none)
          | some maxVal =>
            if maxVal < Int.ofNat ctr.minimum then
              rows := rows.push (finding "saveEvent" rowId "EVIDENCE_GAP"
                s!"observed G[{ctr.flag}] max {maxVal} in {ev.target} runs is below declared minimum {ctr.minimum}" none)
            else
              rows := rows.push (finding "saveEvent" rowId "PASS"
                s!"verified scene {sceneId}:{pc} threshold >= {ctr.minimum} and witnessed G[{ctr.flag}]={maxVal} with {ev.target}" none)
  return rows

private def saveEvidence (id : String) (evidence : SaveCheck String) : Finding :=
  match evidence with
  | .ok msg => finding "saveClear" id "PASS" msg none
  | .error (status,msg) => finding "saveClear" id status msg none

/-- Compare the ending with the actual title-entry guard. Check the writes,
not just the values: an overwrite may reproduce the previous run exactly. -/
private def checkSchoolEnding (p : Program) (start : State) (answer : Option Bool)
    (save : Bool) (flags : Array Nat) : SaveCheck Unit := do
  let mut s := start
  let mut asked := false
  let mut transferred := false
  let mut copied := #[]
  let mut left := inspections start
  while left > 0 do
    let some pos := s.cursor | do
      unless asked == answer.isSome && transferred == save do
        invalidSave s!"answer {answer}: dialog={asked}, transfer={transferred}, expected save={save}"
      unless flags.all (fun f => copied.contains f == save) do
        invalidSave s!"answer {answer}: incomplete or unexpected School Life record update"
      return
    let some instr := p.fetch pos | invalidSave "missing School Life save instruction"
    let mut act := Action.advance
    match instr.op with
    | .dialog _ =>
      let some yes := answer | invalidSave "prompt before AFTER STORY unlock"
      if asked then invalidSave "repeated save prompt"
      asked := true
      act := .answer yes
    | .set ⟨.g, f⟩ expr =>
      if flags.contains f then
        unless save && asked == answer.isSome && (expr matches .read ⟨.f,_⟩) do
          invalidSave s!"unexpected archive write to G[{f}]"
        copied := copied.push f
    | _ => pure ()
    if schoolTransfer p pos true then transferred := true
    let some next := transition p s act | invalidSave "unexpected input at School Life ending"
    left := if act == .advance then left-1 else inspections next
    s := next
  missingSave "automatic rank exceeded at School Life ending"

private def verifySchoolEnding (p : Program) (c : Catalog) (db : Corpus)
    (saves : Guide.SaveBindings) : SaveCheck String := do
  let school := saves.school
  let some clear := saves.clears.find? (·.flag == school.requires)
    | invalidSave "missing School Life clear flag"
  let some #[ending] := clear.endings | invalidSave "expected one School Life save ending"
  let #[site] := c.goals[ending]?.getD #[] | invalidSave s!"missing save site for {ending}"
  unless (p.fetch site.cursor).any (·.op == .set ⟨.g,school.requires⟩ (.lit 1)) do
    invalidSave s!"{ending} does not set G[{school.requires}]"
  let #[entry] := p.entries.filter fun e => exprReadsSlot p.mode e.guard
    | invalidSave "expected one mode-gated title entry"
  unless SchoolArchive.check p school site.cursor entry.guard do
    invalidSave "School Life overwrite policy or AFTER STORY archive transfer disagrees with the VM"
  let flags := SchoolArchive.fields school
  let mut auto := 0
  let mut prompt := 0
  for path in db.atSite site.cursor do
    if entry.guard.eval path.state.regs == 0 then
      checkSchoolEnding p path.state none true flags
      auto := auto + 1
    else
      for yes in [true,false] do
        checkSchoolEnding p path.state (some yes) (yes == school.overwriteAnswer) flags
      prompt := prompt + 1
  if auto == 0 || prompt == 0 then missingSave "need both locked and unlocked School Life endings"
  return s!"{ending}: {auto} automatic saves and both prompt answers on {prompt} unlocked endings"

/-- From the recording choice to the first message after the complaint.
Try both answers to the intervening morning menu. An interrupt during the
complaint must still expose the old value at the title screen. -/
private def finishRap (p : Program) (start : State) (flag : Slot) (complaint stop : Cursor)
    (morning : Nat) (expected : Int) : SaveCheck (State × Array Nat) := do
  let old := start.regs.read flag
  let mut s := start
  let mut speaking := false
  let mut lines := #[]
  let mut answered := false
  let mut left := inspections start
  while left > 0 do
    let some pos := s.cursor | invalidSave "title before rap complaint"
    if pos == stop then
      unless answered && !lines.isEmpty && s.regs.read flag == expected do
        invalidSave s!"rap {old}: expected {expected} immediately after the complaint, got {s.regs.read flag}"
      let some title := transition p s .interrupt | invalidSave "no title return after complaint"
      unless title.regs.read flag == expected do invalidSave "rap progress lost on return to title"
      return (title,lines)
    if pos == complaint then speaking := true
    let some instr := p.fetch pos | invalidSave "missing rap instruction"
    let mut act := Action.advance
    match instr.op with
    | .menu _ opts =>
      unless !answered && opts.size == 2 && !speaking do invalidSave "unexpected menu before complaint"
      act := .choose morning
      answered := true
    | .nar (some serial) =>
      if speaking then
        let some early := transition p s .interrupt | invalidSave "cannot return to title during complaint"
        unless early.regs.read flag == old do invalidSave s!"rap counter changed before message {serial}"
        lines := lines.push serial
    | _ => pure ()
    let some next := transition p s act | invalidSave "unexpected input on the way to the complaint"
    left := if act == .advance then left-1 else inspections next
    s := next
  missingSave "automatic rank exceeded before end of rap complaint"

private def verifyRapCycle (p : Program) (c : Catalog) (cl : SaveClear)
    (guardId : String) (maximum : Nat) (increment : Cursor) : SaveCheck String := do
  let some choice := cl.advanceChoice | invalidSave "missing rap choice"
  let some source := cl.complaint | invalidSave "missing complaint boundary"
  let .ok sid := sceneId source.scene | invalidSave "invalid complaint scene"
  let .ok complaint := atLine p sid source.line | invalidSave "missing complaint check"
  unless RapCounter.checkCycle p cl.flag maximum complaint increment do
    invalidSave "uncertified rap counter or complaint transition"
  let some ch := c.sectionsByNode[guardId]?.bind (c.chapters[·]?) | invalidSave "unknown rap section"
  let #[edge] := ch.edges.filter (·.to == guardId) | invalidSave "expected one recording choice"
  let #[test] := c.goals[guardId]?.getD #[] | invalidSave "expected one rap guard"
  let (tape,record,_) ← pairedChoice p c edge.fromId
  let (menu,advance,keep) ← pairedChoice p c choice
  let some school := p.entries.findIdx? (·.scene == tape.scene) | invalidSave "missing School Life entry"
  let flag : Slot := ⟨.g,cl.flag⟩
  let stop := {increment with pc := increment.pc+3}
  let mut title : State := {}
  let mut versions := #[]
  for n in [:maximum+1] do
    let some entry := transition p title (.enter school) | invalidSave "cannot start School Life"
    let prompt ← advanceUntil p entry tape
    let some next := transition p prompt (.choose record) | invalidSave "cannot record the tape"
    let before ← advanceUntil p next test.cursor
    unless before.regs.read flag == Int.ofNat n do invalidSave "rap index not preserved across runs"
    let expected := Int.ofNat (if n == maximum then 1 else n+1)
    let mut song := #[]
    for morning in [0,1] do
      let mut start := before
      if n > 0 then
        let offered ← advanceUntil p before menu
        let some skip := transition p offered (.choose keep) | invalidSave "invalid rap alternative"
        let some pick := transition p offered (.choose advance) | invalidSave "invalid rap choice"
        let _ ← finishRap p skip flag complaint stop morning n
        start := pick
      let (after,lines) ← finishRap p start flag complaint stop morning expected
      title := after
      if morning == 0 then song := lines
      else unless song == lines do invalidSave "morning menu changed rap version"
    if n > 0 then
      if versions.contains song then invalidSave s!"repeated rap version {n}"
      versions := versions.push song
  return s!"verified initial recording, early returns, both answers and wrap across {versions.size} versions"

private def verifySaveClears (writes : FlagWrites) (p : Program) (c : Catalog) (saveData : Guide.SaveData)
    (db : Corpus) (scan : SaveCorpusScan) : Array Finding := Id.run do
  let mut rows : Array Finding := #[]
  rows := rows.push (saveEvidence "school/overwrite" (verifySchoolEnding p c db saveData.bindings))
  let clears := saveData.bindings.clears
  -- 1. Verify `unlock: true` flags against the After Story title promotion (mode == 2, seen0001).
  let declaredUnlock := ((clears.filter (·.unlock == some true)).map (·.flag)).qsort (· < ·)
  match p.promotions.find? (·.mode == 2) with
  | none =>
    rows := rows.push (finding "saveClear" "unlock" "ERROR" "missing After Story title promotion (mode 2) in VM" none)
  | some promo =>
    let vmUnlock := extractEqOneGFlags promo.guard
    if vmUnlock != declaredUnlock then
      rows := rows.push (finding "saveClear" "unlock" "ERROR"
        s!"unlock flags {declaredUnlock} do not match seen0001:{promo.line} promotion flags {vmUnlock}" none)
    else
      rows := rows.push (finding "saveClear" "unlock" "PASS"
        s!"verified all {vmUnlock.size} unlock flags match seen0001:{promo.line} After Story promotion" none)

  -- 2. Verify counter, spend, and replay metadata entries.
  unless clears.any (·.kind == .counter) do
    rows := rows.push (finding "saveClear" "counter" "ERROR"
      "missing expected counter clear entry in save-bindings.json" none)
  unless clears.any (·.kind == .spend) do
    rows := rows.push (finding "saveClear" "spend" "ERROR"
      "missing expected spend clear entry in save-bindings.json" none)
  unless clears.any (·.replay == some true) do
    rows := rows.push (finding "saveClear" "replay" "ERROR"
      "missing expected replay clear entry in save-bindings.json" none)
  for cl in clears do
    if cl.kind == .counter then
      let rowId := s!"counter/G{cl.flag}"
      match cl.guard, cl.maximum with
      | some gid, some maxVal =>
        if !c.nodes.contains gid then
          rows := rows.push (finding "saveClear" rowId "ERROR" s!"unknown counter guard node {gid}" none)
        else
          let guardGoals := c.goals[gid]?.getD #[]
          let guardReadsFlag := guardGoals.any fun o =>
            match p.fetch o.cursor with
            | some ins => match ins.op with
              | .test e _ => exprReadsSlot ⟨.g, cl.flag⟩ e
              | _ => false
            | none => false
          if !guardReadsFlag then
            rows := rows.push (finding "saveClear" rowId "ERROR"
              s!"guard node {gid} does not test G[{cl.flag}]" none)
          else
            -- Check wrap-around increment in VM: G[f] := G[f] + 1; test (G[f] == maxVal + 1); G[f] := 1
            let slot : Slot := ⟨.g, cl.flag⟩
            let mut wrapFound : Option (Nat × Nat) := none
            let mut actualWrap : Option Int := none
            for (pos, code) in writes[cl.flag]?.getD #[] do
              let pc := pos.pc
              unless pc + 2 < code.size &&
                  code[pc]!.op == .set slot (.bin .add (.read slot) (.lit 1)) &&
                  code[pc + 2]!.op == .set slot (.lit 1) do continue
              let .test (.bin .eq (.read s) (.lit wrap)) _ := code[pc + 1]!.op | continue
              if s == slot then
                actualWrap := some wrap
                if wrap == Int.ofNat (maxVal + 1) then wrapFound := some (pos.scene, pc)
            match wrapFound with
            | none =>
              let detail := match actualWrap with
                | some w => s!"found wrap-around at {w} (implies maximum {w - 1}), declared maximum {maxVal}"
                | none => s!"no increment/wrap-around pattern found for G[{cl.flag}]"
              rows := rows.push (finding "saveClear" rowId "ERROR" detail none)
            | some (sid, pc) =>
              rows := rows.push (saveEvidence (rowId ++ "/cycle") (verifyRapCycle p c cl gid maxVal ⟨sid,pc⟩))
              let writes := scan.flagWriteCount[cl.flag]?.getD 0
              let maxObs := scan.flagMaxWritten[cl.flag]?.getD 0
              if writes == 0 then
                rows := rows.push (finding "saveClear" rowId "EVIDENCE_GAP"
                  s!"no checked run witnessed a write to counter G[{cl.flag}]" none)
              else if maxObs > Int.ofNat maxVal then
                rows := rows.push (finding "saveClear" rowId "ERROR"
                  s!"witnessed G[{cl.flag}]={maxObs} exceeding declared maximum {maxVal}" none)
              else
                rows := rows.push (finding "saveClear" rowId "PASS"
                  s!"verified guard {gid}, wrap-around scene {sid}:{pc} (max {maxVal}), and {writes} write(s)" none)
      | _, _ =>
        rows := rows.push (finding "saveClear" rowId "ERROR" "counter clear entry must declare guard and maximum" none)

    if cl.kind == .spend then
      let rowId := s!"spend/G{cl.flag}"
      match cl.requires, cl.enables with
      | some req, some enabled =>
        if enabled.isEmpty then
          rows := rows.push (finding "saveClear" rowId "ERROR" "spend clear entry has empty enables list" none)
        else
          let spendSites := flagOneWriteSites writes cl.flag
          if spendSites.isEmpty then
            rows := rows.push (finding "saveClear" rowId "ERROR" s!"no VM write-site setting spend flag G[{cl.flag}] := 1" none)
          else
            let mut siteErr : Option String := none
            for pos in spendSites do
              let some scene := p.scenes.find? (·.id == pos.scene) | continue
              let code := scene.code
              let mut decOk := false
              let mut fwdSeen := 0
              for j in [pos.pc + 1:code.size] do
                match code[j]!.op with
                | .nar _ | .event _ | .syscom _ => pure ()
                | .set ⟨.g, 0⟩ (.bin .sub (.read ⟨.g, 0⟩) (.lit 1)) =>
                  decOk := true
                  break
                | _ =>
                  fwdSeen := fwdSeen + 1
                  if fwdSeen >= 2 then break
              let mut reqGuardOk := false
              let mut orbGuardOk := false
              let mut backSeen := 0
              let mut j := pos.pc
              while j > 0 && backSeen < 5 do
                j := j - 1
                match code[j]!.op with
                | .nar _ | .event _ | .syscom _ => pure ()
                | .test (.bin .and (.bin .eq (.read ⟨.g, r⟩) (.lit 1)) (.bin .eq (.read ⟨.g, sf⟩) (.lit 0))) _ =>
                  if r == req && sf == cl.flag then reqGuardOk := true
                  backSeen := backSeen + 1
                | .test (.bin .gt (.read ⟨.g, 0⟩) (.lit 0)) _ =>
                  orbGuardOk := true
                  backSeen := backSeen + 1
                | _ =>
                  backSeen := backSeen + 1
              unless decOk && reqGuardOk && orbGuardOk do
                siteErr := some s!"scene {pos.scene}:{pos.pc}: spend write G[{cl.flag}] does not match requires G[{req}]==1, G[0]>0, and G[0]-1"
            match siteErr with
            | some msg =>
              rows := rows.push (finding "saveClear" rowId "ERROR" msg none)
            | none =>
              let mut enableErr : Option String := none
              let mut enableGap : Option String := none
              for ef in enabled do
                unless clears.any (fun x => x.flag == ef && x.kind == .orb) do
                  enableErr := some s!"enabled flag G[{ef}] is not declared as kind='orb' in clears"
                  break
                let efSites := flagOneWriteSites writes ef
                if efSites.isEmpty then
                  enableErr := some s!"enabled orb flag G[{ef}] has no VM write-site"
                  break
                let validOrbSite := efSites.any fun pos =>
                  match p.scenes.find? (·.id == pos.scene) with
                  | none => false
                  | some scene =>
                    let code := scene.code
                    let incOrb := pos.pc + 1 < code.size &&
                      code[pos.pc + 1]!.op == .set ⟨.g, 0⟩ (.bin .add (.read ⟨.g, 0⟩) (.lit 1))
                    let testsSpend := code.any fun ins => match ins.op with
                      | .test (.bin .eq (.read ⟨.g, sf⟩) (.lit 0)) _ => sf == cl.flag
                      | _ => false
                    incOrb && testsSpend
                unless validOrbSite do
                  enableErr := some s!"enabled orb flag G[{ef}] write-site does not increment G[0] in a scene testing G[{cl.flag}]==0"
                  break
                let spVals := scan.spendEnabledValues[(cl.flag, ef)]?.getD #[]
                if spVals.isEmpty then
                  enableGap := some s!"no checked run witnessed enabled orb G[{ef}] := 1"
                else if spVals.any (· != 1) then
                  enableErr := some s!"enabled orb G[{ef}] := 1 was written without spend flag G[{cl.flag}] == 1"
                  break
              match enableErr, enableGap with
              | some msg, _ => rows := rows.push (finding "saveClear" rowId "ERROR" msg none)
              | none, some msg => rows := rows.push (finding "saveClear" rowId "EVIDENCE_GAP" msg none)
              | none, none =>
                rows := rows.push (finding "saveClear" rowId "PASS"
                  s!"verified spend G[{cl.flag}] ({spendSites.size} site(s), requires G[{req}]==1, enables {enabled})" none)
      | _, _ =>
        rows := rows.push (finding "saveClear" rowId "ERROR" "spend clear entry must declare requires and enables" none)

    if cl.replay == some true then
      let rowId := s!"replay/G{cl.flag}"
      let ends := cl.endings.getD #[]
      if ends.isEmpty then
        rows := rows.push (finding "saveClear" rowId "ERROR" "replay clear entry missing endings" none)
      else if ends.any (!c.nodes.contains ·) then
        rows := rows.push (finding "saveClear" rowId "ERROR" s!"replay clear entry references unknown ending in {ends}" none)
      else
        let sites := flagOneWriteSites writes cl.flag
        let hasReplayMenu := sites.any fun pos =>
          match p.scenes.find? (·.id == pos.scene) with
          | none => false
          | some scene =>
            let code := scene.code
            (Array.range code.size).any fun pc =>
              pc + 1 < code.size &&
              (match code[pc]!.op with
               | .test (.bin .eq (.read ⟨.g, f⟩) (.lit 1)) _ => f == cl.flag
               | _ => false) &&
              (match code[pc + 1]!.op with
               | .menu _ _ => true
               | _ => false)
        if sites.isEmpty || !hasReplayMenu then
          rows := rows.push (finding "saveClear" rowId "ERROR"
            s!"G[{cl.flag}] missing repeat-play branch test (G[{cl.flag}]==1 -> menu) in its write scene" none)
        else
          let mut replayErr : Option String := none
          let mut replayGap : Option String := none
          let mut totalJoint := 0
          for eid in ends do
            match checkCoOccurrence scan cl.flag eid false with
            | .ok n => totalJoint := totalJoint + n
            | .error (true, msg) => replayErr := some msg
            | .error (false, msg) => replayGap := some msg
          match replayErr, replayGap with
          | some msg, _ => rows := rows.push (finding "saveClear" rowId "ERROR" msg none)
          | none, some msg => rows := rows.push (finding "saveClear" rowId "EVIDENCE_GAP" msg none)
          | none, none =>
            rows := rows.push (finding "saveClear" rowId "PASS"
              s!"verified repeat-play branch G[{cl.flag}]==1 and {totalJoint} joint run(s) with {ends}" none)
  return rows

/-- Verify all Steam achievement flags (`data/steam-achievements.json`) and
save-binding declarations (`data/save-bindings.json`: targets, events, counters,
and clears metadata) directly against the compiled Siglus VM and verified corpus. -/
def saveBindingsFindings (p : Program) (c : Catalog) (saveData : Guide.SaveData)
    (db : Corpus) : Array Finding := Id.run do
  -- Check the complete declarations before indexing witnesses. A
  -- certificate failure must survive even if a matching trace exists.
  let mut errors := #[]
  unless SaveProgress.checkOrbs p saveData.bindings.clears do
    errors := errors.push (finding "saveClear" "orb-conservation" "ERROR"
      "cannot certify the VM orb balance, source flags and wish dependencies" none)
  unless SaveProgress.checkAggregate p saveData.achievements do
    errors := errors.push (finding "steamAchievement" "aggregate-conservation" "ERROR"
      "cannot certify the VM achievement counter and complete set of contributing flags" none)
  let mut watchedCards : Std.HashSet String := {}
  let mut watchedOneFlags : Std.HashSet Nat := {}
  let mut watchedCounters : Std.HashSet Nat := {}
  let mut orbAchFlags : Std.HashSet Nat := {}
  let mut spendPairs : Array (Nat × Nat) := #[]
  for a in saveData.achievements do
    match a.kind with
    | .prologue =>
      watchedOneFlags := watchedOneFlags.insert a.flag
      if let some nid := a.nodeId then watchedCards := watchedCards.insert nid
    | .target =>
      watchedOneFlags := watchedOneFlags.insert a.flag
      if let some tid := a.targetId then watchedCards := watchedCards.insert tid
    | .orbs =>
      orbAchFlags := orbAchFlags.insert a.flag
    | .allAchievements => pure ()
  for t in saveData.bindings.targets do
    watchedCards := watchedCards.insert t.id
    for f in t.both.getD #[] do watchedOneFlags := watchedOneFlags.insert f
    for f in t.realLive.getD #[] do
      unless isRealLiveOnlyTargetFlag t.id f do
        watchedOneFlags := watchedOneFlags.insert f
  for ev in saveData.bindings.events do
    watchedCards := watchedCards.insert ev.target
    for f in ev.both.getD #[] do watchedOneFlags := watchedOneFlags.insert f
    for f in ev.realLive.getD #[] do watchedOneFlags := watchedOneFlags.insert f
    if let some ctr := ev.counter then watchedCounters := watchedCounters.insert ctr.flag
  for cl in saveData.bindings.clears do
    if cl.kind == .counter then
      watchedCounters := watchedCounters.insert cl.flag
    if cl.kind == .spend then
      for ef in cl.enables.getD #[] do
        spendPairs := spendPairs.push (cl.flag, ef)
    if cl.replay == some true then
      watchedOneFlags := watchedOneFlags.insert cl.flag
      for eid in cl.endings.getD #[] do watchedCards := watchedCards.insert eid
  let scan := scanSaveCorpus watchedCards watchedOneFlags watchedCounters orbAchFlags spendPairs db
  let writes := indexWrites p
  let achRows := verifySteamAchievements writes p c saveData scan
  let targetRows := verifySaveTargets writes c saveData scan
  let eventRows := verifySaveEvents writes p c saveData db scan
  let clearRows := verifySaveClears writes p c saveData db scan
  return errors ++ achRows ++ targetRows ++ eventRows ++ clearRows

end Clannad.Verify
