import Clannad.Verify.Badges
import Clannad.Verify.EntrySearch
import Clannad.Verify.Explore
import Clannad.Verify.Graph
import Clannad.Verify.History
import Clannad.Verify.Formula
import Clannad.Verify.SkipCauses
import Clannad.Verify.Menus
import Clannad.Verify.Persistent
import Clannad.Verify.Task

namespace Clannad.Verify
open Generated Solver Lean

/-- Assemble the domain tasks in one stable order: menu inventory, persistent
outcomes, then each chapter's graph, jump and history work. -/
def workItems (p : Program) (book : Array Guide.Section) (c : Catalog)
    (outcomes : Array PersistentClaim) (menus : Array GameMenu) (scope : VerifyOptions)
    (skipCauses : Option Guide.SkipCauses := none) : Array Task := Id.run do
  let mut work : Array Task := #[]
  work := work ++ menuTasks p c book menus scope
  work := work ++ persistentTasks p c book outcomes scope
  for ch in book do
    if !scope.sectionMatches ch.sectionId then continue
    if scope.includes .badges then work := work ++ badgeTasks p c ch
    let histories := chapterHistorySites c ch
    let localHistory := !ch.nodes.any (usesSchoolSave c)
    work := work ++ graphTasks p c ch histories localHistory scope
    for n in ch.nodes do
      work := work ++ jumpTasks p c ch n histories localHistory scope
      work := work ++ historyTasks p c ch n scope
      if scope.includes .history then work := work ++ formulaTasks p c n
  if let some causes := skipCauses then
    if scope.includes .history then work := work ++ skipCausesTasks p c book causes scope
  return work

private structure ReplayMemo where
  checkedHits : Array Hit
  hit : Option Hit
  diag : SearchDiag

/-- Saved search evidence is reachable only through the exact index supplied by
the task. There is no unindexed pairing over every visit in the corpus. -/
private def storedProof (p : Program) (db : Corpus) (cache : TracePrefixCache)
    (task : Task) (hits : Array Hit)
    (startIdx : Nat := 0) (initDiag : SearchDiag := { checker := some task.key.1 }) :
    Option Hit × SearchDiag := Id.run do
  let mut diag : SearchDiag := initDiag
  let mut tried := startIdx
  for idx in [startIdx:hits.size] do
    let hit := hits[idx]!
    tried := tried+1
    let some run := db.traces[hit.trace]? | do
      diag := {diag with sampleRejection := some "unknown trace", sampleSource := some "replay/extract", checker := none}
      continue
    let actions := run.slice hit.start hit.stop
    let cachedStart := cache[hit.trace]?.bind (·[hit.start]?)
    match task.acceptsFrom with
    | some checkFrom =>
      let start? := match cachedStart with
        | some s => some s
        | none => replayStart p run.names (run.slice 0 hit.start) true
      match start? with
      | none =>
        diag := {diag with sampleRejection := some "invalid trace interval", sampleSource := some "replay/extract", checker := none}
      | some start =>
        match replay p start.state actions with
        | none =>
          diag := {diag with sampleRejection := some "invalid trace interval", sampleSource := some "replay/extract", checker := none}
        | some target =>
          if checkFrom run.names start actions target then
            return (some hit,{diag with indexedHitsTried := tried})
          diag := {diag with checkerRejections := diag.checkerRejections+1}
    | none =>
      let history := run.slice 0 hit.start
      let target? := match cachedStart with
        | some start => replay p start.state actions
        | none => replay p {names := run.names} (history ++ actions)
      match target? with
      | none =>
        diag := {diag with sampleRejection := some "invalid trace interval", sampleSource := some "replay/extract", checker := none}
      | some target =>
        if task.accepts ⟨run.names,history,actions,target⟩ then
          return (some hit,{diag with indexedHitsTried := tried})
        diag := {diag with checkerRejections := diag.checkerRejections+1}
  return (none,{diag with indexedHitsTried := tried})

/-- Check whether the previously verified hit prefix still matches the current
hit list and unchanged traces. -/
private def ReplayMemo.prefixMatches (m : ReplayMemo) (hits : Array Hit) (sameTrace : Array Bool) : Bool :=
  m.checkedHits.size <= hits.size &&
    (Array.range m.checkedHits.size).all fun i =>
      let old := m.checkedHits[i]!
      let hit := hits[i]!
      old.start == hit.start && old.stop == hit.stop && old.trace == hit.trace &&
        sameTrace[hit.trace]?.getD false

/-- Success depends only on the prefix through its first witness. A miss
depends on the whole list. Validate the tapes too, since the same trace number
can refer to different evidence (or start referring to a tape after growth). -/
private def ReplayMemo.matches (m : ReplayMemo) (hits : Array Hit) (sameTrace : Array Bool) : Bool :=
  (m.hit.isSome || m.checkedHits.size == hits.size) && m.prefixMatches hits sameTrace

private abbrev ReplayResult := Proved × Std.HashMap (String × String) SearchDiag

private def isReplayTaskKind (kind : String) : Bool :=
  ["edge","jump","badge","choiceRef","includesSkipped","persistentOutcome",
   "skippedOnlyWitness","skipEntranceWitness","skipBypassWitness"].contains kind

/-- Maximum number of uncached candidate hits pre-populated per pending replay
task in one `buildTracePrefixCache` pass, bounding retained `EdgeStart` snapshots. -/
private def prefixCacheHitWindow : Nat := 16

private def buildTracePrefixCache (p : Program) (tasks : Array Task) (db : Corpus)
    (previous : Option (Array (Array (Option ReplayMemo)))) (sameTrace : Array Bool)
    (priorCache : TracePrefixCache) : IO TracePrefixCache := do
  let mut cache : TracePrefixCache := (Array.range db.traces.size).map fun i =>
    if sameTrace[i]?.getD false then priorCache[i]?.getD {} else {}
  let mut needed : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut seenKey : Std.HashSet (String × String) := {}
  for base in [:tasks.size:16] do
    let shardMemos := previous.map fun ms => ms[base/16]?.getD #[]
    let stop := min tasks.size (base + 16)
    for offset in [:stop - base] do
      let some task := tasks[base + offset]? | continue
      unless isReplayTaskKind task.key.1 && !seenKey.contains task.key do continue
      let hits := task.indexed.map (· db) |>.getD #[]
      let priorMemo := shardMemos.bind fun ms => ms[offset]?.join
      if priorMemo.any (·.matches hits sameTrace) then
        if priorMemo.any (·.hit.isSome) then seenKey := seenKey.insert task.key
        continue
      let startIdx := match priorMemo with
        | some m => if m.hit.isNone && m.prefixMatches hits sameTrace then m.checkedHits.size else 0
        | none => 0
      let limit := min hits.size (startIdx + prefixCacheHitWindow)
      for idx in [startIdx:limit] do
        let hit := hits[idx]!
        if hit.trace < db.traces.size then
          let existing := cache[hit.trace]!
          unless existing.contains hit.start do
            needed := needed.alter hit.trace fun s => some ((s.getD {}).insert hit.start)
  if needed.isEmpty then return cache
  let entries := needed.toArray
  let jobs ← entries.mapM fun (traceIdx, offsetSet) => do
    let tape := db.traces[traceIdx]!
    let offsets := offsetSet.toArray.qsort (· < ·)
    let job ← IO.asTask (IO.lazyPure fun _ => replayTraceStarts p tape offsets)
    return (traceIdx, job)
  for (traceIdx, job) in jobs do
    let computed ← IO.wait job >>= IO.ofExcept
    let merged := computed.fold (fun m k v => m.insert k v) cache[traceIdx]!
    cache := cache.set! traceIdx merged
  return cache

private def replayShard (p : Program) (tasks : Array Task) (db : Corpus)
    (cache : TracePrefixCache)
    (prior : Option (Array (Option ReplayMemo))) (sameTrace : Array Bool) :
    ReplayResult × Array (Option ReplayMemo) := Id.run do
  let mut proved : Proved := {}
  let mut diags : Std.HashMap (String × String) SearchDiag := {}
  let mut memos := #[]
  for (task,i) in tasks.zipWithIndex do
    unless isReplayTaskKind task.key.1 && !proved.contains task.key do
      if prior.isSome then memos := memos.push none
      continue
    let hits := task.indexed.map (· db) |>.getD #[]
    let priorMemo := prior.bind fun ms => ms[i]?.join
    let cached := priorMemo.filter (·.matches hits sameTrace)
    let (hit,diag) := match cached with
      | some m => (m.hit,m.diag)
      | none =>
        match priorMemo with
        | some m =>
          if m.hit.isNone && m.prefixMatches hits sameTrace then
            storedProof p db cache task hits m.checkedHits.size m.diag
          else storedProof p db cache task hits
        | none => storedProof p db cache task hits
    if prior.isSome then
      let memo := match cached with
        | some m => m
        | none => ⟨hits.extract 0 diag.indexedHitsTried,hit,diag⟩
      memos := memos.push (some memo)
    diags := diags.alter task.reportKey fun n => some ((n.getD {}).merge diag)
    if let some hit := hit then proved := proved.insert task.key hit
  return ((proved,diags),memos)

private def runProofReplay (p : Program) (tasks : Array Task) (db : Corpus)
    (previous : Option (Array (Array (Option ReplayMemo)))) (sameTrace : Array Bool)
    (priorCache : TracePrefixCache := #[]) :
    IO (ReplayResult × Array (Array (Option ReplayMemo)) × TracePrefixCache) := do
  let cache ← buildTracePrefixCache p tasks db previous sameTrace priorCache
  let mut jobs := #[]
  for base in [:tasks.size:16] do
    let shard := tasks.extract base (base+16)
    let memos := previous.map fun ms => ms[base/16]?.getD #[]
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ => replayShard p shard db cache memos sameTrace))
  let mut proved : Proved := {}
  let mut diags : Std.HashMap (String × String) SearchDiag := {}
  let mut memos := #[]
  for job in jobs do
    let ((part,counts), shardMemos) ← IO.wait job >>= IO.ofExcept
    if previous.isSome then memos := memos.push shardMemos
    for (key,steps) in part do
      unless proved.contains key do proved := proved.insert key steps
    for (key,diag) in counts do
      diags := diags.alter key fun n => some ((n.getD {}).merge diag)
  return ((proved,diags),memos,cache)

/-- Uncached proof replay for an independently loaded corpus or diagnostic. -/
def replayProofsDetailed (p : Program) (tasks : Array Task) (db : Corpus) : IO ReplayResult := do
  return (← runProofReplay p tasks db none #[]).1

/-- Create a replay pass for successive snapshots of one verification. Capture
the immutable program and ordered task declarations, including their checker
closures; a different program or task list needs a new pass. -/
def newProofReplay (p : Program) (tasks : Array Task) : IO (Corpus → IO ReplayResult) := do
  let previous ← IO.mkRef ((#[], #[], #[]) : Array Trace × Array (Array (Option ReplayMemo)) × TracePrefixCache)
  return fun db => do
    let (traces,memos,traceCache) ← previous.get
    let common := min traces.size db.traces.size
    let sameTrace := (Array.range common).map fun i => traces[i]! == db.traces[i]!
    let (result,memos,traceCache) ← runProofReplay p tasks db (some memos) sameTrace traceCache
    previous.set (db.traces,memos,traceCache)
    return result

def replayProofs (p : Program) (tasks : Array Task) (db : Corpus) : IO Proved :=
  return (← replayProofsDetailed p tasks db).1

structure Discovery where
  db : Corpus
  proved : Proved := {}
  diags : Std.HashMap (String × String) SearchDiag := {}
  /-- Unproved derived tasks removed before dispatch because their parent
  condition already passed. Some might also have retired on their own. -/
  withdrawn : Nat := 0
  deriving Inhabited

private structure PreparedPlan where
  goals : Array Observation
  slices : Array Slice
  deriving Inhabited

private instance : Hashable Observation where
  hash o :=
    mixHash (hash o.cursor) <|
      mixHash (hash o.action) <|
        mixHash (hash o.branch) <|
          mixHash (hash o.scope) (hash o.stage)

private def historyKey (history : Std.HashSet Cursor) : List Cursor :=
  if history.isEmpty then []
  else history.toList.mergeSort fun a b =>
    a.scene < b.scene || (a.scene == b.scene && a.pc ≤ b.pc)

private structure SharedSuffixKey where
  goals : Array Observation
  historySites : List Cursor
  state : State
  deriving BEq, Hashable

private abbrev SharedSuffixCache := Std.HashMap SharedSuffixKey SuffixSearchReport

private structure Pending where
  task : Task
  plans : Option (Array PreparedPlan) := none
  /-- A plan was dropped because a goal cursor was absent from the graph. -/
  goalMissing : Bool := false
  goalMissingReason : Option String := none
  /-- Roots retired by state: titleStateOnly tasks (once all plans retire a state),
  or any task whose plans never reached the checker for this title. -/
  searchedStates : Std.HashSet State := {}
  /-- Per-plan retired canonical title states for `titleStateOnly` tasks. -/
  searchedPlanStates : Std.HashSet (Nat × State) := {}
  /-- A state-only plan ran short of budget on at least one root this round. -/
  hasDeferredTitles : Bool := false
  /-- Exact history-sensitive prefixes retired after a rejected exploration. -/
  searchedPrefixes : Std.HashSet (NameMode × Moves) := {}
  /-- Forward suffixes shared only across prefixes with the same canonical title state. -/
  suffixCache : Std.HashMap (Nat × State) SuffixSearchReport := {}

private def prepareEntryPlans (graph : Graph) (ret : Array Nat) (sliceCache : SliceCache)
    (entry : Pending) : Pending × Array PreparedPlan :=
  match entry.plans with
  | some saved => (entry, saved)
  | none => Id.run do
    let mut prepared : Array PreparedPlan := #[]
    let mut missing : Option String := none
    let mut localCache := sliceCache
    for plan in entry.task.plans do
      let goals := plan.toArray
      let (slices, reason, nextCache) := prepareCheckedCached graph ret localCache goals
      localCache := nextCache
      if slices.isEmpty then
        if missing.isNone then missing := some (reason.getD "prepared search goal is missing from the graph")
      else
        prepared := prepared.push ⟨goals, slices⟩
    let mut updated := {entry with plans := some prepared}
    if !entry.task.plans.isEmpty then
      if let some reason := missing then
        updated := {updated with goalMissing := true, goalMissingReason := some reason}
    return (updated, prepared)

private def Pending.cached (entry : Pending) (title : Path)
    (stateKey : State → State := id) : Bool :=
  entry.searchedStates.contains (stateKey title.state) ||
    (!entry.task.titleStateOnly &&
      entry.searchedPrefixes.contains (title.state.names,title.moves))

/-- Advance an `EdgeStart` across all run-length encoded `moves` (stored
newest-first as in `Path.moves`), skipping narration runs in O(1) just like
`replayTraceStarts`. -/
private def replayMovesFrom (p : Program) (base : EdgeStart) (moves : Moves) :
    Option EdgeStart := Id.run do
  let mut s := base.state
  let mut mem := base.choices
  let mut entry := base.entry
  let mut inputs := base.inputs
  for (a, count) in moves.reverse do
    let mut used := 0
    while used < count do
      if a == .advance then
        if let some pos := s.cursor then
          let room := PackedReplay.before pos ⟨444,0⟩ (p.narrationRoom pos)
          let n := min room (count - used)
          if n > 0 then
            s := s.afterNarrations pos n
            used := used + n
            continue
      let some next := transition p s a | return none
      entry := endingEntry s entry a
      mem := recordChoice p mem s a
      inputs := recordInput inputs s a
      s := next
      used := used + 1
  return some ⟨s, mem, entry, inputs⟩

/-- Advance an `EdgeStart` across the first `limit` actions of run-length
encoded `moves` (stored newest-first as in `Path.moves`), skipping narration
runs in O(1), and return the remaining actions after `limit`. -/
private def replayMovesSplit (p : Program) (base : EdgeStart) (moves : Moves) (limit : Nat) :
    Option (EdgeStart × List Action) := Id.run do
  let mut s := base.state
  let mut mem := base.choices
  let mut entry := base.entry
  let mut inputs := base.inputs
  let mut offset := 0
  let mut tailRev : List Action := []
  for (a, count) in moves.reverse do
    let mut used := 0
    while used < count && offset < limit do
      if a == .advance then
        if let some pos := s.cursor then
          let room := PackedReplay.before pos ⟨444,0⟩ (p.narrationRoom pos)
          let n := min room (min (count - used) (limit - offset))
          if n > 0 then
            s := s.afterNarrations pos n
            used := used + n
            offset := offset + n
            continue
      let some next := transition p s a | return none
      entry := endingEntry s entry a
      mem := recordChoice p mem s a
      inputs := recordInput inputs s a
      s := next
      used := used + 1
      offset := offset + 1
    if used < count then
      let rem := count - used
      for _ in [:rem] do
        tailRev := a :: tailRev
  if offset != limit then return none
  return some (⟨s, mem, entry, inputs⟩, tailRev.reverse)

/-- The final report's condition check for one parent node on the current corpus.
This reuses the report's lookup and single-node choice evidence, and only
resolves the explicit children of this parent. -/
private def conditionPasses (p : Program) (c : Catalog) (ch : Guide.Section) (n : Guide.Node)
    (db : Corpus) (proved : Proved) : Bool := Id.run do
  let some ref := n.conditionRef | return false
  let lookup := historyLookup db
  let choices := childChoiceEvidence p c ch n lookup proved
  return (conditionEvidence p c ch n ref choices lookup).isOk

/-- Withdraw every derived witness/choice task once its parent condition already
verifies on this snapshot. A parent is evaluated once, however many siblings it
owns. The count is only the unproved tasks removed before dispatch; tasks that
would also have retired on their own are not distinguished or claimed as savings. -/
private def retireSatisfied (p : Program) (c : Catalog) (book : Array Guide.Section)
    (db : Corpus) (proved : Proved) (pending : Array Pending) : Array Pending × Nat := Id.run do
  let mut parents : Std.HashSet String := {}
  for entry in pending do
    if proved.contains entry.task.key then continue
    if let some parent := entry.task.parentCondition then parents := parents.insert parent
  if parents.isEmpty then return (pending,0)
  let mut satisfied : Std.HashSet String := {}
  for ch in book do
    for n in ch.nodes do
      if !parents.contains n.id || satisfied.contains n.id then continue
      if conditionPasses p c ch n db proved then satisfied := satisfied.insert n.id
  let mut kept := #[]
  let mut withdrawn := 0
  for entry in pending do
    if entry.task.parentCondition.any satisfied.contains then
      if !proved.contains entry.task.key then withdrawn := withdrawn + 1
    else kept := kept.push entry
  return (kept,withdrawn)

private def solvePointsOnly (p : Program) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (points : Std.HashMap Cursor (Array Checkpoint))
    (sliceCache : SliceCache) :
    Pending × Option (Path × Nat × Nat) × SearchDiag × Array Nat := Id.run do
  let checker := some entry.task.key.1
  let (entry, plans) := prepareEntryPlans graph ret sliceCache entry
  let mut diag : SearchDiag := {
    missingGoal := entry.goalMissing
    missingGoalReason := entry.goalMissingReason
    checker }
  let accept := fun (path : Path) (cut : Nat) =>
    let tape := Trace.ofPath path
    let stop := tape.moves.foldl (fun n r => n+r.2) 0
    entry.task.accepts ⟨tape.names,tape.slice 0 cut,tape.slice cut stop,path.state⟩
  let found := fun (path : Path) (cut : Nat) =>
    some (path,cut,path.moves.foldl (fun n x => n+x.2) 0)
  let mut remaining : Array Nat := Array.mkArray plans.size 192
  if plans.isEmpty || points.isEmpty then return (entry, none, diag, remaining)
  for planIdx in [:plans.size] do
    let plan := plans[planIdx]!
    let starts := predecessorSeeds graph ret plan.slices[0]! plan.goals[0]! points #[] (·.path)
    if starts.isEmpty then continue
    let report := searchSlices p graph ret plan.goals plan.slices starts 192 accept entry.task.historySites
    diag := diag.merge (SearchDiag.ofReport report starts.size 0 (checker := checker))
    match report.result with
    | .found path cut => return (entry, found path cut, diag, remaining)
    | .limit .. => remaining := remaining.set! planIdx 0
    | .exhausted =>
      let rem := if report.hitExpandedLimit || report.hitPoppedLimit then 0 else 192 - report.expanded
      remaining := remaining.set! planIdx rem
  return (entry, none, diag, remaining)

private def solvePending (p : Program) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (points : Std.HashMap Cursor (Array Checkpoint)) (titles : Array Path)
    (sliceCache : SliceCache := {})
    (sharedPrefixStarts : Std.HashMap (NameMode × Moves) (Option EdgeStart) := {})
    (sharedSuffixCache : SharedSuffixCache := {})
    (guardMask : TitleGuardMask := titleGuardMask p)
    (prePointsRemaining : Option (Array Nat) := none)
    (preKeyedTitles : Option (Array (State × Path)) := none) :
    Pending × Option (Path × Nat × Nat) × SearchDiag := Id.run do
  let checker := some entry.task.key.1
  let (entry, plans) := prepareEntryPlans graph ret sliceCache entry
  let mut entry := entry
  let mut diag : SearchDiag := {
    missingGoal := entry.goalMissing
    missingGoalReason := entry.goalMissingReason
    checker }
  let accept := fun (path : Path) (cut : Nat) =>
    let tape := Trace.ofPath path
    let stop := tape.moves.foldl (fun n r => n+r.2) 0
    entry.task.accepts ⟨tape.names,tape.slice 0 cut,tape.slice cut stop,path.state⟩
  let found := fun (path : Path) (cut : Nat) =>
    some (path,cut,path.moves.foldl (fun n x => n+x.2) 0)
  let stateKey := titleKeyStateWithMask guardMask
  if plans.isEmpty then return (entry,none,diag)
  -- State-only tasks already have at most one root per canonical title state.
  -- Run checkpoints first (unless precomputed), then evaluate each unique
  -- canonical title state against `sharedSuffixCache` (or bounded
  -- `collectTitleSuffixes`) and retire each plan independently once it
  -- exhausts or completes a full 192-step search.
  if entry.task.titleStateOnly then
    entry := {entry with hasDeferredTitles := false}
    let dedupTitles : Array (State × Path) := match preKeyedTitles with
      | some keyed => keyed.filter fun (key, _) => !entry.searchedStates.contains key
      | none => Id.run do
        let mut seenStates : Std.HashSet State := {}
        let mut out := #[]
        for title in titles do
          let key := stateKey title.state
          if entry.searchedStates.contains key || seenStates.contains key then continue
          seenStates := seenStates.insert key
          out := out.push (key, title)
        return out
    if (points.isEmpty || prePointsRemaining.isSome) && dedupTitles.isEmpty then return (entry,none,diag)
    let mut remaining : Array Nat := prePointsRemaining.getD (Array.mkArray plans.size 192)
    if prePointsRemaining.isNone && !points.isEmpty then
      for planIdx in [:plans.size] do
        let plan := plans[planIdx]!
        let starts := predecessorSeeds graph ret plan.slices[0]! plan.goals[0]! points #[] (·.path)
        if starts.isEmpty then continue
        let report := searchSlices p graph ret plan.goals plan.slices starts 192 accept entry.task.historySites
        diag := diag.merge (SearchDiag.ofReport report starts.size 0 (checker := checker))
        match report.result with
        | .found path cut => return (entry,found path cut,diag)
        | .limit .. => remaining := remaining.set! planIdx 0
        | .exhausted =>
          let rem := if report.hitExpandedLimit || report.hitPoppedLimit then 0 else 192 - report.expanded
          remaining := remaining.set! planIdx rem
    if dedupTitles.isEmpty then return (entry,none,diag)
    let hKey := historyKey entry.task.historySites
    for (key, title) in dedupTitles do
      let mut prefixMoveCount? : Option Nat := none
      let mut allRetired := true
      for planIdx in [:plans.size] do
        if entry.searchedPlanStates.contains (planIdx, key) then continue
        let plan := plans[planIdx]!
        let cacheKey : SharedSuffixKey := ⟨plan.goals, hKey, key⟩
        let report? : Option (SuffixSearchReport × Bool) ← match sharedSuffixCache[cacheKey]? with
          | some cached =>
            diag := diag.merge (SearchDiag.ofSuffixReport cached 1 (checker := checker))
            let rem := remaining[planIdx]!
            let nextRem := if cached.hitExpandedLimit || cached.hitPoppedLimit || cached.expanded >= rem then 0 else rem - cached.expanded
            remaining := remaining.set! planIdx nextRem
            pure (some (cached, true))
          | none =>
            let rem := remaining[planIdx]!
            if rem == 0 then
              allRetired := false
              pure none
            else
              let r := collectTitleSuffixes p graph ret plan.goals plan.slices key rem entry.task.historySites
              diag := diag.merge (SearchDiag.ofSuffixReport r 1 (checker := checker))
              let retired := r.exhausted || rem == 192
              let nextRem := if r.hitExpandedLimit || r.hitPoppedLimit then 0 else rem - r.expanded
              remaining := remaining.set! planIdx nextRem
              pure (some (r, retired))
        let some (report, retired) := report? | continue
        for comp in report.completions do
          let endState := comp.endState
          let fastOk := match entry.task.acceptsFrom with
            | some checkFrom =>
              if title.state.cursor.isNone then
                match replayMovesSplit p ⟨title.state, {}, none, []⟩ comp.moves comp.cut with
                | some (start, tailActions) => checkFrom title.state.names start tailActions endState
                | none => false
              else true
            | none => true
          if fastOk then
            let prefixMoveCount := match prefixMoveCount? with
              | some n => n
              | none => title.moves.foldl (fun n x => n+x.2) 0
            prefixMoveCount? := some prefixMoveCount
            let moves := graftMoves title.moves comp.moves
            let path : Path := {state := endState, moves}
            let cut := prefixMoveCount + comp.cut
            if accept path cut then
              return (entry,found path cut,diag)
          diag := {diag with checkerRejections := diag.checkerRejections + 1}
        if retired then
          entry := {entry with searchedPlanStates := entry.searchedPlanStates.insert (planIdx, key)}
        else
          allRetired := false
      if allRetired then
        let mut searchedPlanStates := entry.searchedPlanStates
        for planIdx in [:plans.size] do
          searchedPlanStates := searchedPlanStates.erase (planIdx, key)
        entry := {entry with
          searchedStates := entry.searchedStates.insert key
          searchedPlanStates}
      else
        entry := {entry with hasDeferredTitles := true}
    return (entry,none,diag)
  -- Remove roots already retired by this task. History-sensitive tasks keep every prefix.
  let eligible := titles.filter fun title => !entry.cached title stateKey
  if (points.isEmpty || prePointsRemaining.isSome) && eligible.isEmpty then return (entry,none,diag)
  -- History-sensitive tasks: run non-title checkpoint seeds through searchSlices
  -- first, tracking each plan's remaining expansion budget for uncached title states.
  let mut remaining : Array Nat := Array.mkArray plans.size 192
  if !points.isEmpty then
    for planIdx in [:plans.size] do
      let plan := plans[planIdx]!
      let starts := predecessorSeeds graph ret plan.slices[0]! plan.goals[0]! points #[] (·.path)
      if starts.isEmpty then continue
      let report := searchSlices p graph ret plan.goals plan.slices starts 192 accept entry.task.historySites
      diag := diag.merge (SearchDiag.ofReport report starts.size 0 (checker := checker))
      match report.result with
      | .found path cut => return (entry,found path cut,diag)
      | .limit .. => remaining := remaining.set! planIdx 0
      | .exhausted =>
        let rem := if report.hitExpandedLimit || report.hitPoppedLimit then 0 else 192 - report.expanded
        remaining := remaining.set! planIdx rem
  if eligible.isEmpty then return (entry,none,diag)
  -- Group eligible title roots by canonical title-entry state while preserving order.
  let mut stateOrder : Array State := #[]
  let mut groups : Std.HashMap State (Array Path) := {}
  for title in eligible do
    let key := stateKey title.state
    match groups[key]? with
    | some arr =>
      groups := groups.insert key (arr.push title)
    | none =>
      stateOrder := stateOrder.push key
      groups := groups.insert key #[title]
  for state in stateOrder do
    let prefixes := groups[state]!
    let mut prefixStarts : Std.HashMap (NameMode × Moves) (Option EdgeStart) := {}
    let mut allQualified := true
    let mut anyCompletions := false
    for planIdx in [:plans.size] do
      let plan := plans[planIdx]!
      let cacheKey := (planIdx, state)
      let report? : Option SuffixSearchReport ← match entry.suffixCache[cacheKey]? with
        | some cached => pure (some cached)
        | none =>
          let rem := remaining[planIdx]!
          if rem == 0 then
            allQualified := false
            pure none
          else
            let r := collectTitleSuffixes p graph ret plan.goals plan.slices state rem entry.task.historySites
            diag := diag.merge (SearchDiag.ofSuffixReport r 0 (checker := checker))
            let planQualified := r.exhausted || rem == 192
            if planQualified then
              entry := {entry with suffixCache := entry.suffixCache.insert cacheKey r}
            else
              allQualified := false
            let nextRem := if r.hitExpandedLimit || r.hitPoppedLimit then 0 else rem - r.expanded
            remaining := remaining.set! planIdx nextRem
            pure (some r)
      let some report := report? | continue
      if !report.completions.isEmpty then anyCompletions := true
      for title in prefixes do
        unless report.missingGoal do
          diag := {diag with rootsTried := diag.rootsTried + 1}
        if report.completions.isEmpty then continue
        let prefixMoveCount := title.moves.foldl (fun n x => n+x.2) 0
        let prefixStart? : Option EdgeStart ← match entry.task.acceptsFrom with
          | none => pure none
          | some _ =>
            let tkey := (title.state.names, title.moves)
            match sharedPrefixStarts[tkey]? with
            | some cached => pure cached
            | none =>
              match prefixStarts[tkey]? with
              | some cached => pure cached
              | none =>
                let computed := replayMovesFrom p ⟨{names := title.state.names}, {}, none, []⟩ title.moves
                prefixStarts := prefixStarts.insert tkey computed
                pure computed
        for comp in report.completions do
          let endState := comp.endState
          let fastOk := match entry.task.acceptsFrom, prefixStart? with
            | some checkFrom, some baseStart =>
              match replayMovesSplit p baseStart comp.moves comp.cut with
              | some (start, tailActions) => checkFrom title.state.names start tailActions endState
              | none => false
            | _, _ => true
          if fastOk then
            let moves := graftMoves title.moves comp.moves
            let path : Path := {state := endState, moves}
            let cut := prefixMoveCount + comp.cut
            if accept path cut then
              return (entry,found path cut,diag)
          diag := {diag with checkerRejections := diag.checkerRejections + 1}
    if allQualified then
      if !anyCompletions then
        let mut suffixCache := entry.suffixCache
        for planIdx in [:plans.size] do
          suffixCache := suffixCache.erase (planIdx, state)
        entry := {entry with
          searchedStates := entry.searchedStates.insert state
          suffixCache}
      else
        let mut searchedPrefixes := entry.searchedPrefixes
        for title in prefixes do
          searchedPrefixes := searchedPrefixes.insert (title.state.names, title.moves)
        entry := {entry with searchedPrefixes}
  return (entry,none,diag)

/-- One bounded production search for diagnosis. It uses the same plans, budget
and, checker as the worklist but never writes a trace or changes discovery. -/
def diagnoseTask (p : Program) (graph : Graph) (task : Task) (db : Corpus) :
    SearchDiag × Option (Path × Nat × Nat) := Id.run do
  let ret := graph.returnDistances
  let mut points : Std.HashMap Cursor (Array Checkpoint) := {}
  for (pos,point) in db.newPoints do
    points := points.insert pos ((points[pos]?.getD #[]).push point)
  let (_,found,diag) := solvePending p graph ret {task := task} points db.titles
  return (diag,found)


/-- The frontier reads only the starting machine state. Run its full bound
once per state, then join every returned suffix to the actual witness prefix. -/
private structure TitleRoots where
  queue : Array Path := #[]
  head : Nat := 0
  seen : Std.HashSet (NameMode × Moves) := {}
  suffixes : Std.HashMap State (Array Path × Bool) := {}
  parents : Std.HashMap (NameMode × Moves) ((NameMode × Moves) × Moves) := {}
  limited : Bool := false

private def TitleRoots.advanceIO (roots : TitleRoots) (p : Program) (guardMask : TitleGuardMask)
    (starts : Array Path) (budget : Nat) : IO (TitleRoots × Array Path) := do
  let mut r := roots
  for path in starts do
    let key := (path.state.names,path.moves)
    unless r.seen.contains key do
      r := {r with seen := r.seen.insert key, queue := r.queue.push path}
  let stop := min r.queue.size (r.head + budget)
  let mut missing : Array State := #[]
  let mut missingSet : Std.HashSet State := {}
  for i in [r.head:stop] do
    let root := r.queue[i]!
    let stateKey := titleKeyStateWithMask guardMask root.state
    unless r.suffixes.contains stateKey || missingSet.contains stateKey do
      missingSet := missingSet.insert stateKey
      missing := missing.push stateKey
  if !missing.isEmpty then
    let jobs ← missing.mapM fun stateKey =>
      IO.asTask (IO.lazyPure fun _ => (stateKey, titlePrefixes p #[{state := stateKey}] budget))
    for job in jobs do
      let (stateKey, result) ← IO.wait job >>= IO.ofExcept
      r := {r with suffixes := r.suffixes.insert stateKey result}
  let mut titles := #[]
  for i in [r.head:stop] do
    let root := r.queue[i]!
    let rootKey := (root.state.names, root.moves)
    let stateKey := titleKeyStateWithMask guardMask root.state
    let (suffixes, limited) := r.suffixes[stateKey]!
    for suffix in suffixes do
      let moves := graftMoves root.moves suffix.moves
      let child := {suffix with moves}
      titles := titles.push child
      let childKey := (child.state.names, child.moves)
      unless r.parents.contains childKey do
        r := {r with parents := r.parents.insert childKey (rootKey, suffix.moves)}
    r := {r with limited := r.limited || limited}
  if stop == r.queue.size then r := {r with queue := #[], head := 0}
  else r := {r with head := stop}
  return (r, titles)

/-- Lazily compute and memoize `EdgeStart` for title roots using parent-suffix
links in `TitleRoots.parents`, avoiding repeated full-prefix replays across
history-sensitive tasks. -/
private def ensureEdgeStarts (p : Program)
    (parents : Std.HashMap (NameMode × Moves) ((NameMode × Moves) × Moves))
    (cache : Std.HashMap (NameMode × Moves) (Option EdgeStart))
    (roots : Array Path) : IO (Std.HashMap (NameMode × Moves) (Option EdgeStart)) := do
  -- Collect missing keys along parent chains in topological (parent-first) order.
  let mut needed : Array (NameMode × Moves) := #[]
  let mut queued : Std.HashSet (NameMode × Moves) := {}
  for title in roots do
    let startKey := (title.state.names, title.moves)
    if cache.contains startKey || queued.contains startKey then continue
    let mut chain : Array (NameMode × Moves) := #[]
    let mut cur := startKey
    let mut steps := 0
    while !cache.contains cur && !queued.contains cur && steps < 64 do
      chain := chain.push cur
      queued := queued.insert cur
      steps := steps + 1
      match parents[cur]? with
      | some (parentKey, _) => cur := parentKey
      | none => break
    for i in [:chain.size] do
      needed := needed.push chain[chain.size - 1 - i]!
  if needed.isEmpty then return cache
  -- Group into dependency levels so every level runs in parallel.
  let mut out := cache
  let mut pending := needed
  while !pending.isEmpty do
    let mut ready : Array (NameMode × Moves) := #[]
    let mut rest : Array (NameMode × Moves) := #[]
    for key in pending do
      if out.contains key then continue
      match parents[key]? with
      | some (parentKey, _) =>
        if out.contains parentKey then ready := ready.push key
        else rest := rest.push key
      | none => ready := ready.push key
    if ready.isEmpty then
      -- Break any unexpected cycle by computing remaining keys directly.
      ready := rest
      rest := #[]
    let snapshot := out
    let jobs ← ready.mapM fun key =>
      IO.asTask (IO.lazyPure fun _ =>
        let computed := match parents[key]? with
          | some (parentKey, suffixMoves) =>
            match snapshot[parentKey]? with
            | some (some parentStart) => replayMovesFrom p parentStart suffixMoves
            | some none => none
            | none => replayMovesFrom p ⟨{names := key.1}, {}, none, []⟩ key.2
          | none => replayMovesFrom p ⟨{names := key.1}, {}, none, []⟩ key.2
        (key, computed))
    for job in jobs do
      let (key, computed) ← IO.wait job >>= IO.ofExcept
      out := out.insert key computed
    pending := rest
  return out

/-- Each round reads one snapshot. Unresolved plans keep their slices and
retry unfinished title searches alongside newly admitted roots and checkpoints. -/
def discover (p : Program) (graph : Graph) (tasks : Array Task) (idx : Tags) (initial : Corpus)
    (proved : Proved := {}) (c : Catalog := {}) (book : Array Guide.Section := #[])
    (diags : Std.HashMap (String × String) SearchDiag := {}) : IO Discovery := do
  let ret := graph.returnDistances
  let guardMask := titleGuardMask p
  let stateKey := titleKeyStateWithMask guardMask
  let mut d : Discovery := ⟨initial,proved,diags,0⟩
  let mut pending := tasks.map fun t => ({task := t} : Pending)
  let mut pointOffset := 0
  let mut titleOffset := 0
  let mut frontier : TitleRoots := {}
  let mut checkedSize : Option Nat := none
  let mut round := 0
  let mut dispatched := 0
  let mut advanceNanos := 0
  let mut solveNanos := 0
  let mut sliceCache : SliceCache := {}
  let mut edgeStarts : Std.HashMap (NameMode × Moves) (Option EdgeStart) := {}
  let mut deferredTitles : Array (State × Path) := #[]
  let mut sharedSuffixCache : SharedSuffixCache := {}
  while !pending.isEmpty do
    round := round+1
    let db := d.db
    if checkedSize != some db.traces.size || round % 100 == 0 then
      let timing := if round > 1 then
        s!", steady advance {advanceNanos/1000000} ms, steady solve {solveNanos/1000000} ms" else ""
      IO.println s!"Worklist round {round}: {pending.size} tasks, {db.traces.size} replays, {dispatched} task dispatches{timing}."
      (← IO.getStdout).flush
    let mut points : Std.HashMap Cursor (Array Checkpoint) := {}
    let mut newRoots := #[]
    for i in [pointOffset:db.newPoints.size] do
      let (pos,point) := db.newPoints[i]!
      points := points.insert pos ((points[pos]?.getD #[]).push point)
      newRoots := newRoots.push point.path
    let titles := db.titles.extract titleOffset db.titles.size
    pointOffset := db.newPoints.size
    titleOffset := db.titles.size
    let advanceStart ← IO.monoNanosNow
    let (nextFrontier,evolved) ← frontier.advanceIO p guardMask (titles ++ newRoots) 192
    let advanceEnd ← IO.monoNanosNow
    if round > 1 then advanceNanos := advanceNanos + (advanceEnd-advanceStart)
    frontier := nextFrontier
    let roots := titles ++ evolved
    if !(roots.isEmpty && deferredTitles.isEmpty && points.isEmpty && (frontier.head < frontier.queue.size)) then
      let changed := checkedSize != some db.traces.size
      checkedSize := some db.traces.size
      -- A condition parent verified by the final report makes every remaining
      -- witness/choice search under it redundant. Evaluate each parent once per
      -- snapshot and keep the count of tasks that were not already retired.
      if changed then
        let (next,withdrawn) := retireSatisfied p c book db d.proved pending
        pending := next
        if withdrawn > 0 then d := {d with withdrawn := d.withdrawn + withdrawn}
      -- Deduplicate within this round and pre-key canonical title states once.
      -- Only each task's retirement records can rule out a canonical state across rounds.
      let mut seenTitleStates : Std.HashSet State := {}
      let mut keyedStateRoots : Array (State × Path) := #[]
      for (key, title) in deferredTitles do
        if seenTitleStates.contains key then continue
        seenTitleStates := seenTitleStates.insert key
        keyedStateRoots := keyedStateRoots.push (key, title)
      for title in roots do
        let key := stateKey title.state
        if seenTitleStates.contains key then continue
        seenTitleStates := seenTitleStates.insert key
        keyedStateRoots := keyedStateRoots.push (key, title)
      let solveStart ← IO.monoNanosNow
      let mut candidates : Array Pending := #[]
      let mut retry := #[]
      for entry in pending do
        if d.proved.contains entry.task.key then continue
        -- History-sensitive tasks still receive every real prefix; only the
        -- state-only tasks share one deduplicated ordered root list per round.
        let allCached :=
          if entry.task.titleStateOnly then
            if roots.isEmpty then !entry.hasDeferredTitles
            else keyedStateRoots.all fun (key, _) => entry.searchedStates.contains key
          else
            roots.all fun t => entry.cached t stateKey
        if !changed && points.isEmpty && allCached then
          retry := retry.push entry
          if frontier.limited then
            let key := entry.task.reportKey
            let base := d.diags[key]?.getD {}
            let diag := {base with titleFrontierLimited := true}
            d := {d with diags := d.diags.insert key diag}
          continue
        candidates := candidates.push entry
      let uncovered : Array Pending ← if changed then do
          let coverJobs ← candidates.mapM fun entry =>
            IO.asTask (IO.lazyPure fun _ => entry.task.covered db)
          let mut out := #[]
          for (entry, job) in candidates.zip coverJobs do
            unless (← IO.wait job >>= IO.ofExcept) do
              out := out.push entry
          pure out
        else pure candidates
      let mut plansToPrepare : Array (Array Observation) := #[]
      for entry in uncovered do
        if entry.plans.isSome then continue
        for plan in entry.task.plans do
          plansToPrepare := plansToPrepare.push plan.toArray
      if !plansToPrepare.isEmpty then
        sliceCache ← populateSliceCache graph ret sliceCache plansToPrepare
      -- When checkpoints exist, run `titleStateOnly` checkpoint search first so
      -- checkpoint-solved tasks and budget-exhausted plans skip suffix precomputation.
      let mut added := false
      let mut postPoints : Array (Pending × Option (Array Nat)) := #[]
      if !points.isEmpty && uncovered.any (fun e => e.task.titleStateOnly) then
        let mut ptJobs : Array (Option (_root_.Task (Except IO.Error (Pending × Option (Path × Nat × Nat) × SearchDiag × Array Nat)))) := #[]
        for entry in uncovered do
          if entry.task.titleStateOnly then
            ptJobs := ptJobs.push (some (← IO.asTask (IO.lazyPure fun _ =>
              solvePointsOnly p graph ret entry points sliceCache)))
          else
            ptJobs := ptJobs.push none
        for (entry, job?) in uncovered.zip ptJobs do
          match job? with
          | none => postPoints := postPoints.push (entry, none)
          | some job =>
            let (entry, found, diag, rem) ← IO.wait job >>= IO.ofExcept
            let key := entry.task.reportKey
            let merged := (d.diags[key]?.getD {}).merge diag
            let merged := if frontier.limited then {merged with titleFrontierLimited := true} else merged
            d := {d with diags := d.diags.insert key merged}
            if let some (path, cut, stop) := found then
              unless d.proved.contains entry.task.key do
                let trace := d.db.traces.size
                let db ← IO.ofExcept (d.db.add p idx (if entry.task.extend then continueFork p path else path))
                d := {d with db, proved := d.proved.insert entry.task.key ⟨cut, stop, trace⟩}
                added := true
            else if keyedStateRoots.isEmpty then
              retry := retry.push entry
            else
              postPoints := postPoints.push (entry, some rem)
      else
        for entry in uncovered do
          postPoints := postPoints.push (entry, none)
      -- Precompute unique uncached canonical suffix queries for active
      -- `titleStateOnly` tasks grouped by `(goals, historySites)` in parallel,
      -- capping each group strictly to 192 expansions per round.
      let mut groupOrder : Array (Array Observation × List Cursor) := #[]
      let mut groupData : Std.HashMap (Array Observation × List Cursor)
          (Array Slice × Std.HashSet Cursor × Array State × Std.HashSet State) := {}
      let mut readyUncovered : Array (Pending × Option (Array Nat)) := #[]
      for (entry, preRem) in postPoints do
        if entry.task.titleStateOnly && !keyedStateRoots.isEmpty then
          let (entry, plans) := prepareEntryPlans graph ret sliceCache entry
          readyUncovered := readyUncovered.push (entry, preRem)
          let hKey := historyKey entry.task.historySites
          for (key, _) in keyedStateRoots do
            if entry.searchedStates.contains key then continue
            for planIdx in [:plans.size] do
              if entry.searchedPlanStates.contains (planIdx, key) then continue
              if let some remArr := preRem then
                if remArr[planIdx]?.getD 0 == 0 then continue
              let plan := plans[planIdx]!
              let cacheKey : SharedSuffixKey := ⟨plan.goals, hKey, key⟩
              if sharedSuffixCache.contains cacheKey then continue
              let gKey := (plan.goals, hKey)
              match groupData[gKey]? with
              | some (slices, hSites, states, stateSet) =>
                unless stateSet.contains key do
                  groupData := groupData.insert gKey (slices, hSites, states.push key, stateSet.insert key)
              | none =>
                groupOrder := groupOrder.push gKey
                groupData := groupData.insert gKey (plan.slices, entry.task.historySites, #[key], ({} : Std.HashSet State).insert key)
        else
          readyUncovered := readyUncovered.push (entry, preRem)
      if !groupOrder.isEmpty then
        let suffixJobs ← groupOrder.mapM fun gKey =>
          let (slices, hSites, states, _) := groupData[gKey]!
          IO.asTask (IO.lazyPure fun _ => Id.run do
            let mut results : Array (SharedSuffixKey × SuffixSearchReport) := #[]
            let mut rem := 192
            for key in states do
              if rem == 0 then break
              let report := collectTitleSuffixes p graph ret gKey.1 slices key rem hSites
              if report.exhausted || rem == 192 then
                results := results.push (⟨gKey.1, gKey.2, key⟩, report)
              if report.hitExpandedLimit || report.hitPoppedLimit || report.expanded >= rem then
                rem := 0
              else
                rem := rem - report.expanded
            return results)
        for job in suffixJobs do
          let results ← IO.wait job >>= IO.ofExcept
          for (cacheKey, report) in results do
            sharedSuffixCache := sharedSuffixCache.insert cacheKey report
      if readyUncovered.any (fun (e, _) => !e.task.titleStateOnly && e.task.acceptsFrom.isSome) then
        edgeStarts ← ensureEdgeStarts p frontier.parents edgeStarts roots
      let mut workers := #[]
      for (entry, preRem) in readyUncovered do
        let starts := if entry.task.titleStateOnly then #[] else roots
        let preKeyed := if entry.task.titleStateOnly then some keyedStateRoots else none
        workers := workers.push (← IO.asTask (IO.lazyPure fun _ =>
          solvePending p graph ret entry points starts sliceCache edgeStarts sharedSuffixCache guardMask preRem preKeyed))
      for worker in workers do
        let (entry,found,diag) ← IO.wait worker >>= IO.ofExcept
        let key := entry.task.reportKey
        let merged := (d.diags[key]?.getD {}).merge diag
        let merged := if frontier.limited then {merged with titleFrontierLimited := true} else merged
        d := {d with diags := d.diags.insert key merged}
        if let some (path,cut,stop) := found then
          unless d.proved.contains entry.task.key do
            let trace := d.db.traces.size
            let db ← IO.ofExcept (d.db.add p idx (if entry.task.extend then continueFork p path else path))
            d := {d with db,proved := d.proved.insert entry.task.key ⟨cut,stop,trace⟩}
            added := true
        else retry := retry.push entry
      let solveEnd ← IO.monoNanosNow
      if round > 1 then solveNanos := solveNanos + (solveEnd-solveStart)
      dispatched := dispatched + candidates.size
      -- Checkpoints and earlier titles share each plan's budget. Only tasks
      -- with unfinished searches need to inspect the roots again. Full-budget
      -- limits retire a plan just like exhaustion, so drain rounds make progress.
      let starved := retry.filter (·.hasDeferredTitles)
      deferredTitles :=
        if starved.isEmpty then #[]
        else keyedStateRoots.filter fun (key, _) =>
          starved.any fun entry => !entry.searchedStates.contains key
      unless added || !deferredTitles.isEmpty || (frontier.head < frontier.queue.size) do break
      pending := retry
  IO.println s!"Worklist finished after {round} rounds with {d.db.traces.size} replays, {d.withdrawn} unproved derived tasks withdrawn before dispatch after their condition passed, steady advance {advanceNanos/1000000} ms, steady solve {solveNanos/1000000} ms."
  (← IO.getStdout).flush
  return d


inductive EntryPass where
  | title | checkpoint | inventory | transfer | neighbors | finish
  deriving BEq

def EntryPass.label : EntryPass → String
  | .title => "title"
  | .checkpoint => "checkpoint"
  | .inventory => "inventory"
  | .transfer => "transfer"
  | .neighbors => "neighbors"
  | .finish => "finish"

/-- Share title preconditions across open declarations. Search guard inventories
first so a school save can use an entry unlocked by one of those searches. -/
private def entryInventories (p : Program) (graph : Graph) (cg : CallGraph)
    (tasks : Array Task) (idx : Tags) (db : Corpus) (phaseCache : PhaseCache) :
    IO (Corpus × PhaseCache) := do
  let mut saves := #[]
  let mut guards := #[]
  for task in tasks do
    for goal in task.plans.flatten do
      let predicates := goal.branch.toList ++ goal.scope.toList
      if predicates.isEmpty then continue
      let some point := db.pool[goal.cursor]?.bind (·[0]?) | continue
      let some entry := point.path.moves.findSome? (fun (a,_) => match a with
        | .enter j => some j | _ => none) | continue
      unless saves.contains (entry,goal) do saves := saves.push (entry,goal)
      for pred in predicates do
        unless guards.contains (entry,pred) do guards := guards.push (entry,pred)
  let profiles := Thunk.mk fun _ => certifiedInputRuns p
  let integrate := fun (base : Corpus) (workers : Array (_root_.Task (Except IO.Error (Option Path)))) => do
    let mut result := base
    for worker in workers do
      if let some title ← IO.wait worker >>= IO.ofExcept then
        let tape := Trace.ofPath title
        unless result.traces.contains tape do
          result ← IO.ofExcept (result.indexTrace p idx tape (some title.state))
    pure result
  let guardJobs ← guards.mapM fun (entry,pred) =>
    IO.asTask (IO.lazyPure fun _ => guardedEntry p graph db entry pred profiles)
  let guarded ← integrate db guardJobs
  let mut saveRequests : Array (List Observation × Std.HashSet Cursor) := #[]
  for (entry,goal) in saves do
    for save in savedEntryGoals p graph guarded entry goal do
      saveRequests := saveRequests.push ([save], {})
  let cache ← phaseCache.precomputeIO graph cg saveRequests
  let saveJobs ← saves.mapM fun (entry,goal) =>
    IO.asTask (savedEntry p graph cg guarded entry goal cache)
  let result ← integrate guarded saveJobs
  return (result, cache)

/-- Jobs are enqueued in plan order, so the first success for each task
wins even when later siblings finish first. -/
def awaitEntryWave (winners : Array (Option Path))
    (jobs : Array (Nat × _root_.Task (Except IO.Error (Option Path)))) :
    IO (Array (Option Path)) := do
  let mut winners := winners
  for (idx, job) in jobs do
    let res ← IO.wait job >>= IO.ofExcept
    if winners[idx]!.isNone && res.isSome then
      winners := winners.set! idx res
  return winners

/-- Search open declarations on a shared snapshot and admit their checked
continuations in declaration order, independently of worker scheduling.
Reuses and returns computed phase layers across passes. -/
def discoverEntriesCached (p : Program) (graph : Graph) (cg : CallGraph) (tasks : Array Task)
    (idx : Tags) (db : Corpus) (missing : Std.HashSet (String × String)) (pass : EntryPass)
    (phaseCache : PhaseCache := {}) : IO (Corpus × PhaseCache) := do
  let pending := tasks.filter fun t => missing.contains t.reportKey && !t.covered db
  if pass == .neighbors then
    let sites := pending.toList.flatMap fun t => t.plans.flatten.map (·.cursor)
    return (← neighboringInputs p idx graph db sites, phaseCache)
  let (db, phaseCache) ← if pass == .inventory then
      entryInventories p graph cg pending idx db phaseCache
    else pure (db, phaseCache)
  let points := if pass == .title then #[] else db.newPoints.map (·.2.path)
  let prepared := pending.map fun task =>
    let plans := task.plans.mergeSort (fun x y => x.length ≥ y.length)
    let accept : Path → Nat → Bool := match task.acceptsFrom with
      | some checkFrom => fun path cut =>
        let tape := Trace.ofPath path
        let stop := tape.moves.foldl (fun n r => n + r.2) 0
        match (replayTraceStarts p tape #[cut])[cut]? with
        | some start => checkFrom tape.names start (tape.slice cut stop) path.state
        | none => false
      | none => fun path cut =>
        let actions := expand path.moves
        task.accepts ⟨path.state.names,actions.take cut,actions.drop cut,path.state⟩
    (task, plans, accept)
  let transferred : Array (Option Path) ←
    if pass == .transfer || pass == .finish then
      prepared.mapM fun (task, plans, accept) =>
        transferPlansIO p graph db plans accept task.titleStateOnly
    else
      pure (Array.mkArray prepared.size none)
  if pass == .transfer then
    let mut result := db
    for ((task, _, _), path?) in prepared.zip transferred do
      if let some path := path? then
        unless result.traces.size > db.traces.size && task.covered result do
          result ← IO.ofExcept (result.add p idx (continueFork p path))
    return (result, phaseCache)
  -- Escalate fuel in stages so solvable plans finish before deep searches run.
  let budgets : List Nat :=
    if pass == .finish then [100000, 500000, 5000000]
    else if pass == .inventory then [100000, 500000]
    else [100000]
  let mut phaseRequests : Array (List Observation × Std.HashSet Cursor) := #[]
  let mut openCount := 0
  for ((task, plans, _), path?) in prepared.zip transferred do
    if path?.isSome then continue
    openCount := openCount + 1
    let sites := if pass == .inventory || pass == .finish then {} else task.historySites
    for plan in plans do
      phaseRequests := phaseRequests.push (plan, sites)
  let passCache ← phaseCache.precomputeIO graph cg phaseRequests
  let foundPaths : Array (Option Path) ←
    if openCount < 8 then
      let planArrays := prepared.map fun (_, plans, _) => plans.toArray
      let wonFlags ← planArrays.mapM fun plans => plans.mapM fun _ => IO.mkRef false
      let mut winners := transferred
      for tierBudget in budgets do
        let mut planOffset := 0
        while true do
          let mut active := 0
          for idx in [:prepared.size] do
            if winners[idx]!.isNone && planOffset < planArrays[idx]!.size then
              active := active + 1
          if active == 0 then break
          let batchSize := max 1 ((4 + active - 1) / active)
          let mut waveJobs : Array (Nat × _root_.Task (Except IO.Error (Option Path))) := #[]
          for off in [:batchSize] do
            let pIdx := planOffset + off
            for ((task, _, accept), idx) in prepared.zip (Array.range prepared.size) do
              if winners[idx]!.isSome then continue
              let some plan := planArrays[idx]![pIdx]? | continue
              let sites := if pass == .inventory || pass == .finish then {} else task.historySites
              let skip := task.key.1 == "includesSkipped"
              let flags := wonFlags[idx]!
              let some ownWon := flags[pIdx]? | continue
              let job ← IO.asTask (searchEntry p graph cg plan db.titles points sites skip accept
                tierBudget passCache (some ⟨flags.extract 0 pIdx, ownWon⟩))
              waveJobs := waveJobs.push (idx, job)
          winners ← awaitEntryWave winners waveJobs
          planOffset := planOffset + batchSize
      pure winners
    else
      let taskJobs ← (prepared.zip transferred).mapM fun ((task, plans, accept), path?) => do
        if let some path := path? then
          return ← IO.asTask (pure (some path))
        let sites := if pass == .inventory || pass == .finish then {} else task.historySites
        let skip := task.key.1 == "includesSkipped"
        IO.asTask do
          for tierBudget in budgets do
            for plan in plans do
              if let some path ← searchEntry p graph cg plan db.titles points sites
                  skip accept tierBudget passCache none then return some path
          return none
      taskJobs.mapM fun w => IO.wait w >>= IO.ofExcept
  let mut result := db
  for ((task, _, _), path?) in prepared.zip foundPaths do
    if let some path := path? then
      unless result.traces.size > db.traces.size && task.covered result do
        result ← IO.ofExcept (result.add p idx (continueFork p path))
  return (result, passCache)

def discoverEntries (p : Program) (graph : Graph) (cg : CallGraph) (tasks : Array Task)
    (idx : Tags) (db : Corpus) (missing : Std.HashSet (String × String)) (pass : EntryPass)
    (phaseCache : PhaseCache := {}) : IO Corpus :=
  (·.1) <$> discoverEntriesCached p graph cg tasks idx db missing pass phaseCache

def query (p : Program) (ids : List String) (sections : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let c ← IO.ofExcept (catalog p sections table)
  let some src := ids.head? | throw (IO.userError "missing starting card")
  let dst := ids.getLast!
  let plans ← IO.ofExcept (objectives c ids)
  let base := tags p sections c
  let idx := base.withSites <| base.sites.map fun _ xs => xs.map fun t =>
    if t.card.id == src && !t.destinations.contains dst then {t with destinations := t.destinations.push dst}
    else t
  let corpus ← initialCorpus p idx
  let key := ("query",String.intercalate " → " ids)
  let sites := (ids.flatMap fun id => (sitesFor c id).toList.flatMap fun s =>
    ((s.prior.getD #[] ++ s.excludedChoices.flatten).map (·.cursor)).toList)
  let accepts := checkEndpoints p c src dst
  let existing := fun (db : Corpus) => (db.edgeHits c.sectionsByNode[src]! src dst ++
      (db.jumps[(src,dst)]?.getD #[])).findSome? fun hit => do
    let cert ← (extract db p hit).toOption
    guard (accepts cert)
    return hit.stop
  let task : Task := {
    key := key
    plans := plans
    covered := fun _ => false
    accepts := accepts
    historySites := Std.HashSet.ofList sites }
  let showResult := fun (steps : Nat) => IO.println s!"{key.2}: {steps} checked steps from the title"
  if let some steps := existing corpus then return ← showResult steps
  let graph := idx.graph p
  let fast ← discover p graph #[task] idx corpus
  if let some hit := fast.proved[key]? then return ← showResult hit.stop
  let expanded ← expandInputs p idx graph corpus (inputRuns p idx corpus.traces) (fun db => (existing db).isSome)
  if let some steps := existing expanded then return ← showResult steps
  let finalSearch ← discover p graph #[task] idx expanded
  if let some hit := finalSearch.proved[key]? then return ← showResult hit.stop
  let cg := callGraph p graph
  let mut db := finalSearch.db
  let mut phaseCache : PhaseCache := {}
  for pass in [EntryPass.title,.checkpoint,.inventory,.finish] do
    let (nextDb, nextCache) ← discoverEntriesCached p graph cg #[task] idx db (.ofList [key]) pass phaseCache
    db := nextDb
    phaseCache := nextCache
    if let some steps := existing db then return ← showResult steps
  throw (IO.userError "no checked witness within the search budget")

/-- Only the final parent condition may withdraw derived siblings. One mapped
side is not enough; both sides withdraw the v=0 and opposite-polarity searches
as well. -/
private def conditionWitnessRetirementTest : IO Unit := do
  let a : Slot := ⟨.f,1⟩
  let b : Slot := ⟨.f,2⟩
  let writer := fun id slot => Scene.mk id #[] (.flat #[⟨1,.set slot (.lit 1)⟩,⟨2,.ret⟩])
  let dest := Scene.mk 30 #[] (.flat #[⟨1,.test (.read a) 1⟩,⟨2,.returnmenu⟩])
  let inverse := Scene.mk 31 #[] (.flat #[
    ⟨1,.test (.bin .eq (.read a) (.lit 0)) 1⟩,⟨2,.returnmenu⟩])
  let first := Scene.mk 1 #[] (.flat #[⟨1,.call 10 0⟩,⟨2,.call 20 0⟩,⟨3,.jump 30 0⟩])
  let onlyA := Scene.mk 2 #[] (.flat #[⟨1,.call 10 0⟩,⟨2,.jump 30 0⟩])
  let onlyB := Scene.mk 3 #[] (.flat #[⟨1,.call 20 0⟩,⟨2,.jump 30 0⟩])
  let empty := Scene.mk 4 #[] (.flat #[⟨1,.jump 30 0⟩])
  let p := Program.mk [first,onlyA,onlyB,writer 10 a,writer 20 b,dest,inverse,empty]
    #[⟨1,1,.lit 1⟩,⟨2,2,.lit 1⟩,⟨3,3,.lit 1⟩,⟨4,4,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let node := fun id kind (point : Guide.ScriptPoint) =>
    ({id,kind,scriptPoints := some #[point],jumps := #[],routeBadges := #[]} : Guide.Node)
  let writerNode := fun id scene => node id "option" {scene := scene,line := 1}
  let parent := {node "conjunct" "condition" {scene := "seen30.ss",line := 1,conjunct := some 0,stage := some 1}
    with
    scriptPoints := some #[
      {scene := "seen30.ss",line := 1,conjunct := some 0,stage := some 1},
      {scene := "seen31.ss",line := 1,stage := some 1}],
    conditionRef := some ⟨"test","A"⟩}
  let ch : Guide.Section := {
    sectionId := "test",route := ""
    subgraphs := #[],nodes := #[writerNode "A" "seen10.ss",writerNode "B" "seen20.ss",parent],edges := #[]}
  let c ← IO.ofExcept (catalog p #[ch] {})
  let pending := (workItems p #[ch] c #[] #[] {only := some .history}).filter
    (·.key.1 == "conditionWitness") |>.map fun t => ({task := t} : Pending)
  unless pending.size == 4 do
    throw (IO.userError "condition witness tasks lost their parent condition")
  unless pending.all (fun e => e.task.reportKey == ("conditionRef","conjunct")) do
    throw (IO.userError "condition witness tasks did not map to their parent condition report row")
  let corpusOf := fun (entries : List Nat) => do
    let mut db : Corpus := {}
    for i in entries do
      let some start := ({} : Path).step p (.enter i)
        | throw (IO.userError "unreachable condition witness fixture")
      db ← IO.ofExcept (db.add p (tags p #[ch] c) (continueFork p start))
    return db
  let oneSided ← corpusOf [0,1]
  let (kept,_) := retireSatisfied p c #[ch] oneSided {} pending
  unless kept.size == pending.size do
    throw (IO.userError "one side of a condition witness withdrew its siblings")
  let full ← corpusOf [0,1,3]
  let (kept,withdrawn) := retireSatisfied p c #[ch] full {} pending
  unless kept.isEmpty && withdrawn == pending.size do
    throw (IO.userError "a complete condition witness did not withdraw every sibling")

/-- Production-built `conditionChoice` siblings: `workItems` derives them from a
parent whose children carry no explicit choice, and the final parent check
resolves each arm through `precedingChoice`. -/
private def conditionChoiceRetirementTest : IO Unit := do
  let slot : Slot := ⟨.f,0⟩
  let code := Code.flat #[
    ⟨10,.menu slot #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨20,.test (.bin .eq (.read slot) (.lit 0)) 2⟩,
    ⟨30,.returnmenu⟩]
  let p : Program := ⟨[Scene.mk 40 #[] code],#[⟨1,40,.lit 1⟩],⟨.g,0⟩,#[],#[]⟩
  let menuSite : Cursor := ⟨40,0⟩
  let guardSite : Cursor := ⟨40,1⟩
  let guard : Expr := .bin .eq (.read slot) (.lit 0)
  let ref := fun (id : String) => (⟨"test",id⟩ : Guide.Ref)
  let bare : String → String → Guide.Node := fun id kind =>
    ({id,kind,jumps := #[],routeBadges := #[]} : Guide.Node)
  let parent : Guide.Node := {(bare "parent" "condition") with conditionRef := some (ref "menuA")}
  let child := bare "child" "option"
  let nodes : Std.HashMap String Guide.Node :=
    ({} : Std.HashMap String Guide.Node).insert "parent" parent
      |>.insert "child" child
      |>.insert "menuA" (bare "menuA" "selection")
      |>.insert "opt1" (bare "opt1" "option") |>.insert "opt2" (bare "opt2" "option")
  let sections : Std.HashMap String String :=
    ({} : Std.HashMap String String).insert "parent" "test"
      |>.insert "child" "test" |>.insert "menuA" "test"
      |>.insert "opt1" "test" |>.insert "opt2" "test"
  let siteAt := fun (cursor : Cursor) => (⟨cursor,none,none,none,0⟩ : Observation)
  let goals : Std.HashMap String (Array Observation) :=
    ({} : Std.HashMap String (Array Observation)).insert "menuA" #[siteAt menuSite]
      |>.insert "opt1" #[⟨menuSite,some (.choose 0),none,none,0⟩]
      |>.insert "opt2" #[⟨menuSite,some (.choose 1),none,none,0⟩]
      |>.insert "parent" #[siteAt guardSite]
      |>.insert "child" #[⟨guardSite,none,some (guard,true),none,0⟩]
  let ch : Guide.Section := {
    sectionId := "test",route := ""
    subgraphs := #[],nodes := #[parent,child],
    edges := #[⟨"e1","parent","child",none⟩]}
  let c : Catalog := {
    chapters := ({} : Std.HashMap String Guide.Section).insert "test" ch
    nodes,sectionsByNode := sections,goals
    menuPairs := #[("menuA","opt1"),("menuA","opt2")] }
  let pending := (workItems p #[ch] c #[] #[] {only := some .history}).map
    fun t => ({task := t} : Pending)
  unless pending.size == 2 && pending.all (fun e =>
      e.task.key.1.startsWith "conditionChoice/parent/") do
    throw (IO.userError "workItems did not derive the conditionChoice sibling group")
  unless pending.all (fun e => e.task.reportKey == ("conditionRef","parent")) do
    throw (IO.userError "condition choice tasks did not map to their parent condition report row")
  let mut db : Corpus := {}
  for i in [0,1] do
    let some entered := ({} : Path).step p (.enter 0)
      | throw (IO.userError "unreachable condition choice fixture")
    let some chosen := entered.step p (.choose i)
      | throw (IO.userError "unreachable condition choice arm")
    let some ended := chosen.step p .advance
      | throw (IO.userError "unreachable condition choice guard")
    db ← IO.ofExcept (db.add p (tags p #[ch] c) ended)
  let (kept,withdrawn) := retireSatisfied p c #[ch] db {} pending
  unless kept.isEmpty && withdrawn == pending.size do
    throw (IO.userError "a complete condition choice did not withdraw its sibling group")

/-- Explicit condition children withdraw only when every required child already
has choice evidence. -/
private def conditionExplicitChoiceTest : IO Unit := do
  let code := Code.flat #[
    ⟨10,.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]⟩,
    ⟨11,.returnmenu⟩]
  let p : Program := ⟨[Scene.mk 40 #[] code],#[⟨1,40,.lit 1⟩],⟨.g,0⟩,#[],#[]⟩
  let ref := fun (id : String) => (⟨"test",id⟩ : Guide.Ref)
  let bare : String → String → Guide.Node := fun id kind =>
    ({id,kind,jumps := #[],routeBadges := #[]} : Guide.Node)
  let parent : Guide.Node := {(bare "parent" "condition") with conditionRef := some (ref "menuA")}
  let option : String → String → Guide.Node := fun id opt =>
    {(bare id "option") with choiceRef := some (ref opt)}
  let c1 := option "c1" "opt1"
  let c2 := option "c2" "opt2"
  let nodes : Std.HashMap String Guide.Node :=
    ({} : Std.HashMap String Guide.Node).insert "parent" parent
      |>.insert "c1" c1 |>.insert "c2" c2
      |>.insert "menuA" (bare "menuA" "selection")
      |>.insert "opt1" (bare "opt1" "option") |>.insert "opt2" (bare "opt2" "option")
  let sections : Std.HashMap String String :=
    ({} : Std.HashMap String String).insert "parent" "test"
      |>.insert "c1" "test" |>.insert "c2" "test"
      |>.insert "menuA" "test" |>.insert "opt1" "test" |>.insert "opt2" "test"
  let menuSite : Cursor := ⟨40,0⟩
  let guardSite : Cursor := ⟨40,1⟩
  let siteAt := fun (cursor : Cursor) => (⟨cursor,none,none,none,0⟩ : Observation)
  let branch := fun (cursor : Cursor) =>
    (⟨cursor,none,some (.lit 1,true),none,0⟩ : Observation)
  let goals : Std.HashMap String (Array Observation) :=
    ({} : Std.HashMap String (Array Observation)).insert "menuA" #[siteAt menuSite]
      |>.insert "opt1" #[⟨menuSite,some (.choose 0),none,none,0⟩]
      |>.insert "opt2" #[⟨menuSite,some (.choose 1),none,none,0⟩]
      |>.insert "parent" #[siteAt guardSite]
      |>.insert "c1" #[branch guardSite] |>.insert "c2" #[branch guardSite]
  let ch : Guide.Section := {
    sectionId := "test",route := ""
    subgraphs := #[],nodes := #[parent,c1,c2],
    edges := #[⟨"e1","parent","c1",none⟩,⟨"e2","parent","c2",none⟩]}
  let c : Catalog := {
    chapters := ({} : Std.HashMap String Guide.Section).insert "test" ch
    nodes,sectionsByNode := sections,goals
    menuPairs := #[("menuA","opt1"),("menuA","opt2")] }
  let task := fun (child opt) => ({
    key := ("conditionChoice/parent/" ++ opt,child)
    reportKey := ("conditionRef","parent")
    plans := ([] : List (List Observation))
    covered := fun _ => false
    accepts := fun _ => false } : Task)
  let pending := #[({task := task "c1" "opt1"} : Pending),
    ({task := task "c2" "opt2"} : Pending)]
  let both : Proved := ({} : Proved).insert ("choiceRef","c1") ⟨0,5,0⟩
    |>.insert ("choiceRef","c2") ⟨0,7,0⟩
  let (kept,withdrawn) := retireSatisfied p c #[ch] {} both pending
  unless kept.isEmpty && withdrawn == 2 do
    throw (IO.userError "a complete condition choice did not withdraw its siblings")
  let onlyFirst : Proved := ({} : Proved).insert ("choiceRef","c1") ⟨0,5,0⟩
  let (kept,withdrawn) := retireSatisfied p c #[ch] {} onlyFirst pending
  unless kept.size == 2 && withdrawn == 0 do
    throw (IO.userError "a condition choice without child evidence withdrew its siblings")

/-- Two distinct prefixes sharing a `title.state` must run forward VM suffix
search only once while both prefixes are tested by `accept` with accurate
grafted `cut` offsets. A state with zero suffix completions retires immediately
into `searchedStates` even for history-sensitive tasks. -/
def checkSuffixSearchCache : IO Unit := do
  -- Entry 0: menu at 1:0 (2 choices), then returnmenu at 1:1.
  let code := Code.flat #[
    ⟨10, .menu ⟨.f, 0⟩ #[⟨1, some 1⟩, ⟨2, some 2⟩]⟩,
    ⟨11, .returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1, 1, .lit 1⟩], ⟨.g, 0⟩, #[], #[]⟩
  let goal : Observation := ⟨⟨1, 0⟩, some (.choose 1), none, none, 0⟩
  let graph := buildGraph p #[goal]
  let ret := graph.returnDistances
  -- Two distinct prefixes sharing the exact same title state (`cursor = none`).
  let sharedState : State := {}
  let prefixA : Path := { state := sharedState, moves := [(.enter 0, 1)] }
  let prefixB : Path := { state := sharedState, moves := [(.advance, 2), (.enter 0, 1)] }
  -- Round 1: accept rejects both prefixes (checks exact grafted cut = prefixLen + 1).
  let taskRejectAll : Task := {
    key := ("test", "suffixCacheReject")
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun _ => false
    titleStateOnly := false }
  let (entry1, found1, diag1) := solvePending p graph ret { task := taskRejectAll } {} #[prefixA]
  unless found1.isNone do
    throw (IO.userError "reject-all task unexpectedly found a witness")
  unless diag1.expandedStates > 0 && diag1.checkerRejections == 1 do
    throw (IO.userError s!"first prefix did not expand once and reject once: expanded={diag1.expandedStates}, rejections={diag1.checkerRejections}")
  unless entry1.cached prefixA && !entry1.cached prefixB do
    throw (IO.userError "first prefix was not retired by prefix alone")
  -- Round 2: second prefix with the same title.state must reuse cached suffixes
  -- with zero additional forward VM expansions.
  let (entry2, found2, diag2) := solvePending p graph ret entry1 {} #[prefixB]
  unless found2.isNone do
    throw (IO.userError "reject-all task unexpectedly found a witness on round 2")
  unless diag2.expandedStates == 0 && diag2.checkerRejections == 1 do
    throw (IO.userError s!"second prefix re-ran forward VM search instead of reusing suffix cache: expanded={diag2.expandedStates}, rejections={diag2.checkerRejections}")
  unless entry2.cached prefixB do
    throw (IO.userError "second prefix was not retired after cached suffix rejection")
  -- Both prefixes in one call: accept rejects prefixA (history length 2: [enter 0, enter 0])
  -- and accepts prefixB (history length 4: [enter 0, advance, advance, enter 0], actions [choose 1]).
  let taskAcceptB : Task := {
    key := ("test", "suffixCacheAcceptB")
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun cert =>
      cert.history == [.enter 0, .advance, .advance, .enter 0] &&
        cert.actions == [.choose 1]
    titleStateOnly := false }
  let (_, foundB, diagB) := solvePending p graph ret { task := taskAcceptB } {} #[prefixA, prefixB]
  match foundB with
  | none => throw (IO.userError "grafted suffix search failed to accept second prefix")
  | some (path, cut, stop) =>
    unless cut == 4 && stop == 5 && expand path.moves == [.enter 0, .advance, .advance, .enter 0, .choose 1] do
      throw (IO.userError s!"grafted witness had wrong cut/stop/moves: cut={cut}, stop={stop}")
    unless diagB.expandedStates == diag1.expandedStates && diagB.checkerRejections == 1 do
      throw (IO.userError s!"two prefixes sharing a state did not share one VM search: expanded={diagB.expandedStates}, expected={diag1.expandedStates}, rejections={diagB.checkerRejections}")
  -- Zero-completion state retires into searchedStates immediately even when titleStateOnly = false.
  let unreachableGoal : Observation := ⟨⟨1, 0⟩, some (.choose 0), some (.bin .eq (.read ⟨.f, 0⟩) (.lit 99), true), none, 0⟩
  let uGraph := buildGraph p #[unreachableGoal]
  let uRet := uGraph.returnDistances
  let taskZero : Task := {
    key := ("test", "suffixCacheZero")
    plans := [[unreachableGoal]]
    covered := fun _ => false
    accepts := fun _ => true
    titleStateOnly := false }
  let (entryZero, foundZero, _) := solvePending p uGraph uRet { task := taskZero } {} #[prefixA]
  unless foundZero.isNone && entryZero.cached prefixA && entryZero.cached prefixB do
    throw (IO.userError "zero-completion state did not retire into searchedStates")

/-- An unset flag bypasses a menu whose result is dead at the goal. Both paths reach
the goal, but only the path through the menu satisfies the checker. -/
def checkTitleMenuBypass : IO Unit := do
  let flag : Slot := ⟨.g, 1⟩
  let code := Code.flat #[
    ⟨10, .test (.read flag) 2⟩,
    ⟨11, .menu ⟨.f, 0⟩ #[⟨1, some 1⟩]⟩,
    ⟨12, .menu ⟨.f, 1⟩ #[⟨1, some 1⟩, ⟨2, some 2⟩]⟩,
    ⟨13, .returnmenu⟩]
  let setup := Code.flat #[⟨20, .set flag (.lit 1)⟩, ⟨21, .returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code, Scene.mk 2 #[] setup],
    #[⟨1, 1, .lit 1⟩, ⟨2, 2, .lit 1⟩], ⟨.g, 0⟩, #[], #[]⟩
  let first : Path := {}
  let some second := [Action.enter 1, .advance, .advance].foldlM (Path.step p) first
    | throw (IO.userError "failed to set the title flag")
  let goal : Observation := ⟨⟨1, 2⟩, some (.choose 1), none, none, 0⟩
  let graph := buildGraph p #[goal]
  let ret := graph.returnDistances
  for (kind, stateOnly) in [("choiceRef", true), ("persistentOutcome", false)] do
    let task : Task := {
      key := (kind, "menuBypass")
      plans := [[goal]]
      covered := fun _ => false
      accepts := fun cert => cert.history.contains (.choose 0)
      titleStateOnly := stateOnly }
    let (entry, rejected, diag) := solvePending p graph ret { task } {} #[first]
    unless rejected.isNone && diag.checkerRejections == 1 do
      throw (IO.userError s!"{kind} did not reject the bypass")
    let (_, found, _) := solvePending p graph ret entry {} #[second]
    unless found.isSome do
      throw (IO.userError s!"{kind} skipped the witness through the menu")

/-- Verify `siblingTasks`, `carryCheck`, and non-`fromSave` `badgeTasks` set
`titleStateOnly := true`, while `fromSave` `badgeTasks` keep `titleStateOnly := false`. -/
def checkTaskTitleStateFlags (p : Program) (sections : Array Guide.Section) (table : Guide.Menus) : IO Unit := do
  let c ← IO.ofExcept (catalog p sections table)
  let claims ← IO.ofExcept (persistentClaims p sections c)
  let menus := gameMenus p
  let tasks := workItems p sections c claims menus {}
  -- Carry check tasks in the real guide must be titleStateOnly = true.
  let carryTasks := tasks.filter fun t => t.key.1 == "conditionWitness" && (t.key.2.splitOn "/carry/").length > 1
  unless !carryTasks.isEmpty && carryTasks.all (·.titleStateOnly) do
    throw (IO.userError s!"carryCheck tasks must set titleStateOnly := true (found {carryTasks.size})")
  -- Sibling choice/skip tasks (non-school-save) must be titleStateOnly = true.
  let mut siblingCount := 0
  for ch in sections do
    for n in ch.nodes do
      if n.choiceRef.isSome && siblingDeclared p c ch n && !usesSchoolSave c n && (siblingAnchors p c ch n).isSome then
        let matching := tasks.filter fun t =>
          (t.key.1 == "choiceRef" || t.key.1 == "includesSkipped") && t.key.2 == n.id
        unless !matching.isEmpty && matching.all (·.titleStateOnly) do
          throw (IO.userError s!"siblingTask for {n.id} did not set titleStateOnly := true")
        siblingCount := siblingCount + matching.size
  unless siblingCount > 0 do
    throw (IO.userError "expected at least one siblingTask in the guide")
  -- Real guide badge tasks must match the fromSave classification.
  let realBadges := tasks.filter fun t => t.key.1 == "badge"
  unless !realBadges.isEmpty do
    throw (IO.userError "expected badge tasks in the guide")
  for ch in sections do
    for q in badgeClaims ch do
      let targets := routeTargets q.badge.key
      let expected := !(#[q.id, q.optionId] ++ q.sources ++ targets).any (fun id =>
        (sitesFor c id).any (·.fromSave))
      if let some task := realBadges.find? (·.key.2 == q.key) then
        unless task.titleStateOnly == expected do
          throw (IO.userError s!"badge task {q.key} had titleStateOnly={task.titleStateOnly}, expected {expected}")
  -- Synthetic badgeTasks check: non-fromSave -> true, fromSave -> false.
  let mkBadgeCat (fromSave : Bool) : Guide.Section × Catalog :=
    let sectionId := if fromSave then "after-story" else "test"
    let srcNode : Guide.Node := {
      id := "src", kind := "option", jumps := #[],
      choiceRef := if fromSave then some ⟨"school", "opt"⟩ else none,
      routeBadges := #[{ side := "right", key := "misae", effect := "enter" }] }
    let dstNode : Guide.Node := {
      id := "misae_0140", kind := "event", jumps := #[], routeBadges := #[] }
    let ch : Guide.Section := {
      sectionId, route := "", subgraphs := #[],
      nodes := #[srcNode, dstNode], edges := #[] }
    let obs : Observation := ⟨⟨1, 0⟩, some .advance, none, none, 0⟩
    let cat : Catalog := {
      chapters := ({} : Std.HashMap String Guide.Section).insert sectionId ch
      nodes := ({} : Std.HashMap String Guide.Node).insert "src" srcNode |>.insert "misae_0140" dstNode
      sectionsByNode := ({} : Std.HashMap String String).insert "src" sectionId |>.insert "misae_0140" sectionId
      goals := ({} : Std.HashMap String (Array Observation)).insert "src" #[obs] |>.insert "misae_0140" #[obs] }
    (ch, cat)
  let (chNormal, catNormal) := mkBadgeCat false
  let normalTasks := badgeTasks p catNormal chNormal
  unless normalTasks.size == 1 && normalTasks.all (·.titleStateOnly) do
    throw (IO.userError "non-fromSave badge task did not set titleStateOnly := true")
  let (chSaved, catSaved) := mkBadgeCat true
  let savedTasks := badgeTasks p catSaved chSaved
  unless savedTasks.size == 1 && savedTasks.all (!·.titleStateOnly) do
    throw (IO.userError "fromSave badge task did not keep titleStateOnly := false")

/-- Per-plan retirement for `titleStateOnly` tasks under partial budgets:
when plan 0 exhausts a canonical state while plan 1 is budget-starved by a
checkpoint search (`rem < 192`), plan 0 retires into `searchedPlanStates`
immediately, while plan 1 is retried on the next call and then promotes the
canonical state into `searchedStates`. -/
def checkTitleStatePerPlanRetirement : IO Unit := do
  -- Scene 1 (plan 0): single menu -> returnmenu (exhausts in 1 expansion).
  let s1 := Scene.mk 1 #[] (.flat #[
    ⟨10, .menu ⟨.f, 0⟩ #[⟨1, some 1⟩, ⟨2, some 2⟩]⟩,
    ⟨11, .returnmenu⟩])
  -- Scene 2 (plan 1): menu + counter loop with `.go 1` so `predecessorSeeds`
  -- seeds the checkpoint at `⟨2, 0⟩` and each loop iteration consumes 1 expansion.
  let counter : Slot := ⟨.f, 1⟩
  let s2 := Scene.mk 2 #[] (.flat #[
    ⟨20, .menu ⟨.f, 2⟩ #[⟨1, some 1⟩, ⟨2, some 2⟩]⟩,
    ⟨21, .set counter (.bin .add (.read counter) (.bin .add (.read ⟨.f, 2⟩) (.lit 1)))⟩,
    ⟨22, .test (.bin .eq (.read counter) (.lit 500)) 4⟩,
    ⟨23, .returnmenu⟩,
    ⟨24, .go 1⟩])
  let p : Program := ⟨[s1, s2], #[⟨1, 1, .lit 1⟩, ⟨2, 2, .lit 1⟩], ⟨.g, 0⟩, #[], #[]⟩
  let goal0 : Observation := ⟨⟨1, 0⟩, some (.choose 1), none, none, 0⟩
  let goal1 : Observation := ⟨⟨2, 3⟩, some .advance, none, none, 0⟩
  let graph := buildGraph p #[goal0, goal1]
  let ret := graph.returnDistances
  let task : Task := {
    key := ("test", "perPlanRetirement")
    plans := [[goal0], [goal1]]
    covered := fun _ => false
    accepts := fun _ => false
    titleStateOnly := true }
  -- Checkpoint at scene 2 pc 0 with counter=490 consumes ~10 expansions on plan 1,
  -- leaving 0 < rem < 192 when plan 1 searches the title root (which then hits limit).
  let cpPath : Path := { state := { cursor := some ⟨2, 0⟩, regs := [(counter, 490)] }, moves := [(.enter 1, 1)] }
  let cp : Checkpoint := ⟨cpPath, {}, ⟨0, 1, 0⟩, []⟩
  let points : Std.HashMap Cursor (Array Checkpoint) := ({} : Std.HashMap Cursor (Array Checkpoint)).insert ⟨2, 0⟩ #[cp]
  let title : Path := { state := {}, moves := [] }
  let key := titleKeyState p title.state
  -- Round 1: plan 0 exhausts key and retires (0, key); plan 1 hits limit with rem < 192 and does not retire.
  let (entry1, found1, diag1) := solvePending p graph ret { task } points #[title]
  unless found1.isNone do
    throw (IO.userError "perPlanRetirement unexpectedly found a witness")
  unless entry1.searchedPlanStates.contains (0, key) && !entry1.searchedPlanStates.contains (1, key) do
    throw (IO.userError "expected plan 0 to retire into searchedPlanStates while partial-budget plan 1 stays unretired")
  unless !entry1.cached title (titleKeyState p) do
    throw (IO.userError "state should not be fully cached while plan 1 is unretired")
  unless diag1.checkerRejections >= 1 do
    throw (IO.userError s!"expected at least 1 rejection on round 1, got {diag1.checkerRejections}")
  -- Round 2 (no checkpoints, fresh 192 budget): plan 0 is skipped (0 rejections),
  -- plan 1 completes a full 192-step search and retires (1, key), promoting key to searchedStates.
  let (entry2, found2, diag2) := solvePending p graph ret entry1 {} #[title]
  unless found2.isNone do
    throw (IO.userError "perPlanRetirement unexpectedly found a witness on round 2")
  unless diag2.checkerRejections == 0 do
    throw (IO.userError s!"plan 0 was re-evaluated on round 2 despite retirement: rejections={diag2.checkerRejections}")
  unless entry2.cached title (titleKeyState p) && entry2.searchedPlanStates.isEmpty do
    throw (IO.userError "state was not promoted to searchedStates after all plans retired")

/-- Cross-task suffix sharing via `SharedSuffixCache`: two `titleStateOnly` tasks
with identical `(goals, historySites)` share one precomputed `SuffixSearchReport`,
evaluate their distinct checkers accurately with `graftMoves`, and retire the state. -/
def checkSharedSuffixCacheAcrossTasks : IO Unit := do
  let code := Code.flat #[
    ⟨10, .menu ⟨.f, 0⟩ #[⟨1, some 1⟩, ⟨2, some 2⟩]⟩,
    ⟨11, .set ⟨.g, 1⟩ (.lit 1)⟩,
    ⟨12, .returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code], #[⟨1, 1, .lit 1⟩], ⟨.g, 0⟩, #[], #[]⟩
  let goal : Observation := ⟨⟨1, 0⟩, some (.choose 1), none, none, 0⟩
  let graph := buildGraph p #[goal]
  let ret := graph.returnDistances
  let guardMask := titleGuardMask p
  let title : Path := { state := { regs := [(⟨.f, 9⟩, 42)] }, moves := [(.enter 0, 1)] }
  let key := titleKeyStateWithMask guardMask title.state
  -- Precompute once in SharedSuffixCache at budget 192.
  let goals := #[goal]
  let slices := prepare graph ret goals
  let report := collectTitleSuffixes p graph ret goals slices key 192 {}
  let cacheKey : SharedSuffixKey := ⟨goals, [], key⟩
  let sharedCache : SharedSuffixCache := ({} : SharedSuffixCache).insert cacheKey report
  let taskReject : Task := {
    key := ("test", "sharedReject")
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun _ => false
    titleStateOnly := true }
  let taskAccept : Task := {
    key := ("test", "sharedAccept")
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun cert => cert.actions == [.choose 1]
    acceptsFrom := some fun _ _ actions _ => actions == [.choose 1]
    titleStateOnly := true }
  let (eReject, fReject, dReject) :=
    solvePending p graph ret { task := taskReject } {} #[title] {} {} sharedCache guardMask
  unless fReject.isNone && dReject.checkerRejections == 1 && eReject.cached title (titleKeyStateWithMask guardMask) do
    throw (IO.userError "reject task failed to evaluate and retire from SharedSuffixCache")
  let (_, fAccept, _) :=
    solvePending p graph ret { task := taskAccept } {} #[title] {} {} sharedCache guardMask
  match fAccept with
  | none => throw (IO.userError "accept task failed to find witness from SharedSuffixCache")
  | some (path, cut, stop) =>
    unless cut == 2 && stop == 3 && expand path.moves == [.enter 0, .enter 0, .choose 1] do
      throw (IO.userError s!"shared suffix witness had wrong cut/stop/moves: cut={cut}, stop={stop}")
  -- Also verify TitleRoots.advanceIO keys suffixes canonically across non-.g register differences.
  let r1 : Path := { state := { regs := [(⟨.f, 9⟩, 1)] }, moves := [] }
  let r2 : Path := { state := { regs := [(⟨.f, 9⟩, 2)] }, moves := [(.advance, 1)] }
  let (frontier, evolved) ← ({} : TitleRoots).advanceIO p guardMask #[r1, r2] 192
  unless frontier.suffixes.size == 1 && evolved.size > 0 do
    throw (IO.userError s!"TitleRoots.advanceIO did not deduplicate canonical title states: suffixes={frontier.suffixes.size}, evolved={evolved.size}")

/-- Condition-parent retirement regressions: one-sided witnesses, complete
witnesses, complete explicit children and missing child evidence. -/
def conditionRetirementTest : IO Unit := do
  conditionWitnessRetirementTest
  conditionChoiceRetirementTest
  conditionExplicitChoiceTest


end Clannad.Verify