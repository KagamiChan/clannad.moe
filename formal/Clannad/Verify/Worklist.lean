import Clannad.Verify.Badges
import Clannad.Verify.EntrySearch
import Clannad.Verify.Explore
import Clannad.Verify.Graph
import Clannad.Verify.History
import Clannad.Verify.Formula
import Clannad.Verify.Menus
import Clannad.Verify.Persistent
import Clannad.Verify.Task

namespace Clannad.Verify
open Generated Solver Lean

/-- Assemble the domain tasks in one stable order: menu inventory, persistent
outcomes, then each chapter's graph, jump and history work. -/
def workItems (p : Program) (book : Array Guide.Section) (c : Catalog)
    (outcomes : Array PersistentClaim) (menus : Array GameMenu) (scope : VerifyOptions) : Array Task := Id.run do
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
  ["edge","jump","badge","choiceRef","includesSkipped","persistentOutcome"].contains kind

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
  reachableEntries : Nat := 0
  titleMask : Nat := 0
  deriving Inhabited

private abbrev ProjectedTitle := NameMode × Nat × List (Nat × Int)

private structure Pending where
  task : Task
  plans : Option (Array PreparedPlan) := none
  /-- A plan was dropped because a goal cursor was absent from the graph. -/
  goalMissing : Bool := false
  goalMissingReason : Option String := none
  /-- Whether this task's checker only depends on `.g` registers within its goal slices. -/
  useProjectedMask : Bool := false
  /-- Roots retired by state: titleStateOnly tasks, or any task whose plans never
  reached the checker for this title. -/
  searchedStates : Std.HashSet State := {}
  /-- Per-plan retired projected title-entry states `(names, unlockedEntries, liveRegs)`. -/
  searchedPlanProjected : Array (Std.HashSet ProjectedTitle) := #[]
  /-- Exact history-sensitive prefixes retired after a rejected exploration. -/
  searchedPrefixes : Std.HashSet (NameMode × Moves) := {}
  /-- Cached state-only forward suffix collections keyed by `(planIndex, projectedState)`. -/
  suffixCache : Std.HashMap (Nat × ProjectedTitle) (State × SuffixSearchReport) := {}

/-- Whether this task has already cached the root, so it can be skipped. -/
private def Pending.cached (entry : Pending) (title : Path)
    (stateKey : State → State := id)
    (projectState : State → Nat → Nat → ProjectedTitle := fun s _ _ => (s.names, 0, [])) : Bool :=
  entry.searchedStates.contains (stateKey title.state) ||
    (if entry.useProjectedMask && title.state.cursor.isNone then
      match entry.plans with
      | some plans =>
        !plans.isEmpty &&
          (Array.range plans.size).all fun i =>
            let plan := plans[i]!
            (entry.searchedPlanProjected[i]?.getD {}).contains
              (projectState title.state plan.reachableEntries plan.titleMask)
      | none => false
     else false) ||
    (!entry.task.titleStateOnly &&
      entry.searchedPrefixes.contains (title.state.names,title.moves))

/-- One plan's ordered starts and the search report over them. -/
private structure PlanSearch where
  roots : Array Path
  firstTitle : Nat
  report : SearchReport
  deriving Inhabited

/-- Cache only roots this task actually searched. In every plan the title must
either be fully explored or have had the complete budget by itself (root 0). A
root that merely hit a shared budget is left eligible: a retry alone with the
full budget may still succeed. When no plan reached the checker, the title state
is a sound key even for history-sensitive tasks; otherwise history tasks retire
only the exact prefix that was rejected. -/
private def Pending.cacheSearched (entry : Pending) (count : Nat)
    (plans : Array PlanSearch) (stateKey : State → State := id) : Pending := Id.run do
  let mut entry := entry
  for j in [:count] do
    let qualified := plans.all fun p =>
      let i := p.firstTitle + j
      i < p.report.exhausted || (i == 0 && p.report.budgetRoot == some 0)
    if qualified then
      let inspected := plans.any fun p =>
        let i := p.firstTitle + j
        p.report.rejected[i]!
      let first := plans[0]!
      let title := first.roots[first.firstTitle+j]!
      if entry.task.titleStateOnly || !inspected then
        entry := {entry with searchedStates := entry.searchedStates.insert (stateKey title.state)}
      else
        entry := {entry with searchedPrefixes :=
          entry.searchedPrefixes.insert (title.state.names,title.moves)}
  return entry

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

/-- Advance only the machine `State` across run-length encoded `moves`
(newest-first), skipping narration runs in O(1). -/
private def replayMovesState (p : Program) (start : State) (moves : Moves) : Option State := Id.run do
  let mut s := start
  for (a, count) in moves.reverse do
    let mut used := 0
    while used < count do
      if a == .advance then
        if let some pos := s.cursor then
          let room := p.narrationRoom pos
          let n := min room (count - used)
          if n > 0 then
            s := s.afterNarrations pos n
            used := used + n
            continue
      let some next := transition p s a | return none
      s := next
      used := used + 1
  return some s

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

private def solvePending (p : Program) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (points : Std.HashMap Cursor (Array Checkpoint)) (titles : Array Path)
    (sliceCache : SliceCache := {})
    (sharedPrefixStarts : Std.HashMap (NameMode × Moves) (Option EdgeStart) := {}) :
    Pending × Option (Path × Nat × Nat) × SearchDiag := Id.run do
  let checker := some entry.task.key.1
  let mut diag : SearchDiag := {
    missingGoal := entry.goalMissing
    missingGoalReason := entry.goalMissingReason
    checker }
  let (plans,missingReason) : Array PreparedPlan × Option String := match entry.plans with
    | some saved => (saved,none)
    | none => Id.run do
      let mut prepared : Array PreparedPlan := #[]
      let mut missing : Option String := none
      let mut localCache := sliceCache
      for plan in entry.task.plans do
        let goals := plan.toArray
        let (slices,reason,nextCache) := prepareCheckedCached graph ret localCache goals
        localCache := nextCache
        if slices.isEmpty then
          if missing.isNone then missing := some (reason.getD "prepared search goal is missing from the graph")
        else
          let reachable := planEntryReachable p graph slices[0]!
          let mask := planTitleMask p graph slices[0]!
          prepared := prepared.push ⟨goals,slices,reachable,mask⟩
      return (prepared,missing)
  let useProj := entry.task.key.1 != "persistentOutcome"
  let searchedPlanProjected :=
    if entry.searchedPlanProjected.size == plans.size then entry.searchedPlanProjected
    else Array.mkArray plans.size {}
  let mut entry := {entry with
    plans := some plans
    useProjectedMask := useProj
    searchedPlanProjected}
  if !entry.task.plans.isEmpty then
    match missingReason with
    | some reason =>
      entry := {entry with goalMissing := true, goalMissingReason := some reason}
      diag := {diag with missingGoal := true, missingGoalReason := some reason}
    | none => pure ()
  let accept := fun (path : Path) (cut : Nat) =>
    let tape := Trace.ofPath path
    let stop := tape.moves.foldl (fun n r => n+r.2) 0
    entry.task.accepts ⟨tape.names,tape.slice 0 cut,tape.slice cut stop,path.state⟩
  let found := fun (path : Path) (cut : Nat) =>
    some (path,cut,path.moves.foldl (fun n x => n+x.2) 0)
  let stateKey := titleKeyState p
  let projectState := projectTitleState p
  -- Remove roots already retired by this task. State-only roots are already
  -- first-per-state in round order; history-sensitive tasks keep every prefix.
  let eligible := titles.filter fun title => !entry.cached title stateKey projectState
  if plans.isEmpty then return (entry,none,diag)
  if points.isEmpty && eligible.isEmpty then return (entry,none,diag)
  -- State-only tasks already have at most one root per canonical title state.
  -- Run checkpoints first, then search each unique projected title state from
  -- `moves := []` using `acceptsFrom` as a fast pre-filter before full `accept`.
  if entry.task.titleStateOnly then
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
    let dedupTitles := Id.run do
      let mut seenStates : Std.HashSet State := {}
      let mut out := #[]
      for title in eligible do
        let key := stateKey title.state
        if seenStates.contains key then continue
        seenStates := seenStates.insert key
        out := out.push (key, title)
      return out
    for (key, title) in dedupTitles do
      let prefixMoveCount := title.moves.foldl (fun n x => n+x.2) 0
      let titleAccept := fun (suffixPath : Path) (suffixCut : Nat) =>
        let fastOk := match entry.task.acceptsFrom with
          | some checkFrom =>
            if title.state.cursor.isNone then
              match replayMovesSplit p ⟨title.state, {}, none, []⟩ suffixPath.moves suffixCut with
              | some (start, tailActions) => checkFrom title.state.names start tailActions suffixPath.state
              | none => false
            else true
          | none => true
        if !fastOk then false
        else
          let moves := graftMoves title.moves suffixPath.moves
          accept {state := suffixPath.state, moves} (prefixMoveCount + suffixCut)
      let mut allQualified := true
      for planIdx in [:plans.size] do
        let plan := plans[planIdx]!
        let pk? :=
          if entry.useProjectedMask && title.state.cursor.isNone then
            some (projectState title.state plan.reachableEntries plan.titleMask)
          else none
        if let some pk := pk? then
          if entry.searchedPlanProjected[planIdx]!.contains pk then
            continue
        let rem := remaining[planIdx]!
        if rem == 0 then
          allQualified := false
          continue
        let report := searchSlices p graph ret plan.goals plan.slices #[{state := title.state}] rem titleAccept entry.task.historySites
        diag := diag.merge (SearchDiag.ofReport report 1 0 (checker := checker))
        match report.result with
        | .found suffixPath suffixCut =>
          let moves := graftMoves title.moves suffixPath.moves
          return (entry,found {state := suffixPath.state, moves} (prefixMoveCount + suffixCut),diag)
        | .limit .. =>
          let planQualified := rem == 192
          if planQualified then
            if let some pk := pk? then
              entry := {entry with searchedPlanProjected :=
                entry.searchedPlanProjected.set! planIdx (entry.searchedPlanProjected[planIdx]!.insert pk)}
          else
            allQualified := false
          remaining := remaining.set! planIdx 0
        | .exhausted =>
          let hitLimit := report.hitExpandedLimit || report.hitPoppedLimit
          let planQualified := !hitLimit || rem == 192
          if planQualified then
            if let some pk := pk? then
              entry := {entry with searchedPlanProjected :=
                entry.searchedPlanProjected.set! planIdx (entry.searchedPlanProjected[planIdx]!.insert pk)}
          else
            allQualified := false
          remaining := remaining.set! planIdx (if hitLimit then 0 else rem - report.expanded)
      if allQualified then
        entry := {entry with searchedStates := entry.searchedStates.insert key}
    return (entry,none,diag)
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
      let pk := projectState state plan.reachableEntries plan.titleMask
      if entry.useProjectedMask && state.cursor.isNone &&
          entry.searchedPlanProjected[planIdx]!.contains pk then
        continue
      let cacheKey := (planIdx, pk)
      let report? : Option (State × SuffixSearchReport) ← match entry.suffixCache[cacheKey]? with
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
              if r.completions.isEmpty && entry.useProjectedMask && state.cursor.isNone then
                entry := {entry with searchedPlanProjected :=
                  entry.searchedPlanProjected.set! planIdx (entry.searchedPlanProjected[planIdx]!.insert pk)}
              else
                entry := {entry with suffixCache := entry.suffixCache.insert cacheKey (state, r)}
            else
              allQualified := false
            let nextRem := if r.hitExpandedLimit || r.hitPoppedLimit then 0 else rem - r.expanded
            remaining := remaining.set! planIdx nextRem
            pure (some (state, r))
      let some (cachedState, report) := report? | continue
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
          let endState? :=
            if cachedState == state then some comp.endState
            else replayMovesState p title.state comp.moves
          let some endState := endState? | continue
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
          let plan := plans[planIdx]!
          suffixCache := suffixCache.erase (planIdx, projectState state plan.reachableEntries plan.titleMask)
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

private def TitleRoots.advance (roots : TitleRoots) (p : Program) (starts : Array Path)
    (budget : Nat) : TitleRoots × Array Path := Id.run do
  let mut r := roots
  for path in starts do
    let key := (path.state.names,path.moves)
    unless r.seen.contains key do
      r := {r with seen := r.seen.insert key, queue := r.queue.push path}
  let mut titles := #[]
  let stop := min r.queue.size (r.head + budget)
  for i in [r.head:stop] do
    let root := r.queue[i]!
    let rootKey := (root.state.names, root.moves)
    let cached := r.suffixes[root.state]?
    let (suffixes,limited) := match cached with
      | some result => result
      | none => titlePrefixes p #[{state := root.state}] budget
    if cached.isNone then r := {r with suffixes := r.suffixes.insert root.state (suffixes,limited)}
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
  return (r,titles)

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
receive only the checkpoints and title states admitted since their last round. -/
def discover (p : Program) (graph : Graph) (tasks : Array Task) (idx : Tags) (initial : Corpus)
    (proved : Proved := {}) (c : Catalog := {}) (book : Array Guide.Section := #[])
    (diags : Std.HashMap (String × String) SearchDiag := {}) : IO Discovery := do
  let ret := graph.returnDistances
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
    let (nextFrontier,evolved) := frontier.advance p (titles ++ newRoots) 192
    let advanceEnd ← IO.monoNanosNow
    if round > 1 then advanceNanos := advanceNanos + (advanceEnd-advanceStart)
    frontier := nextFrontier
    let roots := titles ++ evolved
    if !(roots.isEmpty && points.isEmpty && (frontier.head < frontier.queue.size)) then
      let changed := checkedSize != some db.traces.size
      checkedSize := some db.traces.size
      -- A condition parent verified by the final report makes every remaining
      -- witness/choice search under it redundant. Evaluate each parent once per
      -- snapshot and keep the count of tasks that were not already retired.
      if changed then
        let (next,withdrawn) := retireSatisfied p c book db d.proved pending
        pending := next
        if withdrawn > 0 then d := {d with withdrawn := d.withdrawn + withdrawn}
      -- State-only tasks see the same first-per-state roots in round order.
      let stateKey := titleKeyState p
      let projectState := projectTitleState p
      let stateRoots := Id.run do
        let mut seen : Std.HashSet State := {}
        let mut out := #[]
        for title in roots do
          let key := stateKey title.state
          if seen.contains key then continue
          seen := seen.insert key
          out := out.push title
        return out
      let solveStart ← IO.monoNanosNow
      let mut candidates : Array (Pending × Array Path) := #[]
      let mut retry := #[]
      for entry in pending do
        if d.proved.contains entry.task.key then continue
        -- History-sensitive tasks still receive every real prefix; only the
        -- state-only tasks share one deduplicated ordered root list per round.
        let starts := if entry.task.titleStateOnly then stateRoots else roots
        if !changed && points.isEmpty && starts.all (fun t => entry.cached t stateKey projectState) then
          retry := retry.push entry
          if frontier.limited then
            let key := entry.task.reportKey
            let base := d.diags[key]?.getD {}
            let diag := {base with titleFrontierLimited := true}
            d := {d with diags := d.diags.insert key diag}
          continue
        candidates := candidates.push (entry, starts)
      let uncovered : Array (Pending × Array Path) ← if changed then do
          let coverJobs ← candidates.mapM fun (entry, _) =>
            IO.asTask (IO.lazyPure fun _ => entry.task.covered db)
          let mut out := #[]
          for ((entry, starts), job) in candidates.zip coverJobs do
            unless (← IO.wait job >>= IO.ofExcept) do
              out := out.push (entry, starts)
          pure out
        else pure candidates
      let mut plansToPrepare : Array (Array Observation) := #[]
      for (entry, _) in uncovered do
        if entry.plans.isSome then continue
        for plan in entry.task.plans do
          plansToPrepare := plansToPrepare.push plan.toArray
      if !plansToPrepare.isEmpty then
        sliceCache ← populateSliceCache graph ret sliceCache plansToPrepare
      if uncovered.any (fun (e, _) => !e.task.titleStateOnly && e.task.acceptsFrom.isSome) then
        edgeStarts ← ensureEdgeStarts p frontier.parents edgeStarts roots
      let mut workers := #[]
      for (entry, starts) in uncovered do
        workers := workers.push (← IO.asTask (IO.lazyPure fun _ =>
          solvePending p graph ret entry points starts sliceCache edgeStarts))
      let mut added := false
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
      unless added || (frontier.head < frontier.queue.size) do break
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
    IO.asTask (IO.lazyPure fun _ => savedEntry p graph cg guarded entry goal cache)
  let result ← integrate guarded saveJobs
  return (result, cache)

/-- Search open declarations on a shared snapshot and admit their checked
continuations in declaration order, independently of worker scheduling.
Reuses and returns empty-history phase layers across passes. -/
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
    let accept : Path → Nat → Bool := fun path cut =>
      let actions := expand path.moves
      task.accepts ⟨path.state.names,actions.take cut,actions.drop cut,path.state⟩
    (task, plans, accept)
  let transferred : Array (Option Path) ←
    if pass == .transfer || pass == .finish then
      let jobs ← prepared.mapM fun (_, plans, accept) =>
        IO.asTask (IO.lazyPure fun _ => transferPlans p graph db plans accept)
      jobs.mapM fun w => IO.wait w >>= IO.ofExcept
    else
      pure (Array.mkArray prepared.size none)
  if pass == .transfer then
    let mut result := db
    for ((task, _, _), path?) in prepared.zip transferred do
      if let some path := path? then
        unless result.traces.size > db.traces.size && task.covered result do
          result ← IO.ofExcept (result.add p idx (continueFork p path))
    return (result, phaseCache)
  -- Reserve the widest search for declarations that also resisted input transfer.
  let budget := if pass == .finish then 5000000 else if pass == .inventory then 500000 else 100000
  let mut emptyRequests : Array (List Observation × Std.HashSet Cursor) := #[]
  let mut histRequests : Array (List Observation × Std.HashSet Cursor) := #[]
  let mut openCount := 0
  for ((task, plans, _), path?) in prepared.zip transferred do
    if path?.isSome then continue
    openCount := openCount + 1
    let sites := if pass == .inventory || pass == .finish then {} else task.historySites
    if sites.isEmpty then
      for plan in plans do
        emptyRequests := emptyRequests.push (plan, {})
    else
      for plan in plans do
        histRequests := histRequests.push (plan, sites)
  let emptyCache ← phaseCache.precomputeIO graph cg emptyRequests
  let passCache ← emptyCache.precomputeIO graph cg histRequests
  let foundPaths : Array (Option Path) ←
    if openCount < 8 then
      let planArrays := prepared.map fun (_, plans, _) => plans.toArray
      let mut winners := transferred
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
            let job ← IO.asTask (IO.lazyPure fun _ =>
              searchEntry p graph cg plan db.titles points sites skip accept budget passCache)
            waveJobs := waveJobs.push (idx, job)
        for (idx, job) in waveJobs do
          let res ← IO.wait job >>= IO.ofExcept
          if winners[idx]!.isNone && res.isSome then
            winners := winners.set! idx res
        planOffset := planOffset + batchSize
      pure winners
    else
      let taskJobs ← (prepared.zip transferred).mapM fun ((task, plans, accept), path?) => do
        if let some path := path? then
          return ← IO.asTask (pure (some path))
        let sites := if pass == .inventory || pass == .finish then {} else task.historySites
        let skip := task.key.1 == "includesSkipped"
        IO.asTask (IO.lazyPure fun _ => Id.run do
          for plan in plans do
            if let some path := searchEntry p graph cg plan db.titles points sites
                skip accept budget passCache then return some path
          return none)
      taskJobs.mapM fun w => IO.wait w >>= IO.ofExcept
  let mut result := db
  for ((task, _, _), path?) in prepared.zip foundPaths do
    if let some path := path? then
      unless result.traces.size > db.traces.size && task.covered result do
        result ← IO.ofExcept (result.add p idx (continueFork p path))
  return (result, emptyCache)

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

/-- A mixed round can spend its shared budget on checkpoint roots before any
title. Such a title must stay eligible: in every plan the title root must be
exhausted or have had the complete budget by itself. A title whose checker was
never reached can be cached by state even for a history task; otherwise history
tasks retire only the exact rejected prefix. -/
def checkTitleBudgetCache : IO Unit := do
  let rootAt (n : Nat) : Path := {state := {cursor := some ⟨n,0⟩}}
  let withMoves (n : Nat) (m : Moves) : Path := {state := {cursor := some ⟨n,0⟩}, moves := m}
  let entry (stateOnly : Bool) : Pending :=
    { task :=
        ({
          key := ("test","budgetCache")
          plans := ([] : List (List Observation))
          covered := fun _ => false
          accepts := fun _ => false
          titleStateOnly := stateOnly } : Task) }
  unless (entry true).task.reportKey == ("test","budgetCache") do
    throw (IO.userError "a task without a parent changed its default report key")
  let report (result : Result) (exhausted size : Nat) (budget : Option Nat := none)
      (rejected := Array.mkArray size false) : SearchReport :=
    { result, exhausted, rejected, budgetRoot := budget }
  let c0 := rootAt 90
  let c1 := rootAt 91
  let t0 := rootAt 1
  let t1 := rootAt 2
  -- Checkpoints precede both titles and the shared budget cuts off at t0.
  let first : PlanSearch :=
    { roots := #[c0,c1,t0,t1], firstTitle := 2, report := report (.limit 193 0) 2 4 (some 2) }
  let second : PlanSearch :=
    { roots := #[c0,t0,t1], firstTitle := 1, report := report (.limit 193 0) 1 3 (some 1) }
  let mixed := (entry true).cacheSearched 2 #[first,second]
  unless !mixed.cached t0 && !mixed.cached t1 do
    throw (IO.userError "mixed-round cutoff retired a title that never had its own budget")
  -- Two plans with different title offsets: one exhausts the title, the other
  -- gives it the complete budget alone. Both qualify.
  let exhaustedAt2 : PlanSearch :=
    { roots := #[c0,c1,t0], firstTitle := 2, report := report .exhausted 3 3 }
  let alone : PlanSearch :=
    { roots := #[t0], firstTitle := 0, report := report (.limit 193 0) 0 1 (some 0) }
  let qualified := (entry true).cacheSearched 1 #[exhaustedAt2,alone]
  unless qualified.cached t0 do
    throw (IO.userError "a fully searched title across offset plans was not cached")
  -- A plan that neither exhausted the title nor gave it the full budget must
  -- keep it eligible, even if another plan did qualify it.
  let cutoffAt2 : PlanSearch :=
    { roots := #[c1,t1,t0], firstTitle := 2, report := report (.limit 193 0) 2 3 (some 2) }
  let mixedOffsets := (entry true).cacheSearched 1 #[cutoffAt2,alone]
  unless !mixedOffsets.cached t0 do
    throw (IO.userError "a plan that only gave a shared budget retired the title")
  -- Fully explored roots are safe to retire.
  let complete : PlanSearch :=
    { roots := #[t0,t1], firstTitle := 0, report := report .exhausted 2 2 }
  let done := (entry true).cacheSearched 2 #[complete]
  unless done.cached t0 && done.cached t1 do
    throw (IO.userError "exhausted title was not cached")
  -- A history task retires only the exact rejected prefix, not its state.
  let h0 := withMoves 5 [(.enter 0,1)]
  let h0' := withMoves 5 [(.enter 0,1),(.advance,2)]
  let fresh := withMoves 5 [(.enter 0,2)]
  let rejected : SearchReport := { report .exhausted 1 1 with rejected := #[true] }
  let history := (entry false).cacheSearched 1 #[{ roots := #[h0], firstTitle := 0, report := rejected }]
  unless history.cached h0 && !history.cached h0' && !history.cached fresh do
    throw (IO.userError "history caching lost a real prefix or retired an unsearched one")
  -- A history task whose plans never reached the checker may retire the state.
  let t0Same := withMoves 1 [(.enter 0,9)]
  let plain := (entry false).cacheSearched 1 #[exhaustedAt2,alone]
  unless plain.cached t0 && plain.cached t0Same && !plain.cached fresh do
    throw (IO.userError "never-reached checker did not retire the searched state")
  -- A root active at the cutoff had the whole budget only when it was first.
  let standaloneState := (entry true).cacheSearched 1 #[alone]
  let standaloneHistory := (entry false).cacheSearched 1 #[alone]
  unless standaloneState.cached t0 && standaloneHistory.cached t0 do
    throw (IO.userError "a full standalone budget was not cached")
  let inspected : PlanSearch :=
    { roots := #[t0], firstTitle := 0,
      report := report (.limit 193 0) 0 1 (some 0) #[true] }
  let inspectedHistory := (entry false).cacheSearched 1 #[inspected]
  unless inspectedHistory.cached t0 do
    throw (IO.userError "a fully budgeted inspected history root was not retired")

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

/-- Condition-parent retirement regressions: one-sided witnesses, complete
witnesses, complete explicit children and missing child evidence. -/
def conditionRetirementTest : IO Unit := do
  conditionWitnessRetirementTest
  conditionChoiceRetirementTest
  conditionExplicitChoiceTest


end Clannad.Verify