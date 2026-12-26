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
    if scope.includes .badges then
      work := work ++ badgeTasks p c ch ++ endingExclusionTasks p c ch ++ optionGroupTasks p c ch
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

private def Hit.unchanged (old hit : Hit) (sameTrace : Array Bool) : Bool :=
  old.start == hit.start && old.stop == hit.stop && old.trace == hit.trace &&
    sameTrace[hit.trace]?.getD false

/-- Drop a checked prefix from chronological runs, including a cut inside a run. -/
def Trace.dropRuns (cut : Nat) : List (Action × Nat) → List (Action × Nat)
  | [] => []
  | (a,n)::tail => if cut < n then (a,n-cut)::tail else dropRuns (cut-n) tail

theorem Trace.dropRuns_exact (cut : Nat) (runs : List (Action × Nat)) :
    (dropRuns cut runs).flatMap (fun (a,n) => List.replicate n a) =
      (runs.flatMap (fun (a,n) => List.replicate n a)).drop cut := by
  induction runs generalizing cut with
  | nil => simp [dropRuns]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    rw [dropRuns, List.flatMap_cons, List.drop_append_eq_append_drop]
    split <;> rename_i h
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
    · simp [ih, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt h)]

/-- On a miss, resume from the closest earlier checked boundary on this
same tape. Keep the bounded snapshot window even for very large hit lists. -/
private def resumeStart (p : Program) (run : Trace) (starts : Std.HashMap Nat EdgeStart)
    (target : Nat) : Option EdgeStart := do
  let cut := starts.fold (fun best i _ => if i < target then max best i else best) 0
  let some base := starts[cut]? | (replayTraceStarts p run #[target])[target]?
  let moves := (Trace.dropRuns cut run.moves.toList).toArray
  let stop := target - cut
  (replayTraceStarts p {run with moves} #[stop] base)[stop]?

/-- Saved search evidence is reachable only through the exact index supplied by
the task. There is no unindexed pairing over every visit in the corpus. -/
private def storedProof (p : Program) (db : Corpus) (cache : TracePrefixCache)
    (task : Task) (hits : Array Hit)
    (startIdx : Nat := 0) (initDiag : SearchDiag := { checker := some task.key.1 })
    (rejected : Array Hit := #[]) (sameTrace : Array Bool := #[]) :
    Option Hit × SearchDiag := Id.run do
  let mut diag : SearchDiag := initDiag
  let mut tried := startIdx
  let mut prior := 0
  for idx in [startIdx:hits.size] do
    let hit := hits[idx]!
    tried := tried+1
    -- Concatenated jump indexes can insert new hits between old ones.
    -- Walk the updated order, skipping only exact, unchanged rejections.
    if let some old := rejected[prior]? then
      if old.unchanged hit sameTrace then
        prior := prior + 1
        diag := {diag with checkerRejections := diag.checkerRejections+1}
        continue
    let some run := db.traces[hit.trace]? | do
      diag := {diag with sampleRejection := some "unknown trace", sampleSource := some "replay/extract", checker := none}
      continue
    let actions := run.slice hit.start hit.stop
    let cachedStart := cache[hit.trace]?.bind (·[hit.start]?)
    match task.acceptsFrom with
    | some checkFrom =>
      let start? := match cachedStart with
        | some s => some s
        | none => resumeStart p run (cache[hit.trace]?.getD {}) hit.start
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

/-- Never reuse a winner as a rejection. If any interval failed extraction
we cannot reconstruct its diagnostics from the rejection count alone. -/
private def ReplayMemo.rejections (m : ReplayMemo) : Array Hit :=
  let prior := if m.hit.isSome then m.checkedHits.pop else m.checkedHits
  if prior.size == m.diag.checkerRejections then prior else #[]

/-- Check whether the previously verified hit prefix still matches the current
hit list and unchanged traces. -/
private def ReplayMemo.prefixMatches (m : ReplayMemo) (hits : Array Hit) (sameTrace : Array Bool) : Bool :=
  m.checkedHits.size <= hits.size &&
    (Array.range m.checkedHits.size).all fun i =>
      m.checkedHits[i]!.unchanged hits[i]! sameTrace

/-- Success depends only on the prefix through its first witness. A miss
depends on the whole list. Validate the tapes too, since the same trace number
can refer to different evidence (or start referring to a tape after growth). -/
private def ReplayMemo.matches (m : ReplayMemo) (hits : Array Hit) (sameTrace : Array Bool) : Bool :=
  (m.hit.isSome || m.checkedHits.size == hits.size) && m.prefixMatches hits sameTrace

private abbrev ReplayResult := Proved × Std.HashMap (String × String) SearchDiag

private def isOptionGroupTask (kind : String) : Bool :=
  kind == "optionGroup" || kind == "optionGroupBypass"

private def isReplayTaskKind (kind : String) : Bool :=
  isOptionGroupTask kind ||
  ["edge","jump","badge","choiceRef","includesSkipped","persistentOutcome",
   "skippedOnlyWitness","skipEntranceWitness","skipBypassWitness"].contains kind

/-- Maximum number of uncached candidate hits pre-populated per pending replay
task in one `buildTracePrefixCache` pass, bounding retained `EdgeStart` snapshots. -/
private def prefixCacheHitWindow : Nat := 16

private abbrev IndexedTask := Task × Array Hit

@[noinline] private def collectNeededPrefixOffsets (tasks : Array IndexedTask) (db : Corpus)
    (previous : Option (Array (Array (Option ReplayMemo)))) (sameTrace : Array Bool)
    (cache : TracePrefixCache) : Std.HashMap Nat (Std.HashSet Nat) := Id.run do
  let mut needed : Std.HashMap Nat (Std.HashSet Nat) := {}
  let mut seenKey : Std.HashSet (String × String) := {}
  for base in [:tasks.size:16] do
    let shardMemos := previous.map fun ms => ms[base/16]?.getD #[]
    let stop := min tasks.size (base + 16)
    for offset in [:stop - base] do
      let some (task,hits) := tasks[base + offset]? | continue
      unless isReplayTaskKind task.key.1 && !seenKey.contains task.key do continue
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
  return needed

@[noinline] private def mergePrefixCacheJobs (p : Program) (db : Corpus) (cache : TracePrefixCache)
    (needed : Std.HashMap Nat (Std.HashSet Nat)) : IO TracePrefixCache := do
  let jobs ← launchPrefixCache p db needed
  let mut cache := cache
  for (traceIdx, job) in jobs do
    let computed ← IO.wait job >>= IO.ofExcept
    let merged := computed.fold (fun m k v => m.insert k v) cache[traceIdx]!
    cache := cache.set! traceIdx merged
  return cache

private def buildTracePrefixCache (p : Program) (tasks : Array IndexedTask) (db : Corpus)
    (previous : Option (Array (Array (Option ReplayMemo)))) (sameTrace : Array Bool)
    (priorCache : TracePrefixCache) : IO TracePrefixCache := do
  let cache : TracePrefixCache := (Array.range db.traces.size).map fun i =>
    if sameTrace[i]?.getD false then priorCache[i]?.getD {} else {}
  let needed := collectNeededPrefixOffsets tasks db previous sameTrace cache
  if needed.isEmpty then return cache
  mergePrefixCacheJobs p db cache needed

private def replayShard (p : Program) (tasks : Array IndexedTask) (db : Corpus)
    (cache : TracePrefixCache)
    (prior : Option (Array (Option ReplayMemo))) (sameTrace : Array Bool) :
    ReplayResult × Array (Option ReplayMemo) := Id.run do
  let mut proved : Proved := {}
  let mut diags : Std.HashMap (String × String) SearchDiag := {}
  let mut memos := #[]
  for ((task,hits),i) in tasks.zipWithIndex do
    unless isReplayTaskKind task.key.1 && !proved.contains task.key do
      if prior.isSome then memos := memos.push none
      continue
    let priorMemo := prior.bind fun ms => ms[i]?.join
    let cached := priorMemo.filter (·.matches hits sameTrace)
    let (hit,diag) := match cached with
      | some m => (m.hit,m.diag)
      | none =>
        match priorMemo with
        | some m =>
          if m.hit.isNone && m.prefixMatches hits sameTrace then
            storedProof p db cache task hits m.checkedHits.size m.diag
          else
            storedProof p db cache task hits (rejected := m.rejections) (sameTrace := sameTrace)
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
  -- The prefix cache and the checker need the same candidates. Preserve task
  -- positions (including duplicate keys) so shard memos stay aligned.
  let tasks := tasks.map fun task =>
    let hits := if isReplayTaskKind task.key.1 then (task.indexed.map (· db)).getD #[] else #[]
    (task, hits)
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

structure HistoryKey where
  tracked : List Cursor
  forbidden : List Cursor
  deriving BEq, Hashable

private def Task.monitor (task : Task) : HistoryKey :=
  ⟨historyKey task.historySites, task.forbiddenMenus⟩

structure SharedSuffixKey where
  goals : Array Observation
  historySites : HistoryKey
  state : State
  deriving BEq, Hashable

abbrev SharedSuffixCache := Std.HashMap SharedSuffixKey SuffixSearchReport

/-- One plan and history monitor, partitioned by the title registers actually
touched during a search. A complete traversal is reusable at any budget
covering both counters. Partial traversals require the exact original limit. -/
abbrev SuffixClasses := Std.HashMap RegMask
  (Std.HashMap (Option Nat × NameMode × Store) SuffixSearchReport)

private def projectInputs (table : SlotTable) (mask : RegMask) (regs : Store) :
    {rows : Store // ∀ r, mask.testBit (table.bitIndex r) = true → rows.read r = regs.read r} :=
  ⟨regs.filter fun row => mask.testBit (table.bitIndex row.1), by
    intro r h
    simp only [Store.read, Store.lookupFilter regs (fun k => mask.testBit (table.bitIndex k)) r, h, ↓reduceIte]⟩

/-- A completion is a sequence of writes followed by the untouched input rows.
A return to title also runs promotion rules, so retain exact caching there. -/
def collectByClass (p : Program) (graph : Graph) (ret : Array Nat)
    (goals : Array Observation) (slices : Array Slice) (history : Std.HashSet Cursor)
    (state : State) (budget : Nat) (classes : SuffixClasses) (forbiddenMenus : List Cursor := [])
    (blocks : BigStep.Table p := #[]) :
    SuffixSearchReport × SuffixClasses := Id.run do
  let table := graph.slots
  if state.cursor.isNone then
    for (mask, cases) in classes do
      let inputs := (state.names, (projectInputs table mask state.regs).val)
      let complete := cases[((none : Option Nat), inputs)]?.filter fun r =>
        r.expanded ≤ budget && r.popped ≤ (budget + 1) * 64
      if let some report := complete.orElse (fun _ => cases[(some budget, inputs)]?) then
        let completions := report.completions.map fun comp =>
          let inherited := fun (r : Slot) => r.bank == .g && !comp.written.testBit (table.bitIndex r)
          let writes := comp.endState.regs.filter fun (r,_) => !inherited r
          let regs := writes ++ state.regs.filter fun (r,_) => inherited r
          {comp with endState := {comp.endState with regs}}
        return ({report with completions}, classes)
  let report := collectTitleSuffixes p graph ret goals slices state budget history forbiddenMenus blocks
  if state.cursor.isSome || report.completions.any (·.endState.cursor.isNone) then
    return (report, classes)
  let limit := if report.exhausted then none else some budget
  let key := (limit, state.names, (projectInputs table report.footprint state.regs).val)
  return (report, classes.alter report.footprint fun old => some ((old.getD {}).insert key report))

private abbrev PlanClasses := Std.HashMap (Array Observation × HistoryKey) SuffixClasses

/-- A canonical title is probed by many independent plans. Cache its
hash once at the frontier, but compare the entire state on collisions. -/
structure RootKey where
  state : State
  digest : UInt64
  valid : digest = hash state

def rootKey (s : State) : RootKey := ⟨s, hash s, rfl⟩

instance : Hashable RootKey := ⟨RootKey.digest⟩
instance : BEq RootKey := ⟨fun a b => a.state == b.state⟩

structure Pending where
  task : Task
  plans : Option (Array PreparedPlan) := none
  /-- Plans with no second owner retain their own footprint classes. -/
  owned : Option (Array SuffixClasses) := none
  /-- A plan was dropped because a goal cursor was absent from the graph. -/
  goalMissing : Bool := false
  goalMissingReason : Option String := none
  /-- Roots retired by state: titleStateOnly tasks (once all plans retire a state),
  or any task whose plans never reached the checker for this title. -/
  searchedStates : Std.HashSet RootKey := {}
  /-- Per-plan retired canonical title states for `titleStateOnly` tasks. -/
  searchedPlanStates : Std.HashSet (Nat × State) := {}
  /-- A state-only plan ran short of budget on at least one root this round. -/
  hasDeferredTitles : Bool := false
  /-- Exact history-sensitive prefixes retired after a rejected exploration. -/
  searchedPrefixes : Std.HashSet (NameMode × Moves) := {}
  /-- Forward suffixes shared only across prefixes with the same canonical title state. -/
  suffixCache : Std.HashMap (Nat × State) SuffixSearchReport := {}

/-- Ownership is stable because discovery only removes tasks. A private
plan can search and consume its suffixes in a single worker. -/
private def assignOwners (tasks : Array Task) : Array Pending := Id.run do
  let mut seen := ({} : Std.HashSet (List Observation × HistoryKey))
  let mut shared := ({} : Std.HashSet (List Observation × HistoryKey))
  for task in tasks do
    unless task.titleStateOnly do continue
    for goals in task.plans do
      let key := (goals, task.monitor)
      if seen.contains key then shared := shared.insert key
      else seen := seen.insert key
  return tasks.map fun task =>
    let unique := task.titleStateOnly && task.plans.all fun goals => !shared.contains (goals, task.monitor)
    {task, owned := if unique then some (Array.mkArray task.plans.length {}) else none}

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

def Pending.cached (entry : Pending) (title : Path)
    (stateKey : State → State := id) : Bool :=
  entry.searchedStates.contains (rootKey (stateKey title.state)) ||
    (!entry.task.titleStateOnly && !entry.searchedPrefixes.isEmpty &&
      entry.searchedPrefixes.contains (title.state.names,title.moves))

private def replayMovesSplit (p : Program) (base : EdgeStart) (moves : Moves) (limit : Nat) :
    Option (EdgeStart × List Action) := do
  let tape : Trace := ⟨base.state.names, moves.reverse.toArray⟩
  let start ← (replayTraceStarts p tape #[limit] base)[limit]?
  return (start, tape.slice limit (actionCount moves))

private def replayMovesFrom (p : Program) (base : EdgeStart) (moves : Moves) :
    Option EdgeStart :=
  let stop := actionCount moves
  (replayTraceStarts p ⟨base.state.names, moves.reverse.toArray⟩ #[stop] base)[stop]?

private abbrev PrefixStarts := Std.HashMap (NameMode × Moves) (Option EdgeStart)

/-- Replay each new tape once for all checkpoint roots. Checkpoint.memory
only records tagged choices, whereas interval checkers need the full history. -/
private def checkpointStarts (p : Program) (db : Corpus) (offset : Nat)
    (starts : PrefixStarts) : IO PrefixStarts := do
  if offset == db.newPoints.size then return starts
  let mut needed : Std.HashMap Nat (Std.HashSet Nat) := {}
  for i in [offset:db.newPoints.size] do
    let hit := db.newPoints[i]!.2.hit
    needed := needed.alter hit.trace fun old => some ((old.getD {}).insert hit.start)
  let cache ← buildPrefixCache p db needed
  let mut starts := starts
  for i in [offset:db.newPoints.size] do
    let cp := db.newPoints[i]!.2
    if let some start := cache[cp.hit.trace]![cp.hit.start]? then
      starts := starts.insert (cp.path.state.names, cp.path.moves) (some start)
  return starts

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
def retireSatisfied (p : Program) (c : Catalog) (book : Array Guide.Section)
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

/-- Necessary checks only. The search still checks each surviving path
from the fresh title, including any counterfactual fork before the cut. -/
private def screenFrom (task : Task) :
    Option (NameMode → EdgeStart → List Action → State → Bool) :=
  task.acceptsFrom.orElse fun _ => task.rejectsAtGuard.map fun reject =>
    fun _ start actions _ => actions != [.advance] || !reject start.choices

private abbrev IndexedPoints := Std.HashMap Cursor (Array ((pt : Checkpoint) × SeedIndex.Rows pt.path.state.regs))

@[specialize] private def solveCheckpointSeeds {α : Type} (view : α → Checkpoint)
    (rows : (a : α) → SeedIndex.Rows (view a).path.state.regs)
    (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (plans : Array PreparedPlan) (points : Std.HashMap Cursor (Array α))
    (accept : Path → Nat → Bool) (task : Task) (prefixes : PrefixStarts)
    (checker : Option String) (diag : SearchDiag) :
    Option (Path × Nat × Nat) × Array Nat × SearchDiag := Id.run do
  let mut remaining : Array Nat := Array.mkArray plans.size 192
  let mut diag := diag
  if points.isEmpty then return (none, remaining, diag)
  -- Tagged memories may omit visits, but a recorded visit is conclusive.
  -- A title seed starts a new run and clears its current history.
  let eligible := fun (seed : Checkpoint) =>
    task.forbiddenMenus.isEmpty || seed.path.state.cursor.isNone ||
      !seed.memory.current.any fun (s, _) => s.cursor.any task.forbiddenMenus.contains
  -- Reject using the exact suffix only. Positive evidence still goes through
  -- the independent full certificate checker.
  let check := fun (root path : Path) (cut : Nat) =>
    let quick : Option Bool := do
      let checkFrom ← screenFrom task
      let base ← prefixes[(root.state.names, root.moves)]?.join
      let len := actionCount root.moves
      guard (len ≤ cut)
      let rest ← (Trace.ofPath path).afterPrefix root
      let (start, actions) ← replayMovesSplit p base rest.reverse (cut-len)
      return checkFrom root.state.names start actions path.state
    quick.getD true && accept path cut
  for planIdx in [:plans.size] do
    let plan := plans[planIdx]!
    let starts := predecessorSeeds graph ret plan.slices[0]! plan.goals[0]! points #[] (fun a => (view a).path) (eligible ∘ view) rows
    if starts.isEmpty then continue
    let report := searchSlices p graph ret plan.goals plan.slices starts 192 check task.historySites task.forbiddenMenus blocks
    diag := diag.merge (SearchDiag.ofReport report starts.size 0 (checker := checker))
    match report.result with
    | .found path cut =>
      return (some (path, cut, actionCount path.moves), remaining, diag)
    | .limit .. => remaining := remaining.set! planIdx 0
    | .exhausted =>
      let rem := if report.hitExpandedLimit || report.hitPoppedLimit then 0 else 192 - report.expanded
      remaining := remaining.set! planIdx rem
  return (none, remaining, diag)

private def Task.acceptPath (task : Task) (path : Path) (cut : Nat) : Bool :=
  let actions := expand path.moves
  task.accepts ⟨path.state.names, actions.take cut, actions.drop cut, path.state⟩

private def solvePointsOnly (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (points : IndexedPoints)
    (sliceCache : SliceCache) (sharedPrefixStarts : PrefixStarts) :
    Pending × Option (Path × Nat × Nat) × SearchDiag × Array Nat := Id.run do
  let checker := some entry.task.key.1
  let (entry, plans) := prepareEntryPlans graph ret sliceCache entry
  let diag : SearchDiag := {
    missingGoal := entry.goalMissing
    missingGoalReason := entry.goalMissingReason
    checker }
  let accept := entry.task.acceptPath
  let (hit, remaining, diag) :=
    solveCheckpointSeeds Sigma.fst Sigma.snd p blocks graph ret plans points accept entry.task sharedPrefixStarts checker diag
  return (entry, hit, diag, remaining)

private def remainingBudget (report : SuffixSearchReport) (budget : Nat) : Nat :=
  if report.hitExpandedLimit || report.hitPoppedLimit then 0 else budget - report.expanded

/-- Count matching chronological runs only up to both certificate cuts. -/
def Trace.sharedCut : Nat → Moves → Moves → Nat
  | k, (a,n)::xs, (b,m)::ys =>
    if a != b then 0
    else if n == m && n < k then n + sharedCut (k-n) xs ys
    else min k (min n m)
  | _, _, _ => 0

theorem Trace.sharedCut_exact (k : Nat) (xs ys : Moves) :
    let i := sharedCut k xs ys
    i ≤ k ∧ (xs.flatMap fun (a,n) => List.replicate n a).take i =
      (ys.flatMap fun (a,n) => List.replicate n a).take i := by
  induction xs generalizing ys k with
  | nil => simp [sharedCut]
  | cons x xs ih =>
    obtain ⟨a,n⟩ := x
    cases ys with
    | nil => simp [sharedCut]
    | cons y ys =>
      obtain ⟨b,m⟩ := y
      by_cases eq : a = b
      · subst b
        simp only [sharedCut, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
        split
        · rename_i h
          simp at h
          obtain ⟨rfl,lt⟩ := h
          obtain ⟨le,e⟩ := ih (k-n) ys
          constructor
          · omega
          · simp only [List.take_append_eq_append_take, List.length_replicate, Nat.add_sub_cancel_left, e]
        · simp [List.take_append_eq_append_take, List.take_replicate,
            Nat.sub_eq_zero_of_le (show min k (min n m) ≤ n by omega),
            Nat.sub_eq_zero_of_le (show min k (min n m) ≤ m by omega)]
          <;> omega
      · simp [sharedCut, eq]

-- Consecutive DFS leaves share one replay boundary. The base and the
-- history are fixed for this entire group. Never share a checker result.
private def checkCompletions (p : Program) (task : Task) (title : Path) (base : Option EdgeStart)
    (comps : Array SuffixCompletion) (prefixLength : Thunk Nat) (accept : Path → Nat → Bool) :
    Option (Path × Nat × Nat) × Nat := Id.run do
  let mut saved := none
  for i in [:comps.size] do
    let comp := comps[i]!
    if let some check := screenFrom task then
      if let some root := base then
        let (cut,start) := saved.getD (0,root)
        let runs := comp.moves.reverse
        let shared := match comps[i+1]? with
          | some next => Trace.sharedCut (min comp.cut next.cut) runs next.moves.reverse
          | none => 0
        let tape : Trace := ⟨root.state.names, (Trace.dropRuns cut runs).toArray⟩
        let stop := comp.cut-cut
        let offsets := if cut < shared && shared < comp.cut then #[shared-cut,stop] else #[stop]
        let starts := replayTraceStarts p tape offsets start
        saved := if shared == 0 || shared < cut then none
          else if shared == cut then saved
          else starts[shared-cut]?.map (shared,·)
        let some edge := starts[stop]? | continue
        unless check title.state.names edge (tape.slice stop (actionCount comp.moves-cut)) comp.endState do continue
    let path : Path := ⟨comp.endState, graftMoves title.moves comp.moves⟩
    let cut := prefixLength.get + comp.cut
    if accept path cut then return (some (path,cut,prefixLength.get + actionCount comp.moves),i)
  return (none, comps.size)

@[noinline] private def solveStateOnlyTitles (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (plans : Array PreparedPlan) (dedupTitles : Array (RootKey × Path))
    (remaining : Array Nat) (isolated : Bool) (sharedSuffixCache : SharedSuffixCache) (classes : PlanClasses)
    (accept : Path → Nat → Bool) (checker : Option String) (diag : SearchDiag) :
    Pending × Option (Path × Nat × Nat) × SearchDiag := Id.run do
  let mut entry := entry
  let mut remaining := remaining
  let mut diag := diag
  let hKey := entry.task.monitor
  -- Filter lazily: an exhausted private plan need only find the first
  -- deferred root, not hash the entire unvisited tail on every round.
  for (root, title) in dedupTitles do
    if entry.searchedStates.contains root then continue
    let key := root.state
    if isolated && remaining.all (· == 0) then
      return ({entry with hasDeferredTitles := true}, none, diag)
    let prefixLength := Thunk.mk fun _ => actionCount title.moves
    let base := if title.state.cursor.isNone then some (⟨title.state, {}, none, []⟩ : EdgeStart) else none
    let mut allRetired := true
    for planIdx in [:plans.size] do
      if !entry.searchedPlanStates.isEmpty && entry.searchedPlanStates.contains (planIdx, key) then continue
      let plan := plans[planIdx]!
      let cacheKey : SharedSuffixKey := ⟨plan.goals, hKey, key⟩
      let cached := if isolated then none else sharedSuffixCache[cacheKey]?
      let rem := remaining[planIdx]!
      let (report, retired) ← match cached with
        | some report => pure (report, true)
        | none =>
          if rem == 0 then
            allRetired := false
            continue
          -- Partial searches are reusable only at the same remaining budget.
          let prior := match entry.owned with
            | some own => own[planIdx]!
            | none => classes[(plan.goals, hKey)]?.getD {}
          let (r, next) := collectByClass p graph ret plan.goals plan.slices entry.task.historySites
            key rem prior entry.task.forbiddenMenus blocks
          if let some own := entry.owned then
            entry := {entry with owned := some (own.set! planIdx next)}
          pure (r, r.exhausted || rem == 192)
      diag := diag.merge (SearchDiag.ofSuffixReport report 1 (checker := checker))
      remaining := remaining.set! planIdx (remainingBudget report rem)
      let (hit,rejected) := checkCompletions p entry.task title base report.completions prefixLength accept
      diag := {diag with checkerRejections := diag.checkerRejections + rejected}
      if hit.isSome then return (entry,hit,diag)
      if !retired then allRetired := false
      else if plans.size > 1 then
        -- A single retired plan immediately retires its entire state.
        entry := {entry with searchedPlanStates := entry.searchedPlanStates.insert (planIdx, key)}
    if allRetired then
      let mut searchedPlanStates := entry.searchedPlanStates
      unless searchedPlanStates.isEmpty do
        for planIdx in [:plans.size] do
          searchedPlanStates := searchedPlanStates.erase (planIdx, key)
      entry := {entry with
        searchedStates := entry.searchedStates.insert root
        searchedPlanStates}
    else
      entry := {entry with hasDeferredTitles := true}
  return (entry,none,diag)

@[noinline] private def groupTitlesByState (entry : Pending) (stateKey : State → State) (titles : Array Path) :
    Array State × Std.HashMap State (Array Path) := Id.run do
  let mut stateOrder : Array State := #[]
  let mut groups : Std.HashMap State (Array Path) := {}
  for title in titles do
    let key := stateKey title.state
    if entry.cached title (fun _ => key) then continue
    match groups[key]? with
    | some arr =>
      groups := groups.insert key (arr.push title)
    | none =>
      stateOrder := stateOrder.push key
      groups := groups.insert key #[title]
  return (stateOrder, groups)

@[noinline] private def solveHistoryStateGroup (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (plans : Array PreparedPlan) (state : State) (prefixes : Array Path)
    (remaining : Array Nat) (sharedPrefixStarts : PrefixStarts)
    (accept : Path → Nat → Bool) (checker : Option String) (diag : SearchDiag) :
    Pending × Option (Path × Nat × Nat) × Array Nat × SearchDiag := Id.run do
  let mut entry := entry
  let mut remaining := remaining
  let mut diag := diag
  let mut prefixStarts : PrefixStarts := {}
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
          let r := collectTitleSuffixes p graph ret plan.goals plan.slices state rem entry.task.historySites entry.task.forbiddenMenus blocks
          diag := diag.merge (SearchDiag.ofSuffixReport r 0 (checker := checker))
          let planQualified := r.exhausted || rem == 192
          if planQualified then
            entry := {entry with suffixCache := entry.suffixCache.insert cacheKey r}
          else
            allQualified := false
          let nextRem := remainingBudget r rem
          remaining := remaining.set! planIdx nextRem
          pure (some r)
    let some report := report? | continue
    if !report.completions.isEmpty then anyCompletions := true
    for title in prefixes do
      unless report.missingGoal do
        diag := {diag with rootsTried := diag.rootsTried + 1}
      if report.completions.isEmpty then continue
      let prefixLength := Thunk.mk fun _ => actionCount title.moves
      let prefixStart? : Option EdgeStart ← match screenFrom entry.task with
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
      let (hit,rejected) := checkCompletions p entry.task title prefixStart? report.completions prefixLength accept
      diag := {diag with checkerRejections := diag.checkerRejections + rejected}
      if hit.isSome then return (entry,hit,remaining,diag)
  if allQualified then
    if !anyCompletions then
      let mut suffixCache := entry.suffixCache
      for planIdx in [:plans.size] do
        suffixCache := suffixCache.erase (planIdx, state)
      entry := {entry with
        searchedStates := entry.searchedStates.insert (rootKey state)
        suffixCache}
    else
      let mut searchedPrefixes := entry.searchedPrefixes
      for title in prefixes do
        searchedPrefixes := searchedPrefixes.insert (title.state.names, title.moves)
      entry := {entry with searchedPrefixes}
  return (entry, none, remaining, diag)

@[noinline] private def dedupStateRoots (stateKey : State → State) (roots : Array Path)
    (deferredTitles : Array (RootKey × Path)) : Array (RootKey × Path) := Id.run do
  -- Deduplicate within this round and pre-key canonical title states once.
  -- Only each task's retirement records can rule out a canonical state across rounds.
  let mut seenTitleStates : Std.HashSet RootKey := {}
  let mut keyedStateRoots : Array (RootKey × Path) := #[]
  for (key, title) in deferredTitles do
    if seenTitleStates.contains key then continue
    seenTitleStates := seenTitleStates.insert key
    keyedStateRoots := keyedStateRoots.push (key, title)
  for title in roots do
    let key := rootKey (stateKey title.state)
    if seenTitleStates.contains key then continue
    seenTitleStates := seenTitleStates.insert key
    keyedStateRoots := keyedStateRoots.push (key, title)
  return keyedStateRoots

@[specialize] private def solveIndexed {α : Type} (view : α → Checkpoint)
    (rows : (a : α) → SeedIndex.Rows (view a).path.state.regs)
    (p : Program) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (points : Std.HashMap Cursor (Array α)) (titles : Array Path)
    (sliceCache : SliceCache := {})
    (sharedPrefixStarts : PrefixStarts := {})
    (sharedSuffixCache : SharedSuffixCache := {})
    (guardMask : TitleGuardMask := titleGuardMask p)
    (prePointsRemaining : Option (Array Nat) := none)
    (preKeyedTitles : Option (Array (RootKey × Path)) := none) (classes : PlanClasses := {}) (blocks : BigStep.Table p := #[]) :
    Pending × Option (Path × Nat × Nat) × SearchDiag := Id.run do
  let checker := some entry.task.key.1
  let (entry, plans) := prepareEntryPlans graph ret sliceCache entry
  let mut entry := entry
  let mut diag : SearchDiag := {
    missingGoal := entry.goalMissing
    missingGoalReason := entry.goalMissingReason
    checker }
  let accept := entry.task.acceptPath
  let stateKey := titleKeyStateWithMask guardMask
  if plans.isEmpty then return (entry,none,diag)
  -- State-only tasks already have at most one root per canonical title state.
  -- Run checkpoints first (unless precomputed), then evaluate each unique
  -- canonical title state against `sharedSuffixCache` (or bounded
  -- `collectTitleSuffixes`) and retire each plan independently once it
  -- exhausts or completes a full 192-step search.
  if entry.task.titleStateOnly then
    entry := {entry with hasDeferredTitles := false}
    let keyed := match preKeyedTitles with
      | some keyed => keyed
      | none => dedupStateRoots stateKey titles #[]
    if (points.isEmpty || prePointsRemaining.isSome) && keyed.isEmpty then return (entry,none,diag)
    let (hit, remaining, nextDiag) := match prePointsRemaining with
      | some rem => (none, rem, diag)
      | none => solveCheckpointSeeds view rows p blocks graph ret plans points accept entry.task sharedPrefixStarts checker diag
    if hit.isSome || keyed.isEmpty then return (entry, hit, nextDiag)
    let isolated := entry.owned.isSome && prePointsRemaining.isNone
    return solveStateOnlyTitles p blocks graph ret entry plans keyed remaining isolated
      sharedSuffixCache classes accept checker nextDiag
  -- Remove roots already retired by this task. History-sensitive tasks keep every prefix.
  let (stateOrder, groups) := groupTitlesByState entry stateKey titles
  if (points.isEmpty || prePointsRemaining.isSome) && stateOrder.isEmpty then return (entry,none,diag)
  -- History-sensitive tasks: run non-title checkpoint seeds through searchSlices
  -- first, tracking each plan's remaining expansion budget for uncached title states.
  let (hit?, remaining, nextDiag) :=
    solveCheckpointSeeds view rows p blocks graph ret plans points accept entry.task sharedPrefixStarts checker diag
  diag := nextDiag
  if let some hit := hit? then return (entry, some hit, diag)
  let mut remaining := remaining
  for state in stateOrder do
    let (nextEntry, found?, nextRem, nextDiag) :=
      solveHistoryStateGroup p blocks graph ret entry plans state groups[state]! remaining
        sharedPrefixStarts accept checker diag
    entry := nextEntry
    remaining := nextRem
    diag := nextDiag
    if let some hit := found? then return (entry, some hit, diag)
  return (entry, none, diag)

def solvePending (p : Program) (graph : Graph) (ret : Array Nat)
    (entry : Pending) (points : Std.HashMap Cursor (Array Checkpoint)) (titles : Array Path)
    (sliceCache : SliceCache := {})
    (sharedPrefixStarts : PrefixStarts := {})
    (sharedSuffixCache : SharedSuffixCache := {})
    (guardMask : TitleGuardMask := titleGuardMask p)
    (prePointsRemaining : Option (Array Nat) := none)
    (preKeyedTitles : Option (Array (RootKey × Path)) := none) (classes : PlanClasses := {}) (blocks : BigStep.Table p := #[]) :
    Pending × Option (Path × Nat × Nat) × SearchDiag :=
  solveIndexed id (fun _ => ⟨_,rfl⟩) p graph ret entry points titles sliceCache sharedPrefixStarts sharedSuffixCache
    guardMask prePointsRemaining preKeyedTitles classes blocks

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
structure TitleRoots where
  queue : Array Path := #[]
  head : Nat := 0
  seen : Std.HashSet (NameMode × Moves) := {}
  suffixes : Std.HashMap State (Array Path × Bool) := {}
  parents : Std.HashMap (NameMode × Moves) ((NameMode × Moves) × Moves) := {}
  limited : Bool := false

def TitleRoots.advanceIO (roots : TitleRoots) (p : Program) (guardMask : TitleGuardMask)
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
    (cache : PrefixStarts)
    (roots : Array Path) : IO PrefixStarts := do
  -- Collect missing keys along parent chains in topological (parent-first) order.
  let mut needed : Array (NameMode × Moves) := #[]
  let mut queued : Std.HashSet (NameMode × Moves) := {}
  for title in roots do
    let startKey := (title.state.names, title.moves)
    if cache.contains startKey || queued.contains startKey then continue
    let mut chain : Array (NameMode × Moves) := #[]
    let mut cur := startKey
    while !cache.contains cur && !queued.contains cur do
      chain := chain.push cur
      queued := queued.insert cur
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

@[noinline] private def collectRoundPoints (db : Corpus) (pointOffset titleOffset : Nat) :
    IndexedPoints × Array Path × Array Path := Id.run do
  let mut points : IndexedPoints := {}
  let mut newRoots := #[]
  for i in [pointOffset:db.newPoints.size] do
    let (pos, point) := db.newPoints[i]!
    -- Compile before fan-out. Rebuilding with HashMap.map would reverse
    -- collision chains and alter equal-distance predecessor order.
    points := points.insert pos ((points[pos]?.getD #[]).push ⟨point, ⟨_,rfl⟩⟩)
    newRoots := newRoots.push point.path
  let titles := db.titles.extract titleOffset db.titles.size
  return (points, newRoots, titles)

@[noinline] private def partitionCandidates (d : Discovery) (pending : Array Pending)
    (stateKey : State → State) (keyedStateRoots : Array (RootKey × Path)) (roots : Array Path)
    (changed pointsEmpty frontierLimited : Bool) :
    Discovery × Array Pending × Array Pending := Id.run do
  let mut d := d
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
    if !changed && pointsEmpty && allCached then
      retry := retry.push entry
      if frontierLimited then
        let key := entry.task.reportKey
        let base := d.diags[key]?.getD {}
        let diag := {base with titleFrontierLimited := true}
        d := {d with diags := d.diags.insert key diag}
      continue
    candidates := candidates.push entry
  return (d, candidates, retry)

/-- Option group coverage is exactly acceptance of an indexed jump. Once
the first `checked` traces failed, only jumps on appended traces can change
that result. Other tasks can have evidence outside their replay index. -/
private def coveredSince (p : Program) (db : Corpus) (checked : Nat) (task : Task) : Bool := Id.run do
  if checked > 0 && isOptionGroupTask task.key.1 then
    if let some index := task.indexed then
      if db.traces.size == checked then return false
      let fresh := (index db).filter (·.trace >= checked)
      return (storedProof p db #[] task fresh).1.isSome
  return task.covered db

@[noinline] private def filterUncoveredCandidates (p : Program) (db : Corpus) (checked : Nat)
    (candidates : Array Pending) : IO (Array Pending) := do
  let coverJobs ← candidates.mapM fun entry =>
    IO.asTask (IO.lazyPure fun _ => coveredSince p db checked entry.task)
  let mut out := #[]
  for (entry, job) in candidates.zip coverJobs do
    unless (← IO.wait job >>= IO.ofExcept) do
      out := out.push entry
  return out

@[noinline] private def collectPlansToPrepare (uncovered : Array Pending) :
    Array (Array Observation) := Id.run do
  let mut plansToPrepare : Array (Array Observation) := #[]
  for entry in uncovered do
    if entry.plans.isSome then continue
    for plan in entry.task.plans do
      plansToPrepare := plansToPrepare.push plan.toArray
  return plansToPrepare

private def Discovery.recordSearch (d : Discovery) (p : Program) (idx : Tags) (frontierLimited : Bool)
    (task : Task) (found : Option (Path × Nat × Nat)) (diag : SearchDiag) : IO (Discovery × Bool) := do
  let key := task.reportKey
  let merged := (d.diags[key]?.getD {}).merge diag
  let merged := if frontierLimited then {merged with titleFrontierLimited := true} else merged
  let d := {d with diags := d.diags.insert key merged}
  let some (path, cut, stop) := found | return (d, false)
  if d.proved.contains task.key then return (d, false)
  let db ← IO.ofExcept (d.db.add p idx (if task.extend then continueRankedFork p path else path))
  return ({d with db, proved := d.proved.insert task.key ⟨cut, stop, d.db.traces.size⟩}, true)

@[noinline] private def joinDiscoveryWorkers (p : Program) (idx : Tags) (d : Discovery)
    (frontierLimited : Bool) (retry : Array Pending)
    (workers : Array (_root_.Task (Except IO.Error (Pending × Option (Path × Nat × Nat) × SearchDiag)))) :
    IO (Discovery × Array Pending × Bool) := do
  let mut d := d
  let mut retry := retry
  let mut added := false
  for worker in workers do
    let (entry, found, diag) ← IO.wait worker >>= IO.ofExcept
    let (next, fresh) ← d.recordSearch p idx frontierLimited entry.task found diag
    d := next
    added := added || fresh
    if found.isNone then retry := retry.push entry
  return (d, retry, added)

private structure DiscoverState where
  d : Discovery
  pending : Array Pending
  pointOffset : Nat := 0
  titleOffset : Nat := 0
  frontier : TitleRoots := {}
  checkedSize : Option Nat := none
  round : Nat := 0
  dispatched : Nat := 0
  advanceNanos : Nat := 0
  solveNanos : Nat := 0
  sliceCache : SliceCache := {}
  edgeStarts : PrefixStarts := {}
  deferredTitles : Array (RootKey × Path) := #[]
  sharedSuffixCache : SharedSuffixCache := {}
  classes : PlanClasses := {}

private abbrev AfterPoints := Pending × Option (Array Nat)

@[noinline] private def prepareSharedSuffixes (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (sliceCache : SliceCache) (keyedStateRoots : Array (RootKey × Path)) (postPoints : Array AfterPoints)
    (sharedSuffixCache : SharedSuffixCache) (classes : PlanClasses) :
    IO (Array AfterPoints × SharedSuffixCache × PlanClasses) := do
  let mut classes := classes
  let mut sharedSuffixCache := sharedSuffixCache
  -- Precompute unique uncached canonical suffix queries for active
  -- `titleStateOnly` tasks grouped by `(goals, historySites)` in parallel,
  -- capping each group strictly to 192 expansions per round.
  let mut groupOrder : Array (Array Observation × HistoryKey) := #[]
  let mut groupData : Std.HashMap (Array Observation × HistoryKey)
      (Array Slice × Std.HashSet Cursor × Array (Pending × Nat)) := {}
  let mut readyUncovered : Array (Pending × Option (Array Nat)) := #[]
  for (entry, preRem) in postPoints do
    -- Checkpoint rounds precompute at full budget even if this owner's
    -- checkpoint search left only a fraction of that budget.
    if entry.task.titleStateOnly && (entry.owned.isNone || preRem.isSome) && !keyedStateRoots.isEmpty then
      let (entry, plans) := prepareEntryPlans graph ret sliceCache entry
      readyUncovered := readyUncovered.push (entry, preRem)
      let hKey := entry.task.monitor
      -- Group the plans first. Each worker needs only the roots it reaches
      -- before its expansion budget runs out.
      for planIdx in [:plans.size] do
        if let some remArr := preRem then
          if remArr[planIdx]?.getD 0 == 0 then continue
        let plan := plans[planIdx]!
        let gKey := (plan.goals, hKey)
        match groupData[gKey]? with
        | some (slices, hSites, owners) =>
          groupData := groupData.insert gKey (slices, hSites, owners.push (entry, planIdx))
        | none =>
          groupOrder := groupOrder.push gKey
          groupData := groupData.insert gKey (plan.slices, entry.task.historySites, #[(entry, planIdx)])
    else
      readyUncovered := readyUncovered.push (entry, preRem)
  if !groupOrder.isEmpty then
    let suffixJobs ← groupOrder.mapM fun gKey =>
      let (slices, hSites, owners) := groupData[gKey]!
      let prior := classes[gKey]?.getD {}
      IO.asTask (IO.lazyPure fun _ => Id.run do
        let mut cases := prior
        let mut results : Array (SharedSuffixKey × SuffixSearchReport) := #[]
        let mut seen : Std.HashSet State := {}
        let mut rem := 192
        -- Keep owner order and root order. A root retired by one owner may
        -- still need a search for another owner in the same group.
        for (entry, planIdx) in owners do
          for (root, _) in keyedStateRoots do
            let key := root.state
            if rem == 0 then return (results, gKey, cases)
            if entry.searchedStates.contains root ||
                entry.searchedPlanStates.contains (planIdx, key) || seen.contains key then continue
            if sharedSuffixCache.contains ⟨gKey.1, gKey.2, key⟩ then continue
            seen := seen.insert key
            let (report, next) := collectByClass p graph ret gKey.1 slices hSites key rem cases gKey.2.forbidden blocks
            cases := next
            if report.exhausted || rem == 192 then
              results := results.push (⟨gKey.1, gKey.2, key⟩, report)
            rem := remainingBudget report rem
        return (results, gKey, cases))
    for job in suffixJobs do
      let (results, gKey, cases) ← IO.wait job >>= IO.ofExcept
      classes := classes.insert gKey cases
      for (cacheKey, report) in results do
        sharedSuffixCache := sharedSuffixCache.insert cacheKey report
  return (readyUncovered, sharedSuffixCache, classes)

@[noinline] private def runPointJobs (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (idx : Tags) (d : Discovery) (points : IndexedPoints)
    (sliceCache : SliceCache) (edgeStarts : PrefixStarts) (uncovered retry : Array Pending) (frontierLimited noRoots : Bool) :
    IO (Discovery × Array Pending × Array AfterPoints × Bool) := do
  let mut d := d
  let mut retry := retry
  -- When checkpoints exist, run `titleStateOnly` checkpoint search first so
  -- checkpoint-solved tasks and budget-exhausted plans skip suffix precomputation.
  let mut added := false
  let mut postPoints : Array (Pending × Option (Array Nat)) := #[]
  if !points.isEmpty && uncovered.any (fun e => e.task.titleStateOnly) then
    let mut ptJobs : Array (Option (_root_.Task (Except IO.Error (Pending × Option (Path × Nat × Nat) × SearchDiag × Array Nat)))) := #[]
    for entry in uncovered do
      if entry.task.titleStateOnly then
        ptJobs := ptJobs.push (some (← IO.asTask (IO.lazyPure fun _ =>
          solvePointsOnly p blocks graph ret entry points sliceCache edgeStarts)))
      else
        ptJobs := ptJobs.push none
    for (entry, job?) in uncovered.zip ptJobs do
      match job? with
      | none => postPoints := postPoints.push (entry, none)
      | some job =>
        let (entry, found, diag, rem) ← IO.wait job >>= IO.ofExcept
        let (next, fresh) ← d.recordSearch p idx frontierLimited entry.task found diag
        d := next
        added := added || fresh
        if found.isNone then
          if noRoots then retry := retry.push entry
          else postPoints := postPoints.push (entry, some rem)
  else
    for entry in uncovered do
      postPoints := postPoints.push (entry, none)
  return (d, retry, postPoints, added)

@[noinline] private def discoverRound (p : Program) (blocks : BigStep.Table p) (graph : Graph) (ret : Array Nat)
    (guardMask : TitleGuardMask)
    (idx : Tags) (c : Catalog) (book : Array Guide.Section) (replayed : Nat) (st : DiscoverState) :
    IO (DiscoverState × Bool) := do
  let round := st.round + 1
  let db := st.d.db
  if st.checkedSize != some db.traces.size || round % 100 == 0 then
    let timing := if round > 1 then
      s!", steady advance {st.advanceNanos/1000000} ms, steady solve {st.solveNanos/1000000} ms" else ""
    IO.println s!"Worklist round {round}: {st.pending.size} tasks, {db.traces.size} replays, {st.dispatched} task dispatches{timing}."
    (← IO.getStdout).flush
  let (points, newRoots, titles) := collectRoundPoints db st.pointOffset st.titleOffset
  let pointOffset := db.newPoints.size
  let titleOffset := db.titles.size
  let advanceStart ← IO.monoNanosNow
  let (frontier, evolved) ← st.frontier.advanceIO p guardMask (titles ++ newRoots) 192
  let advanceEnd ← IO.monoNanosNow
  let advanceNanos := if round > 1 then st.advanceNanos + (advanceEnd - advanceStart) else st.advanceNanos
  let roots := titles ++ evolved
  if roots.isEmpty && st.deferredTitles.isEmpty && points.isEmpty && (frontier.head < frontier.queue.size) then
    return ({ st with round, pointOffset, titleOffset, frontier, advanceNanos }, true)
  let changed := st.checkedSize != some db.traces.size
  let checkedSize := some db.traces.size
  let mut d := st.d
  let mut pending := st.pending
  if changed then
    let (next, withdrawn) := retireSatisfied p c book db d.proved pending
    pending := next
    if withdrawn > 0 then d := { d with withdrawn := d.withdrawn + withdrawn }
  let stateKey := titleKeyStateWithMask guardMask
  let keyedStateRoots := dedupStateRoots stateKey roots st.deferredTitles
  let solveStart ← IO.monoNanosNow
  let (partitioned, candidates, retry) :=
    partitionCandidates d pending stateKey keyedStateRoots roots changed points.isEmpty frontier.limited
  -- All surviving tasks missed the previous snapshot. On the first round
  -- only a complete proof replay can establish that miss.
  let uncovered ← if changed then
      filterUncoveredCandidates p db (st.checkedSize.getD replayed) candidates
    else pure candidates
  let plansToPrepare := collectPlansToPrepare uncovered
  let mut sliceCache := st.sliceCache
  if !plansToPrepare.isEmpty then
    sliceCache ← populateSliceCache graph ret sliceCache plansToPrepare
  let mut edgeStarts ← checkpointStarts p db st.pointOffset st.edgeStarts
  let (afterPoints, retry, postPoints, pointAdded) ←
    runPointJobs p blocks graph ret idx partitioned points sliceCache edgeStarts uncovered retry frontier.limited keyedStateRoots.isEmpty
  let (readyUncovered, sharedSuffixCache, classes) ←
    prepareSharedSuffixes p blocks graph ret sliceCache keyedStateRoots postPoints st.sharedSuffixCache st.classes
  if readyUncovered.any (fun (e, _) => !e.task.titleStateOnly && (screenFrom e.task).isSome) then
    edgeStarts ← ensureEdgeStarts p frontier.parents edgeStarts roots
  let mut workers := #[]
  for (entry, preRem) in readyUncovered do
    let starts := if entry.task.titleStateOnly then #[] else roots
    let preKeyed := if entry.task.titleStateOnly then some keyedStateRoots else none
    workers := workers.push (← IO.asTask (IO.lazyPure fun _ =>
      solveIndexed Sigma.fst Sigma.snd p graph ret entry points starts sliceCache edgeStarts sharedSuffixCache guardMask preRem preKeyed classes blocks))
  let (result, retry, added) ← joinDiscoveryWorkers p idx afterPoints frontier.limited retry workers
  let solveEnd ← IO.monoNanosNow
  let solveNanos := if round > 1 then st.solveNanos + (solveEnd - solveStart) else st.solveNanos
  let dispatched := st.dispatched + candidates.size
  -- Checkpoints and earlier titles share each plan's budget. Only tasks
  -- with unfinished searches need to inspect the roots again. Full-budget
  -- limits retire a plan just like exhaustion, so drain rounds make progress.
  let starved := retry.filter (·.hasDeferredTitles)
  let deferredTitles :=
    if starved.isEmpty then #[]
    else keyedStateRoots.filter fun (key, _) =>
      starved.any fun entry => !entry.searchedStates.contains key
  let keepGoing := pointAdded || added || !deferredTitles.isEmpty || (frontier.head < frontier.queue.size)
  let nextSt : DiscoverState := {
    d := result, pending := retry, pointOffset, titleOffset, frontier, checkedSize,
    round, dispatched, advanceNanos, solveNanos, sliceCache, edgeStarts, deferredTitles, sharedSuffixCache, classes }
  return (nextSt, keepGoing)

/-- Each round reads one snapshot. Unresolved plans keep their slices and
retry unfinished title searches alongside newly admitted roots and checkpoints.
When supplied, `proved` must be the complete replay of these tasks on `initial`. -/
def discover (p : Program) (graph : Graph) (tasks : Array Task) (idx : Tags) (initial : Corpus)
    (proved : Option Proved := none) (c : Catalog := {}) (book : Array Guide.Section := #[])
    (diags : Std.HashMap (String × String) SearchDiag := {}) : IO Discovery := do
  let ret := graph.returnDistances
  let guardMask := titleGuardMask p
  let blocks := BigStep.compile p graph (fun n => n.ins.op matches .go _) true
  let replayed := if proved.isSome then initial.traces.size else 0
  let mut st : DiscoverState := {
    d := ⟨initial, proved.getD {}, diags, 0⟩
    pending := assignOwners tasks }
  while !st.pending.isEmpty do
    let (nextSt, keepGoing) ← discoverRound p blocks graph ret guardMask idx c book replayed st
    st := nextSt
    unless keepGoing do break
  IO.println s!"Worklist finished after {st.round} rounds with {st.d.db.traces.size} replays, {st.d.withdrawn} unproved derived tasks withdrawn before dispatch after their condition passed, steady advance {st.advanceNanos/1000000} ms, steady solve {st.solveNanos/1000000} ms."
  (← IO.getStdout).flush
  return st.d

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

/-- At any tier, a repeated plan uses the same seeds, budget and checker.
Stable deduplication preserves the first accepted witness, even on ties. -/
theorem eraseDups_first {α β : Type} [BEq α] [LawfulBEq α] (run : α → Option β) (plans : List α) :
    plans.eraseDups.findSome? run = plans.findSome? run := by
  suffices ∀ seen, (List.eraseDups.loop plans seen).findSome? run =
      (seen.reverse ++ plans).findSome? run by simpa [List.eraseDups] using this []
  induction plans with
  | nil => simp [List.eraseDups.loop]
  | cons a rest ih =>
    intro seen
    rw [List.eraseDups.loop]
    split
    · rename_i h
      rw [ih, List.findSome?_append, List.findSome?_append]
      cases e : seen.reverse.findSome? run with
      | some => rfl
      | none =>
        have miss := List.findSome?_eq_none_iff.mp e a (List.mem_reverse.mpr (List.mem_of_elem_eq_true h))
        simp [List.findSome?_cons, miss]
    · simp [ih]

/-- Search open declarations on a shared snapshot and admit their checked
continuations in declaration order, independently of worker scheduling.
When supplied, `proved` must be the complete replay of these tasks on `db`. -/
def discoverEntriesCached (p : Program) (graph : Graph) (cg : CallGraph) (tasks : Array Task)
    (idx : Tags) (db : Corpus) (missing : Std.HashSet (String × String)) (pass : EntryPass)
    (phaseCache : PhaseCache := {}) (proved : Option Proved := none) : IO (Corpus × PhaseCache) := do
  -- Inventory searches can themselves append traces before plan admission.
  let baseTraces := db.traces.size
  let pending := tasks.filter fun t =>
    -- A replay hit can belong to a sibling sharing the key. Only reuse misses.
    let checked := if proved.any (!·.contains t.key) then baseTraces else 0
    missing.contains t.reportKey && !coveredSince p db checked t
  if pass == .neighbors then
    let sites := pending.toList.flatMap fun t => t.plans.flatten.map (·.cursor)
    return (← neighboringInputs p idx graph db sites, phaseCache)
  let (db, phaseCache) ← if pass == .inventory then
      entryInventories p graph cg pending idx db phaseCache
    else pure (db, phaseCache)
  let points := if pass == .title then #[] else db.newPoints.filterMap (cg.checkpointPort graph ·.2.path)
  let prepared := pending.map fun task =>
    let plans := (task.plans.mergeSort (fun x y => x.length ≥ y.length)).eraseDups
    let accept : Path → Nat → Bool := match task.acceptsFrom with
      | some checkFrom => fun path cut =>
        let tape := Trace.ofPath path
        let stop := tape.moves.foldl (fun n r => n + r.2) 0
        match (replayTraceStarts p tape #[cut])[cut]? with
        | some start => checkFrom tape.names start (tape.slice cut stop) path.state
        | none => false
      | none => task.acceptPath
    (task, plans, accept)
  let transferred : Array (Option Path) ←
    if pass == .transfer || pass == .finish then
      prepared.mapM fun (task, plans, accept) =>
        transferPlansIO p graph db plans accept task.titleStateOnly
    else
      pure (Array.mkArray prepared.size none)
  let admit := fun (paths : Array (Option Path)) => do
    let mut result := db
    for ((task, _, _), path?) in prepared.zip paths do
      if let some path := path? then
        unless result.traces.size > baseTraces && coveredSince p result baseTraces task do
          result ← IO.ofExcept (result.add p idx (continueRankedFork p path))
    pure result
  if pass == .transfer then
    return (← admit transferred, phaseCache)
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
  let blocks := BigStep.compile p graph (fun n => n.ins.op matches .test ..) true
  let origins := entryOrigins p graph cg db.titles
  let planWaves := openCount < 8
  let searches ← (prepared.zip transferred).mapM fun ((task, plans, accept), path?) => do
    if path?.isSome then return #[]
    let sites := if pass == .inventory || pass == .finish then {} else task.historySites
    let skip := task.key.1 == "includesSkipped"
    let plans := plans.toArray
    let flags ← if planWaves then plans.mapM fun _ => IO.mkRef false else pure #[]
    plans.zipWithIndex.mapM fun (plan, i) =>
      let priority := flags[i]?.map fun won => ⟨flags.extract 0 i, won⟩
      newEntrySearch p graph cg plan db.titles points sites skip accept passCache priority blocks origins
  let foundPaths : Array (Option Path) ←
    if planWaves then
      let mut winners := transferred
      for tierBudget in budgets do
        let mut planOffset := 0
        while true do
          let mut active := 0
          for idx in [:prepared.size] do
            if winners[idx]!.isNone && planOffset < searches[idx]!.size then
              active := active + 1
          if active == 0 then break
          let batchSize := max 1 ((4 + active - 1) / active)
          let mut waveJobs : Array (Nat × _root_.Task (Except IO.Error (Option Path))) := #[]
          for off in [:batchSize] do
            let pIdx := planOffset + off
            for idx in [:searches.size] do
              if winners[idx]!.isSome then continue
              let some search := searches[idx]![pIdx]? | continue
              let job ← IO.asTask (search tierBudget)
              waveJobs := waveJobs.push (idx, job)
          winners ← awaitEntryWave winners waveJobs
          planOffset := planOffset + batchSize
      pure winners
    else
      let taskJobs ← (searches.zip transferred).mapM fun (plans, path?) => do
        if let some path := path? then
          return ← IO.asTask (pure (some path))
        IO.asTask do
          for tierBudget in budgets do
            for search in plans do
              if let some path ← search tierBudget then return some path
          return none
      taskJobs.mapM fun w => IO.wait w >>= IO.ofExcept
  let result ← admit foundPaths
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
  let base := tags p sections c table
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

end Clannad.Verify
