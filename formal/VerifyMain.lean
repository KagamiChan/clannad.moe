import Checks.Planner
import Checks.Formula
import Checks.Badges
import Checks.Guide
import Checks.Persistent
import Checks.WorklistHistory
import Checks.Criteria
import Checks.Audit
import Checks.Diagnostics
import Checks.TomoyoCat
import Clannad.GuideLoader
import Clannad.Verify.Diagnose

open Clannad Generated Verify

private def withGuide (run : Array Guide.Section → Guide.Menus → IO Unit) : IO Unit := do
  let (sections, table) ← loadGuide "../data"
  run sections table

private structure TestShard where
  index : Nat
  total : Nat
  deriving BEq, Repr

private inductive TestScope where
  | all
  | corpusFree
  | corpusOnly
  deriving BEq, Repr

private structure TestOptions where
  corpus : Option System.FilePath := none
  shard : Option TestShard := none
  scope : TestScope := .all
  deriving BEq, Repr

private inductive TestSuite where
  | criteria
  | conditionRetirement
  | diagnostics
  | tomoyoCat
  | auditCorpusFree
  | audit
  | history
  | prompt
  | planner
  | formula
  | badges
  | worklistHistory
  | basketball
  | reference
  | endingCard
  | kappeiSkipped
  | hidden
  | savedSchool
  | successor
  deriving BEq, Repr, Inhabited

private def TestSuite.needsCorpus : TestSuite → Bool
  | .criteria | .conditionRetirement | .diagnostics | .tomoyoCat | .auditCorpusFree => false
  | _ => true

private def TestSuite.needsCatalog : TestSuite → Bool
  | .tomoyoCat | .planner => true
  | _ => false

private def TestSuite.needsPlanner : TestSuite → Bool
  | .planner => true
  | _ => false

private def TestSuite.weight : TestSuite → Nat
  | .planner => 190
  | .savedSchool => 60
  | .auditCorpusFree => 55
  | .audit => 45
  | .worklistHistory => 20
  | .basketball => 15
  | .hidden => 12
  | .successor => 10
  | .endingCard => 8
  | .history => 6
  | .formula => 5
  | .badges => 5
  | .reference => 5
  | .kappeiSkipped => 5
  | .tomoyoCat => 5
  | .prompt => 4
  | .criteria => 4
  | .conditionRetirement => 2
  | .diagnostics => 2

private def allTestSuites : Array TestSuite := #[
  .criteria,
  .conditionRetirement,
  .diagnostics,
  .tomoyoCat,
  .auditCorpusFree,
  .audit,
  .history,
  .prompt,
  .planner,
  .formula,
  .badges,
  .worklistHistory,
  .basketball,
  .reference,
  .endingCard,
  .kappeiSkipped,
  .hidden,
  .savedSchool,
  .successor
]

private def parseShard (value : String) : Except String TestShard := do
  match value.splitOn "/" with
  | [idxStr, totalStr] =>
    let some index := idxStr.toNat? | throw s!"invalid shard index in {value}"
    let some total := totalStr.toNat? | throw s!"invalid shard total in {value}"
    if total == 0 || index == 0 || index > total then
      throw s!"shard {value} must satisfy 1 <= index <= total"
    pure { index, total }
  | _ => throw s!"invalid shard format {value}, expected <index>/<total>"

private def parseTestOptions (args : List String) : Except String TestOptions := do
  let rec parse (opts : TestOptions) : List String → Except String TestOptions
    | [] => do
      if opts.scope == .corpusFree && opts.corpus.isSome then
        throw "--corpus and --corpus-free are mutually exclusive"
      pure opts
    | "--corpus" :: file :: rest => do
      if opts.corpus.isSome then throw "choose one corpus file"
      parse { opts with corpus := some (System.FilePath.mk file) } rest
    | "--shard" :: spec :: rest => do
      if opts.shard.isSome then throw "choose one --shard specification"
      let shard ← parseShard spec
      parse { opts with shard := some shard } rest
    | "--corpus-free" :: rest => do
      if opts.scope == .corpusOnly then
        throw "--corpus-free and --corpus-only are mutually exclusive"
      parse { opts with scope := .corpusFree } rest
    | "--corpus-only" :: rest => do
      if opts.scope == .corpusFree then
        throw "--corpus-free and --corpus-only are mutually exclusive"
      parse { opts with scope := .corpusOnly } rest
    | flag :: _ => throw s!"unknown or incomplete --test option {flag}"
  parse {} args

private def shardUnits (suites : Array TestSuite) : Array (Nat × Nat × Array TestSuite) := Id.run do
  let coLocate := suites.contains .worklistHistory && suites.contains .basketball
  let mut units : Array (Nat × Nat × Array TestSuite) := #[]
  for h : i in [0:suites.size] do
    let suite := suites[i]
    if coLocate && suite == .basketball then
      continue
    else if coLocate && suite == .worklistHistory then
      let group := #[.worklistHistory, .basketball]
      let weight := TestSuite.weight .worklistHistory + TestSuite.weight .basketball
      units := units.push (i, weight, group)
    else
      units := units.push (i, suite.weight, #[suite])
  units

private def selectTestSuites (opts : TestOptions) : Array TestSuite :=
  let suites := match opts.scope with
    | .all => allTestSuites
    | .corpusFree => allTestSuites.filter (!·.needsCorpus)
    | .corpusOnly => allTestSuites.filter (·.needsCorpus)
  match opts.shard with
  | none => suites
  | some shard =>
    Id.run do
      let units := shardUnits suites
      let mut loads := Array.mkArray shard.total 0
      let mut buckets : Array (Array TestSuite) := Array.mkArray shard.total #[]
      let mut remaining : Array (Nat × Nat × Array TestSuite) := #[]
      for unit in units do
        let (_, weight, group) := unit
        if group.contains .planner then
          let target := shard.total - 1
          loads := loads.set! target (loads[target]! + weight)
          buckets := buckets.set! target (buckets[target]! ++ group)
        else
          remaining := remaining.push unit
      let ordered := remaining.qsort fun (i1, w1, _) (i2, w2, _) =>
        if w1 != w2 then w1 > w2 else i1 < i2
      for (_, weight, group) in ordered do
        let mut best := 0
        for b in [1:shard.total] do
          if loads[b]! < loads[best]! then
            best := b
        loads := loads.set! best (loads[best]! + weight)
        buckets := buckets.set! best (buckets[best]! ++ group)
      let selected := buckets[shard.index - 1]!
      suites.filter (fun s => selected.contains s)

private def shardSelectionTests : IO Unit := do
  let corpusFree := selectTestSuites { scope := .corpusFree }
  let expectedCorpusFree : Array TestSuite :=
    #[.criteria, .conditionRetirement, .diagnostics, .tomoyoCat, .auditCorpusFree]
  unless corpusFree == expectedCorpusFree do
    throw (IO.userError s!"unexpected corpus-free suites: {repr corpusFree}")
  let corpusOnly := selectTestSuites { scope := .corpusOnly }
  let shards := (Array.range 4).map fun i =>
    selectTestSuites { scope := .corpusOnly, shard := some { index := i + 1, total := 4 } }
  let combined := shards.foldl (· ++ ·) #[]
  unless combined.size == corpusOnly.size && corpusOnly.all (fun s => combined.contains s) do
    throw (IO.userError "corpus-only 4-way sharding did not partition all corpus-backed suites")
  unless shards[3]!.contains .planner do
    throw (IO.userError "planner must remain pinned to shard 4/4")
  let shardOf (s : TestSuite) : Option Nat :=
    (Array.range 4).find? fun i => shards[i]!.contains s
  unless shardOf .worklistHistory == shardOf .basketball do
    throw (IO.userError "worklistHistory and basketball must share a shard")
  let heavyShards := #[.planner, .savedSchool, .audit, .worklistHistory].filterMap shardOf
  unless heavyShards.size == 4 &&
      (Array.range 4).all (fun i => heavyShards.contains i) do
    throw (IO.userError s!"heavy suites did not map to distinct shards: {repr heavyShards}")

private def requireLoaded {α : Type} (name : String) : Option α → IO α
  | some value => pure value
  | none => throw (IO.userError s!"internal error: {name} was not loaded")

private def runSuiteIsolated (action : IO Unit) : IO (String × Except IO.Error Unit) := do
  IO.FS.withIsolatedStreams (isolateStderr := false) do
    try
      action
      return .ok ()
    catch e =>
      return .error e

private def runSuitesParallel (suites : Array (IO Unit)) (schedule : Array Nat)
    (maxConcurrency : Nat := 4) : IO Unit := do
  let entries ← runIndexed suites.size schedule maxConcurrency fun i =>
    runSuiteIsolated suites[i]!
  let mut firstError : Option IO.Error := none
  for (out, res) in entries do
    unless out.isEmpty do IO.print out
    if firstError.isNone then
      if let .error e := res then firstError := some e
  (← IO.getStdout).flush
  if let some e := firstError then throw e

private def runTests (opts : TestOptions) : IO Unit :=
  withGuide fun sections table => do
    let suites := selectTestSuites opts
    let shareRuns := suites.contains .worklistHistory && suites.contains .basketball
    let c ←
      if shareRuns || suites.any (·.needsCatalog) then
        some <$> IO.ofExcept (catalog Generated.program sections table)
      else
        pure none
    let graph ←
      if suites.any (·.needsPlanner) then
        some <$> Planner.load
      else
        pure none
    let db ←
      if suites.any (·.needsCorpus) then
        some <$> guideRegressionCorpus sections table opts.corpus
      else
        pure none
    let sharedRuns ←
      if shareRuns then do
        let cat ← requireLoaded "catalog" c
        let corpus ← requireLoaded "corpus" db
        some <$> IO.asTask (IO.lazyPure fun _ =>
          (inputRuns Generated.program (tags Generated.program #[] cat) corpus.traces).runs)
      else
        pure none
    let runs : IO (Option (Array InputRun)) := do
      let some task := sharedRuns | return none
      return some (← IO.wait task >>= IO.ofExcept)
    let actions : Array (IO Unit) := suites.map fun suite => do
      match suite with
      | .criteria =>
        indexedWorkerTests
        shardSelectionTests
        criteriaTests sections table
      | .conditionRetirement => conditionRetirementTest
      | .diagnostics => diagnosticsTest
      | .tomoyoCat => tomoyoCatTest Generated.program (← requireLoaded "catalog" c)
      | .auditCorpusFree => auditCorpusFreeTests sections table
      | .audit => auditCorpusTests sections table (← requireLoaded "corpus" db) opts.corpus
      | .history => historyTest sections table (← requireLoaded "corpus" db)
      | .prompt => promptTests table (← requireLoaded "corpus" db)
      | .planner =>
        plannerTests (← requireLoaded "catalog" c) sections table
          (← requireLoaded "corpus" db) (← requireLoaded "planner graph" graph)
      | .formula => formulaTests sections table (← requireLoaded "corpus" db)
      | .badges => badgeTests sections table (← requireLoaded "corpus" db)
      | .worklistHistory => worklistHistoryTest sections table (← requireLoaded "corpus" db) (← runs)
      | .basketball => basketballTest sections table (← requireLoaded "corpus" db) (← runs)
      | .reference => referenceTests sections table (← requireLoaded "corpus" db)
      | .endingCard => endingCardTests sections table (← requireLoaded "corpus" db)
      | .kappeiSkipped => kappeiSkippedTest sections table (← requireLoaded "corpus" db)
      | .hidden => testHidden sections table (← requireLoaded "corpus" db)
      | .savedSchool => savedSchoolTest sections table (← requireLoaded "corpus" db)
      | .successor => successorTest sections table (← requireLoaded "corpus" db)

    -- Prioritize heavy suites only after sharding. Logs retain the selected suite order.
    let (heavy, rest) := (Array.range suites.size).partition fun i =>
      match suites[i]! with
      | .planner | .savedSchool | .audit | .auditCorpusFree | .worklistHistory | .basketball => true
      | _ => false
    runSuitesParallel actions (heavy ++ rest)

set_option compiler.extract_closed false in
def main (args : List String) : IO Unit :=
  match args with
  | "--test" :: rest => do
    let opts ← IO.ofExcept (parseTestOptions rest)
    runTests opts
  | ["diff",left,right] => diffReports left right
  | ["diagnose",kind,id] => withGuide fun sections table => diagnose Generated.program kind id {} sections table
  | ["diagnose",kind,id,"--corpus",file] => withGuide fun sections table =>
    diagnose Generated.program kind id {corpus := some file} sections table
  | ["query","--from",n] => withGuide (query Generated.program [n])
  | ["query","--from",n,"--to",m] => withGuide (query Generated.program [n,m])
  | _ => do
    let opts ← IO.ofExcept (parseOptions args)
    withGuide (verifyAll Generated.program opts)
