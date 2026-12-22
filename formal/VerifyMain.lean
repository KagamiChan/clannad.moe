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
  | indexedWorker
  deriving BEq, Repr

private def TestSuite.needsCorpus : TestSuite → Bool
  | .criteria | .conditionRetirement | .diagnostics | .tomoyoCat | .indexedWorker => false
  | _ => true

private def TestSuite.needsCatalog : TestSuite → Bool
  | .tomoyoCat | .planner => true
  | _ => false

private def TestSuite.needsPlanner : TestSuite → Bool
  | .planner => true
  | _ => false

private def TestSuite.weight : TestSuite → Nat
  | .planner => 14
  | .audit => 13
  | .basketball => 12
  | .worklistHistory => 11
  | .savedSchool => 10
  | .successor => 9
  | .hidden => 8
  | .reference => 7
  | .history => 6
  | .formula => 5
  | .badges => 4
  | .prompt => 3
  | .endingCard => 2
  | .kappeiSkipped => 1
  | _ => 0

private def allTestSuites : Array TestSuite := #[
  .criteria,
  .conditionRetirement,
  .diagnostics,
  .tomoyoCat,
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
  .successor,
  .indexedWorker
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

private def selectTestSuites (opts : TestOptions) : Array TestSuite :=
  let suites := match opts.scope with
    | .all => allTestSuites
    | .corpusFree => allTestSuites.filter (!·.needsCorpus)
    | .corpusOnly => allTestSuites.filter (·.needsCorpus)
  match opts.shard with
  | none => suites
  | some shard =>
    Id.run do
      let mut selected := #[]
      for h : i in [0:suites.size] do
        if i % shard.total + 1 == shard.index then
          selected := selected.push suites[i]
      selected

private def scheduleCorpusSuites (suites : Array TestSuite) : Array Nat :=
  (Array.range suites.size).qsort fun a b =>
    let wa := (suites[a]?.map (·.weight)).getD 0
    let wb := (suites[b]?.map (·.weight)).getD 0
    if wa != wb then wb.blt wa else a.blt b

private def requireLoaded {α : Type} (name : String) : Option α → IO α
  | some value => pure value
  | none => throw (IO.userError s!"internal error: {name} was not loaded")

private def runTests (opts : TestOptions) : IO Unit :=
  withGuide fun sections table => do
    let suites := selectTestSuites opts
    let corpusFreeSuites := suites.filter (!·.needsCorpus)
    let corpusSuites := suites.filter (·.needsCorpus)
    let needsSharedRuns :=
      corpusSuites.contains .worklistHistory && corpusSuites.contains .basketball
    let c ←
      if suites.any (·.needsCatalog) || needsSharedRuns then
        some <$> IO.ofExcept (catalog Generated.program sections table)
      else
        pure none
    let graph ←
      if suites.any (·.needsPlanner) then
        some <$> Planner.load
      else
        pure none
    for suite in corpusFreeSuites do
      match suite with
      | .criteria => criteriaTests sections table
      | .conditionRetirement => conditionRetirementTest
      | .diagnostics => diagnosticsTest
      | .tomoyoCat => tomoyoCatTest Generated.program (← requireLoaded "catalog" c)
      | .indexedWorker => indexedWorkerTests
      | _ => pure ()
    if !corpusSuites.isEmpty then
      let db ← guideRegressionCorpus sections table opts.corpus
      let sharedRunsTask ←
        if needsSharedRuns then
          let cat ← requireLoaded "catalog" c
          some <$> IO.asTask (IO.lazyPure fun _ =>
            (inputRuns Generated.program (tags Generated.program #[] cat) db.traces).runs)
        else
          pure none
      let getSharedRuns : IO (Option (Array InputRun)) :=
        match sharedRunsTask with
        | some task => some <$> (IO.wait task >>= IO.ofExcept)
        | none => pure none
      let actions : Array (IO Unit) := corpusSuites.map fun suite =>
        match suite with
        | .audit => auditTests sections table db opts.corpus
        | .history => historyTest sections table db
        | .prompt => promptTests table db
        | .planner => do
          plannerTests (← requireLoaded "catalog" c) sections table db
            (← requireLoaded "planner graph" graph)
        | .formula => formulaTests sections table db
        | .badges => badgeTests sections table db
        | .worklistHistory => do worklistHistoryTest sections table db (← getSharedRuns)
        | .basketball => do basketballTest sections table db (← getSharedRuns)
        | .reference => referenceTests sections table db
        | .endingCard => endingCardTests sections table db
        | .kappeiSkipped => kappeiSkippedTest sections table db
        | .hidden => testHidden sections table db
        | .savedSchool => savedSchoolTest sections table db
        | .successor => successorTest sections table db
        | _ => pure ()
      -- Schedule heavier suites first to avoid tail stragglers while printing logs in fixed suite order.
      runSuitesParallel actions (scheduleCorpusSuites corpusSuites) 4

set_option compiler.extract_closed false in
def main (args : List String) : IO Unit :=
  match args with
  | "--test" :: rest => do
    let opts ← IO.ofExcept (parseTestOptions rest)
    runTests opts
  | ["diff",left,right] => diffReports left right
  | ["diagnose",kind,id] => withGuide fun sections table => diagnose kind id {} sections table
  | ["diagnose",kind,id,"--corpus",file] => withGuide fun sections table =>
    diagnose kind id {corpus := some file} sections table
  | ["query","--from",n] => withGuide (query [n])
  | ["query","--from",n,"--to",m] => withGuide (query [n,m])
  | _ => do
    let opts ← IO.ofExcept (parseOptions args)
    withGuide (verifyAll opts)
