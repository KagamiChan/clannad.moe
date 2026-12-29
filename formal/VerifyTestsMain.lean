import Checks.SafeTagSemantics
import Checks.TrueEndStrategy
import Checks.Basketball
import Checks.Planner
import Checks.Formula
import Checks.SkipCauses
import Checks.SkipCauseSufficiency
import Checks.SaveBindings
import Checks.SavePoints
import Checks.SchoolGraduation
import Checks.SaveCompleteness
import Checks.Badges
import Checks.RoutePartition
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

private def withGuide (run : Array Guide.Section → Guide.Menus → Guide.SkipCauses → Guide.SaveData → IO Unit) : IO Unit := do
  let (sections, table, skipCauses, saveData) ← loadGuide "../data"
  run sections table skipCauses saveData

private inductive TestScope where
  | all
  | corpusFree
  | corpusOnly
  deriving BEq, Repr

private structure TestOptions where
  corpus : Option System.FilePath := none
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
  | skipCauses
  | saveBindings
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
  | .tomoyoCat | .planner | .criteria => true
  | _ => false

private def TestSuite.needsPlanner : TestSuite → Bool
  | .planner => true
  | _ => false

private def TestSuite.priority : TestSuite → Nat
  | .planner => 0
  | .badges => 1
  | .audit => 2
  | .savedSchool => 3
  | .worklistHistory => 4
  | .auditCorpusFree => 5
  | .skipCauses => 6
  | .formula => 7
  | .basketball => 8
  | _ => 9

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
  .skipCauses,
  .saveBindings,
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

private def parseTestOptions (args : List String) : Except String TestOptions := do
  let rec parse (opts : TestOptions) : List String → Except String TestOptions
    | [] => do
      if opts.scope == .corpusFree && opts.corpus.isSome then
        throw "--corpus and --corpus-free are mutually exclusive"
      pure opts
    | "--corpus" :: file :: rest => do
      if opts.corpus.isSome then throw "choose one corpus file"
      parse { opts with corpus := some (System.FilePath.mk file) } rest
    | "--corpus-free" :: rest => do
      if opts.scope == .corpusOnly then
        throw "--corpus-free and --corpus-only are mutually exclusive"
      parse { opts with scope := .corpusFree } rest
    | "--corpus-only" :: rest => do
      if opts.scope == .corpusFree then
        throw "--corpus-free and --corpus-only are mutually exclusive"
      parse { opts with scope := .corpusOnly } rest
    | flag :: _ => throw s!"unknown or incomplete option {flag}"
  parse {} args

private def selectTestSuites (opts : TestOptions) : Array TestSuite :=
  match opts.scope with
  | .all => allTestSuites
  | .corpusFree => allTestSuites.filter (!·.needsCorpus)
  | .corpusOnly => allTestSuites.filter (·.needsCorpus)

private def scopeSelectionTests : IO Unit := do
  let corpusFree := selectTestSuites { scope := .corpusFree }
  let expectedCorpusFree : Array TestSuite :=
    #[.criteria, .conditionRetirement, .diagnostics, .tomoyoCat, .auditCorpusFree]
  unless corpusFree == expectedCorpusFree do
    throw (IO.userError s!"unexpected corpus-free suites: {repr corpusFree}")
  let corpusOnly := selectTestSuites { scope := .corpusOnly }
  unless corpusFree.size + corpusOnly.size == allTestSuites.size &&
      allTestSuites.all (fun s => corpusFree.contains s != corpusOnly.contains s) do
    throw (IO.userError "corpus-free and corpus-only scopes did not partition all test suites")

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
  withGuide fun sections table skipCauses saveData => do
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
        routePartitionTests
        safeTagTests table
        indexedWorkerTests
        plannerObservationTests
        saveGateTest
        savePointTests
        scopeSelectionTests
        nameEquivTests
        schoolGraduationTests
        saveCompletenessTests saveData
        kotomiScoreTests
        masterTests
        basketballTests Generated.program
        gamebookTests
        trueEndTests
        trueEndStrategyTests
        slotSceneTests (← requireLoaded "catalog" c) saveData
        criteriaTests sections table
        skipCauseSufficiencyTests (← requireLoaded "catalog" c) skipCauses
        skipBypassTests sections (← requireLoaded "catalog" c) skipCauses
      | .conditionRetirement => conditionRetirementTest
      | .diagnostics => diagnosticsTest
      | .tomoyoCat => tomoyoCatTest Generated.program (← requireLoaded "catalog" c)
      | .auditCorpusFree => auditCorpusFreeTests sections table
      | .audit => auditCorpusTests sections table (← requireLoaded "corpus" db) opts.corpus
      | .history => historyTest sections table (← requireLoaded "corpus" db)
      | .prompt => promptTests table (← requireLoaded "corpus" db)
      | .planner =>
        plannerTests (← requireLoaded "catalog" c) sections table
          (← requireLoaded "corpus" db) (← requireLoaded "planner graph" graph) saveData.bindings
      | .formula => formulaTests sections table (← requireLoaded "corpus" db)
      | .skipCauses => skipCausesTests sections table skipCauses (← requireLoaded "corpus" db)
      | .saveBindings => saveBindingsTests sections table saveData (← requireLoaded "corpus" db)
      | .badges => badgeTests sections table (← requireLoaded "corpus" db)
      | .worklistHistory => worklistHistoryTest sections table (← requireLoaded "corpus" db) (← runs)
      | .basketball => basketballTest sections table (← requireLoaded "corpus" db) (← runs)
      | .reference => referenceTests sections table (← requireLoaded "corpus" db)
      | .endingCard => endingCardTests sections table (← requireLoaded "corpus" db)
      | .kappeiSkipped => kappeiSkippedTest sections table (← requireLoaded "corpus" db)
      | .hidden => testHidden sections table (← requireLoaded "corpus" db)
      | .savedSchool => savedSchoolTest sections table (← requireLoaded "corpus" db)
      | .successor => successorTest sections table (← requireLoaded "corpus" db)

    -- Launch the longest suites first so planner overlaps with the other corpus suites.
    -- Logs retain the selected suite order.
    let schedule := (Array.range suites.size).qsort fun (i j : Nat) =>
      let pi := suites[i]!.priority
      let pj := suites[j]!.priority
      if pi != pj then Nat.blt pi pj else Nat.blt i j
    runSuitesParallel actions schedule

set_option compiler.extract_closed false in
def main (args : List String) : IO Unit := do
  let opts ← IO.ofExcept (parseTestOptions args)
  runTests opts
