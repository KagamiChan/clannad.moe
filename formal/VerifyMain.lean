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
  let next ← IO.mkRef 0
  let results ← IO.mkRef (Array.mkArray suites.size (none : Option (String × Except IO.Error Unit)))
  let worker := do
    while true do
      let i ← next.modifyGet fun idx => (idx, idx + 1)
      if h : i < schedule.size then
        let slot := schedule[i]
        let res ← runSuiteIsolated suites[slot]!
        results.modify fun arr => arr.set! slot (some res)
      else
        break
  let workers ← (Array.range (min maxConcurrency schedule.size)).mapM fun _ =>
    IO.asTask (prio := .dedicated) worker
  for w in workers do
    IO.wait w >>= IO.ofExcept
  let entries ← results.get
  let mut firstError : Option IO.Error := none
  for entry in entries do
    if let some (out, res) := entry then
      unless out.isEmpty do IO.print out
      if firstError.isNone then
        if let .error e := res then firstError := some e
  (← IO.getStdout).flush
  if let some e := firstError then throw e

private def runTests (corpus : Option System.FilePath) : IO Unit :=
  withGuide fun sections table => do
    let graph ← Planner.load
    criteriaTests sections table
    conditionRetirementTest
    diagnosticsTest
    let c ← IO.ofExcept (catalog Generated.program sections table)
    tomoyoCatTest Generated.program c
    let db ← guideRegressionCorpus sections table corpus
    let sharedRunsTask ← IO.asTask (IO.lazyPure fun _ =>
      (inputRuns Generated.program (tags Generated.program #[] c) db.traces).runs)
    let suites : Array (IO Unit) := #[
      auditTests sections table db corpus,
      historyTest sections table db,
      promptTests table db,
      plannerTests c sections table db graph,
      formulaTests sections table db,
      badgeTests sections table db,
      do worklistHistoryTest sections table db (some (← IO.wait sharedRunsTask >>= IO.ofExcept)),
      do basketballTest sections table db (some (← IO.wait sharedRunsTask >>= IO.ofExcept)),
      referenceTests sections table db,
      endingCardTests sections table db,
      kappeiSkippedTest sections table db,
      testHidden sections table db,
      savedSchoolTest sections table db,
      successorTest sections table db
    ]
    -- Schedule heavier suites first to avoid tail stragglers while printing logs in fixed suite order.
    let schedule : Array Nat := #[3, 0, 7, 6, 12, 13, 11, 8, 1, 4, 5, 2, 9, 10]
    runSuitesParallel suites schedule 4

set_option compiler.extract_closed false in
def main (args : List String) : IO Unit :=
  match args with
  | ["--test"] => runTests none
  | ["--test","--corpus",file] => runTests (some (System.FilePath.mk file))
  | ["diff",left,right] => diffReports left right
  | ["diagnose",kind,id] => withGuide fun sections table => diagnose kind id {} sections table
  | ["diagnose",kind,id,"--corpus",file] => withGuide fun sections table =>
    diagnose kind id {corpus := some file} sections table
  | ["query","--from",n] => withGuide (query [n])
  | ["query","--from",n,"--to",m] => withGuide (query [n,m])
  | _ => do
    let opts ← IO.ofExcept (parseOptions args)
    withGuide (verifyAll opts)
