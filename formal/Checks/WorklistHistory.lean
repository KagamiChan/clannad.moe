import Clannad.Generated.Program
import Clannad.Verify.Explore
import Clannad.Verify.Worklist
import Checks.Parallel

namespace Clannad.Verify
open Generated Solver Lean

set_option compiler.extract_closed false in
private def inventoryProfileTestLogs (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (runs : Option (Array InputRun) := none) : IO (Array String) := do
  let p := program
  let catalog ← IO.ofExcept (catalog p sections table)
  let ch := (sections.find? (·.sectionId == "tomoyo")).get!
  let idx := tags p #[ch] catalog
  let some clear := db.titles.find? (fun path => path.state.regs.read ⟨.g,15⟩ == 1)
    | throw (IO.userError "no reachable G15 title in the certified segments")
  let lunch ← IO.ofExcept (atLine p 2426 155)
  let graph := buildGraph p ((idx.sites.toList.map fun (pc,_) => Observation.mk pc none none none 0).toArray)
  -- Both partial runs end immediately after the same new-game entry. Their
  -- empty input tapes coincide. Their reachable title prefixes must survive.
  let mut sample : Corpus := {}
  for title in [({} : Path),clear] do
    let some start := title.step p (.enter 0) | throw (IO.userError "new game unavailable")
    sample ← IO.ofExcept (sample.add p idx start)
  let entries := (inputRuns p idx sample.traces).runs.filter (·.tape.isEmpty)
  unless entries.size == 2 do throw (IO.userError "profile extraction lost a reachable title inventory")
  let src := "tomoyo_0800"
  let dests := #["tomoyo_0820","tomoyo_0810"]
  let corpusRuns := runs.getD (inputRuns p idx db.traces).runs
  for run in corpusRuns do
    if !run.tape.contains lunch then continue
    let tape := run.tape.insert lunch #[.choose 1]
    let mut steps := #[0,0]
    for entry in entries do
      let k := if entry.start.path.state.regs.read ⟨.g,15⟩ == 1 then 1 else 0
      let (stop,_,_) := scanInputs p graph idx {entry with tape} {} false
      let db ← IO.ofExcept (({} : Corpus).add p idx stop.path)
      let .ok (cert,_) := edgeFromTrace p catalog ch db src dests[k]! | break
      steps := steps.set! k (cert.history.length+cert.actions.length)
    if steps.all (· > 0) then
      let mut logs : Array String := #[]
      for k in [:2] do
        logs := logs.push s!"64-hit G15={k}: {src} → {dests[k]!}, {steps[k]!} checked steps"
      return logs
  throw (IO.userError "no checked opposite 64-hit outcomes for the same tape")

/-- The same cafeteria and combo inputs reach both outcomes of the real
Koumura clear test. Extract both entries again from their checked histories. -/
def inventoryProfileTest (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (runs : Option (Array InputRun) := none) : IO Unit := do
  for line in ← inventoryProfileTestLogs sections table db runs do
    IO.println line

private def traceStartTests : IO Unit := do
  let code := Code.branch 5 (.narration 5 0 0) (.flat #[
    ⟨6,.menu ⟨.f,1⟩ #[⟨7,none⟩,⟨8,none⟩]⟩,⟨9,.returnmenu⟩])
  let p : Program := ⟨[Scene.mk 444 #[] code],#[⟨1,444,.lit 1⟩],⟨.g,0⟩,#[],#[1]⟩
  let tape : Trace := ⟨.custom 0, #[(.enter 0,1),(.advance,5),(.choose 1,1),(.advance,1),
    (.enter 0,1),(.advance,2),(.interrupt,1),
    (.enter 0,1),(.advance,6),(.interrupt,1)]⟩
  let offsets := #[0,0,1,2,4,4,6,7,8,9,11,12,13,16,18,19,20]
  let starts := replayTraceStarts p tape offsets
  let snapshot := fun (x : EdgeStart) =>
    (x.state,x.choices.current,x.choices.saved,x.choices.loaded,x.entry,x.inputs)
  for offset in offsets do
    let history := tape.slice 0 offset
    let expected := replayStart p tape.names history true
    let actual := starts[offset]?
    unless actual.map snapshot == expected.map snapshot &&
      actual.map (·.state) == replay p {names := tape.names} history do
      throw (IO.userError s!"cached trace start differs from ordinary replay at offset {offset}")
  -- Resume inside a narration run with the same VM but different saved histories.
  let some base := starts[4]? | throw (IO.userError "missing mid-run snapshot")
  let rest : Trace := ⟨tape.names, #[(.advance,2),(.choose 1,1)]⟩
  let some expected := starts[7]? | throw (IO.userError "missing reference menu")
  for saved in [none, some [(base.state,0)]] do
    let seed := {base with choices := {base.choices with saved}}
    let some endPos := (replayTraceStarts p rest #[2,3] seed)[3]?
      | throw (IO.userError "resumed replay lost the menu")
    unless snapshot endPos == snapshot {expected with choices := {expected.choices with saved}} do
      throw (IO.userError "resumed interval confused saved histories or crossed a run boundary")
  let hasEntry := fun i => (starts[i]?.bind (·.entry)).isSome
  unless hasEntry 8 && !hasEntry 9 && hasEntry 11 && !hasEntry 12 do
    throw (IO.userError "common-ending entry did not reset on title entry or interrupt")
  -- The sixth advance of the final run hits a menu. No subsequent start is legal.
  unless starts.contains 18 && !starts.contains 19 && !starts.contains 20 do
    throw (IO.userError "cached trace starts crossed an invalid action")

/-- Shared backward-slice cache computes each unique `(targetNode, liveMask)`
at most once across plans and matches `prepareChecked` exactly. -/
private def sliceCacheTest : IO Unit := do
  let r : Slot := ⟨.f,0⟩
  let menu := Op.menu r #[⟨1,some 1⟩,⟨2,some 2⟩]
  let scene := Scene.mk 1 #[] (.flat #[⟨1,menu⟩,⟨2,.test (.bin .eq (.read r) (.lit 1)) 4⟩,
    ⟨3,.nar none⟩,⟨4,.returnmenu⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let g1 : Observation := ⟨⟨1,0⟩,some (.choose 0),none,none,0⟩
  let g2 : Observation := ⟨⟨1,1⟩,some .advance,some (.bin .eq (.read r) (.lit 1),true),none,0⟩
  let g3 : Observation := ⟨⟨1,3⟩,some .advance,none,none,0⟩
  let missing : Observation := ⟨⟨99,0⟩,some .advance,none,none,0⟩
  let graph := buildGraph p #[g1,g2,g3]
  let ret := graph.returnDistances
  let plans : Array (Array Observation) := #[#[g1,g2], #[g1,g2], #[g2], #[g1,g3], #[missing]]
  let cache ← populateSliceCache graph ret {} plans
  -- Unique keys: (g2, mask_g2), (g1, live_from_g2), (g3, 0), (g1, live_from_g3).
  unless cache.size <= 4 && cache.size >= 3 do
    throw (IO.userError s!"unexpected unique slice cache size {cache.size}")
  for goals in plans do
    let (expected, expReason) := prepareChecked graph ret goals
    let (actual, actReason, _) := prepareCheckedCached graph ret cache goals
    unless actReason == expReason && actual.size == expected.size do
      throw (IO.userError "prepareCheckedCached disagreed with prepareChecked on status or length")
    for (a, e) in actual.zip expected do
      unless a.distance == e.distance && a.live == e.live && a.considers == e.considers do
        throw (IO.userError "prepareCheckedCached disagreed with prepareChecked on slice arrays")

/-- Multi-hit prefix caching preserves hit order, `SearchDiag` counters, and
incremental `ReplayMemo` invalidation when early candidates are rejected. -/
private def multiHitReplayCacheTest : IO Unit := do
  let menu := Op.menu ⟨.f,0⟩ #[⟨1,none⟩,⟨2,none⟩]
  let scene := Scene.mk 1 #[] (.flat #[⟨1,menu⟩,⟨2,.returnmenu⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let t0 : Trace := ⟨.steamDefault, #[(.enter 0,1),(.choose 0,1),(.advance,1)]⟩
  let t1 : Trace := ⟨.steamDefault, #[(.enter 0,1),(.choose 1,1),(.advance,1)]⟩
  let db0 ← Corpus.indexTapes p {} #[t0, t0]
  let db1 ← IO.ofExcept (db0.indexTrace p {} t1)
  let hitsFor := fun (db : Corpus) => (Array.range db.traces.size).map fun i => Hit.mk 1 2 i
  let task : Verify.Task := {
    key := ("badge","multi-hit")
    plans := []
    covered := fun _ => false
    accepts := fun cert => cert.actions == [.choose 1]
    acceptsFrom := some fun _ _ actions _ => actions == [.choose 1]
    indexed := some hitsFor }
  let replay ← newProofReplay p #[task]
  let (proved0, diags0) ← replay db0
  let d0 := diags0[("badge","multi-hit")]?.getD {}
  unless !proved0.contains task.key && d0.indexedHitsTried == 2 && d0.checkerRejections == 2 do
    throw (IO.userError s!"unexpected miss diagnostics: tried={d0.indexedHitsTried}, rej={d0.checkerRejections}")
  let (proved1, diags1) ← replay db1
  let d1 := diags1[("badge","multi-hit")]?.getD {}
  unless proved1[task.key]?.map (·.trace) == some 2 && d1.indexedHitsTried == 3 && d1.checkerRejections == 2 do
    throw (IO.userError s!"unexpected incremental hit diagnostics: tried={d1.indexedHitsTried}, rej={d1.checkerRejections}")

/-- Every `badge`, non-saved `choiceRef`, `includesSkipped`, and eligible
`persistentOutcome` task uses `acceptsFrom` and matches `task.accepts` on
corpus hits (both accepted and rejected candidates). -/
private def acceptsFromParityTest (sections : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) : IO String := do
  let p := program
  let c ← IO.ofExcept (catalog p sections table)
  let claims ← IO.ofExcept (persistentClaims p sections c)
  let tasks := workItems p sections c claims #[] {}
  let mut candidates : Array (Task × Hit) := #[]
  let mut offsetsByTrace : Std.HashMap Nat (Std.HashSet Nat) := {}
  for task in tasks do
    let kind := task.key.1
    unless ["badge","choiceRef","includesSkipped","persistentOutcome"].contains kind do continue
    if task.acceptsFrom.isNone then continue
    let hits := task.indexed.map (· db) |>.getD #[]
    let limit := min hits.size 4
    for i in [:limit] do
      let hit := hits[i]!
      if db.traces[hit.trace]?.isSome then
        candidates := candidates.push (task, hit)
        let existing := offsetsByTrace[hit.trace]?.getD {}
        offsetsByTrace := offsetsByTrace.insert hit.trace (existing.insert hit.start)
  let traceEntries := offsetsByTrace.toArray
  let traceStarts ← runIndexed traceEntries.size (Array.range traceEntries.size) 4 fun i => do
    let (traceIdx, offsetSet) := traceEntries[i]!
    let run := db.traces[traceIdx]!
    let offsets := offsetSet.toArray.qsort (· < ·)
    pure (traceIdx, replayTraceStarts p run offsets)
  let mut startsByTrace : Array (Std.HashMap Nat EdgeStart) := Array.mkArray db.traces.size {}
  for (traceIdx, starts) in traceStarts do
    startsByTrace := startsByTrace.set! traceIdx starts
  let results ← runIndexed candidates.size (Array.range candidates.size) 4 fun i => do
    let some (task, hit) := candidates[i]? | return none
    let some checkFrom := task.acceptsFrom | return none
    let some run := db.traces[hit.trace]? | return none
    let some start := (startsByTrace[hit.trace]?).bind (·[hit.start]?) | return none
    let actions := run.slice hit.start hit.stop
    let some target := replay p start.state actions | return none
    let history := run.slice 0 hit.start
    let fast := checkFrom run.names start actions target
    let slow := task.accepts ⟨run.names, history, actions, target⟩
    if fast != slow then
      let kind := task.key.1
      throw (IO.userError s!"acceptsFrom mismatch on {kind}:{task.key.2} (trace={hit.trace}, start={hit.start}, stop={hit.stop}): fast={fast}, slow={slow}")
    return some task.key.1
  let mut checkedKinds : Std.HashSet String := {}
  let mut checkedHits := 0
  for item in results do
    if let some kind := item then
      checkedKinds := checkedKinds.insert kind
      checkedHits := checkedHits + 1
  for required in ["badge","choiceRef","includesSkipped","persistentOutcome"] do
    unless checkedKinds.contains required do
      throw (IO.userError s!"acceptsFromParityTest did not exercise any {required} hits")
  return s!"Checked acceptsFrom parity across {checkedHits} corpus hits (badge, choiceRef, includesSkipped, persistentOutcome)."

set_option compiler.extract_closed false in
private def entryCoverageTest : IO Unit := do
  let menu := Op.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩,⟨3,some 3⟩]
  let scene := Scene.mk 1 #[] (.flat #[⟨1,menu⟩,⟨2,.returnmenu⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let goal := fun i => (⟨⟨1,0⟩,some (.choose i),none,none,0⟩ : Observation)
  let graph := buildGraph p #[goal 0,goal 1,goal 2]
  let hits := fun (db : Corpus) => (Array.range db.traces.size).map fun t => (⟨1,2,t⟩ : Hit)
  let group := fun id i =>
    let accepts := fun (cert : Certificate) => cert.actions == [.choose i]
    ({ key := ("optionGroup",id), plans := [[goal i]], accepts, indexed := some hits
       covered := fun db => (hits db).any fun hit => (extract db p hit).toOption.any accepts } : Task)
  let some path := (({} : Path).step p (.enter 0)).bind (·.step p (.choose 0))
    | throw (IO.userError "missing initial choice")
  let seed ← IO.ofExcept (({} : Corpus).add p {} path)
  -- A sibling's proof cannot suppress choice 1. Its new hit is insufficient
  -- for choice 2, whose two independent searches must add just one tape.
  let fallback := {group "base" 0 with key := ("persistentOutcome","base"), indexed := some fun _ => #[]}
  let tasks := #[fallback, group "shared" 0, group "shared" 1, group "left" 2, group "right" 2]
  let proved ← replayProofs p tasks seed
  let missing := Std.HashSet.ofList (tasks.toList.map (·.reportKey))
  let (result, _) ← discoverEntriesCached p graph (callGraph p graph) tasks {} seed missing .title {} (some proved)
  unless result.traces.size == 3 && tasks.all (·.covered result) do
    throw (IO.userError "entry replay lost a sibling, ignored fallback coverage or duplicated a fresh hit")

set_option compiler.extract_closed false in
/-- Both source histories reach exactly the same menu state. Searching that
state from the first history cannot discharge a claim about the other one. -/
private def slicedHistoryTest : IO Unit := do
  let r : Slot := ⟨.f,0⟩
  let menu := Op.menu r #[⟨1,some 1⟩,⟨2,some 2⟩]
  let scene := Scene.mk 1 #[] (.flat #[⟨1,menu⟩,⟨2,.set r (.lit 0)⟩,⟨3,menu⟩,⟨4,.returnmenu⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let some start := ({} : Path).step p (.enter 0) | throw (IO.userError "missing entry")
  let arm := fun i => (start.step p (.choose i)).bind (·.step p .advance)
  let some a := arm 0 | throw (IO.userError "missing first history")
  let some b := arm 1 | throw (IO.userError "missing second history")
  unless a.state == b.state do throw (IO.userError "histories did not converge")
  let goal : Observation := ⟨⟨1,2⟩,some (.choose 0),none,none,0⟩
  let exclusions := #[#[{goal with cursor := ⟨1,0⟩}], #[goal]]
  let visits := fun i j => ({current := [(a.state,j),(start.state,i)]} : Choices)
  unless allowsHistory exclusions (visits 1 1) &&
      !allowsHistory exclusions (visits 0 1) && !allowsHistory exclusions (visits 1 0) do
    throw (IO.userError "a later menu masked an independently excluded earlier option")
  let graph := buildGraph p #[goal]
  let ret := graph.returnDistances
  let slices := prepare graph ret #[goal]
  let accept := fun (path : Path) (_ : Nat) =>
    expand path.moves == [.enter 0,.choose 1,.advance,.choose 0] &&
      checkWitness p ⟨{},expand path.moves,path.state⟩
  for order in [#[a,b],#[b,a]] do
    let starts := predecessorSeeds graph ret slices[0]! goal
      (({} : Std.HashMap Cursor (Array Path)).insert goal.cursor order) #[] id
    unless starts.size == 2 do throw (IO.userError "lost a converged search prefix")
    unless findPrepared p graph ret #[goal] slices starts 100 accept matches .found .. do
      throw (IO.userError "candidate rejection masked another reachable history")
  let mut prefixes : Std.HashMap (NameMode × Moves) (Option EdgeStart) := {}
  let mut roots : Array Checkpoint := #[]
  for path in #[a,b] do
    let some edge := replayStart p path.state.names (expand path.moves) true
      | throw (IO.userError "unreachable checkpoint")
    prefixes := Std.HashMap.insert prefixes (path.state.names, path.moves) (some edge)
    roots := roots.push ⟨path, {}, ⟨3,4,roots.size⟩, []⟩
  let task : Task := {
    key := ("choiceRef", "converged")
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun cert => cert.history == expand b.moves && cert.actions == [.choose 0]
    acceptsFrom := some fun _ edge actions _ =>
      edge.inputs == [(⟨1,0⟩,.choose 1)] && actions == [.choose 0] }
  let (_, hit, diag) := solvePending p graph ret {task} (({} : Std.HashMap _ _).insert goal.cursor roots)
    #[] {} prefixes
  unless hit.map (·.1.moves) == some (push b.moves (.choose 0)) && diag.checkerRejections > 0 do
    throw (IO.userError "cached rejection hid the later witness with identical registers")
  let skip := {task with
    forbiddenMenus := [⟨1,0⟩]
    acceptsFrom := none
    accepts := fun cert => cert.actions == [.choose 0]}
  let blocked := {roots[0]! with memory := {current := [(start.state,0)]}}
  let points := ({} : Std.HashMap _ _).insert goal.cursor #[blocked, roots[1]!]
  let (_, surviving, _) := solvePending p graph ret {task := skip} points #[]
  unless surviving.map (·.1.moves) == some (push b.moves (.choose 0)) do
    throw (IO.userError "partial checkpoint memory was confused with a recorded forbidden visit")
  let relevant := Std.HashSet.ofList [Cursor.mk 1 0]
  unless findPrepared p graph ret #[goal] slices #[start] 100 accept relevant matches .found .. do
    throw (IO.userError "slice merged a relevant choice before its guard")

  let contexts := callGraph p graph
  let fresh := fun skip => newEntrySearch p graph contexts [goal] #[{}] #[] relevant skip accept
  unless (← (← fresh false) 100).isSome do
    throw (IO.userError "context search lost the earlier choice at a merged state")
  if (← (← fresh true) 100).isSome then
    throw (IO.userError "context search crossed an excluded menu")

  -- Stop after each expansion, including a direct successor outside the
  -- heap and the first rejected history. The limit is cumulative.
  let resume ← fresh false
  let mut found := false
  for budget in [1:7] do
    let expected ← (← fresh false) budget
    let actual ← resume budget
    unless expected.map (·.moves) == actual.map (·.moves) do
      throw (IO.userError s!"resumed search changed the witness at budget {budget}")
    if actual.isSome then
      found := true
      break
    if (← resume budget).isSome then
      throw (IO.userError "repeating a search limit granted extra fuel")
  unless found && (← resume 100).isNone do
    throw (IO.userError "resumed search lost or repeated its winning history")

  -- Force reverse completion without relying on worker timing.
  let firstWon ← IO.mkRef false
  let secondWon ← IO.mkRef false
  let runPlan := fun (i : Nat) (priority : PlanPriority) => do
    let search ← newEntrySearch p graph contexts [{goal with action := some (.choose i)}] #[{}] #[] relevant false
      (fun path _ => checkWitness p ⟨{},expand path.moves,path.state⟩) {} (some priority)
    search 100
  let runLater := fun flag => runPlan 1 ⟨#[firstWon],flag⟩
  let later ← IO.asTask (runLater secondWon)
  unless (← IO.wait later >>= IO.ofExcept).isSome && (← secondWon.get) && !(← firstWon.get) do
    throw (IO.userError "later sibling failed to publish its witness")
  let earlier ← IO.asTask (runPlan 0 ⟨#[],firstWon⟩)
  let winners ← awaitEntryWave #[none] #[(0,earlier),(0,later)]
  let some winner := winners[0]! | throw (IO.userError "missing wave winner")
  unless (← firstWon.get) && (← secondWon.get) && (expand winner.moves).getLast? == some (.choose 0) do
    throw (IO.userError "later sibling displaced the first plan's witness")
  let cancelledWon ← IO.mkRef false
  if (← runLater cancelledWon).isSome || (← cancelledWon.get) then
    throw (IO.userError "earlier winner failed to cancel the later sibling")

  let flag : Slot := ⟨.g,1⟩
  let first := Scene.mk 1 #[] (.flat #[⟨1,.set flag (.lit 1)⟩,⟨2,.nar none⟩,
    ⟨3,.set flag (.lit 0)⟩,⟨4,.returnmenu⟩])
  let second := Scene.mk 2 #[] (.flat #[⟨5,.returnmenu⟩])
  let p := Program.mk [first,second] #[⟨1,1,.lit 1⟩,⟨2,2,.read flag⟩] ⟨.g,0⟩ #[] #[]
  let goal : Observation := ⟨⟨2,0⟩,some .advance,none,none,0⟩
  let graph := buildGraph p #[goal]
  let ret := graph.returnDistances
  let accept := fun (path : Path) (cut : Nat) =>
    let moves := expand path.moves
    checkCertificate p [goal] ⟨.steamDefault,moves.take cut,moves.drop cut,path.state⟩
  let .found path _ := findPrepared p graph ret #[goal] (prepare graph ret #[goal]) #[{}] 100 accept
    | throw (IO.userError "second entry unreachable through the legal narration interrupt")
  unless findPrepared p graph ret #[goal] (prepare graph ret #[goal]) #[{}] 1 accept matches .limit .. do
    throw (IO.userError "unfinished title frontier reported exhaustion")
  unless expand path.moves == [.enter 0,.advance,.interrupt,.enter 1,.advance] do
    throw (IO.userError "unexpected second-entry replay")

/-- Both calls of seen1004 return through the same instruction. Replay their
scoped exits in the ordinary chapter graph, then exchange the successors. -/
private def fukoMasterExitsTest (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus) : IO Unit := do
  let c ← IO.ofExcept (catalog program sections table)
  let ch := c.chapters["public/apr-24"]!
  let arms := [("apr24_0740","apr24_0750","apr24_0820"),
    ("apr24_0810","apr24_0820","apr24_0750")]
  for (arm,dst,wrong) in arms do
    let some e := ch.edges.find? (fun edge => edge.fromId == arm && edge.to == dst)
      | throw (IO.userError s!"missing Fuko Master exit {arm} → {dst}")
    discard <| IO.ofExcept (edgeFromTrace program c ch db arm dst)
    let changed := {ch with edges := ch.edges.map fun edge =>
      if edge.id == e.id then {edge with to := wrong} else edge}
    let rows := graphFindings program c changed db {}
    unless rows.any (fun r => r.kind == "edge" && r.id == ch.sectionId ++ "/" ++ e.id &&
        r.status != "PASS") && rows.any (fun r => r.kind == "missingSuccessor" &&
        r.id == arm ++ " → " ++ dst && r.status == "ERROR") do
      throw (IO.userError s!"miswired Fuko Master exit {arm} → {wrong} passed")

def worklistHistoryTest (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (runs : Option (Array InputRun) := none) : IO Unit := do
  let fukoTask ← IO.asTask (fukoMasterExitsTest sections table db)
  let parityTask ← IO.asTask (acceptsFromParityTest sections table db)
  let inventoryTask ← IO.asTask (inventoryProfileTestLogs sections table db runs)
  let unitRes ← (do
    sliceCacheTest
    multiHitReplayCacheTest
    entryCoverageTest
    savedProfileTest
    bridgeRunTest
  ).toBaseIO
  let fukoRes ← IO.wait fukoTask
  let parityRes ← IO.wait parityTask
  let inventoryRes ← IO.wait inventoryTask
  IO.ofExcept fukoRes
  let parityLog ← IO.ofExcept parityRes
  IO.ofExcept unitRes
  let inventoryLogs ← IO.ofExcept inventoryRes
  IO.println parityLog
  for line in inventoryLogs do
    IO.println line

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
  let owner : Pending := {task, owned := some #[{}, {}]}
  let (entry1, found1, diag1) := solvePending p graph ret owner points #[title]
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

/-- The same return site is active at every recursive level. A second
caller below it must regain control after all recursive returns. -/
private def checkReturnPorts : IO Unit := do
  let counter : Slot := ⟨.f,0⟩
  let root := Scene.mk 1 #[] (.flat #[
    ⟨1,.set counter (.lit 40)⟩, ⟨2,.call 2 0⟩, ⟨3,.returnmenu⟩])
  let helper := Scene.mk 2 #[] (.flat #[
    ⟨1,.test (.read counter) 3⟩, ⟨2,.set counter (.bin .sub (.read counter) (.lit 1))⟩,
    ⟨3,.call 2 0⟩, ⟨4,.ret⟩])
  let p := Program.mk [root,helper] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let goal : Observation := ⟨⟨1,2⟩,some .advance,none,none,0⟩
  let g := buildGraph p #[goal]
  let cg := callGraph p g
  unless cg.keys.size < 20 do throw (IO.userError "recursive activations were unrolled")
  let search ← newEntrySearch p g cg [goal] #[{}] #[] {} false fun path _ =>
    checkWitness p ⟨{},expand path.moves,path.state⟩
  let some result ← search 200 | throw (IO.userError "lost the outer continuation")
  unless result.moves == [(.advance, 165), (.enter 0, 1)] do
    throw (IO.userError "a recursive return took a different caller's continuation")

private def checkSuffixClasses : IO Unit := do
  let guardSlot : Slot := ⟨.g,1⟩
  let untouched : Slot := ⟨.g,2⟩
  let erased : Slot := ⟨.g,3⟩
  let scene := Scene.mk 1 #[] (.flat #[
    ⟨1,.test (.read guardSlot) 3⟩, ⟨2,.set erased (.lit 0)⟩,
    ⟨3,.set ⟨.f,0⟩ (.lit 4)⟩, ⟨4,.returnmenu⟩])
  let unrelated := Scene.mk 2 #[] (.flat #[⟨5,.returnmenu⟩])
  let p := Program.mk [scene,unrelated] #[⟨1,1,.lit 1⟩,⟨2,2,.read untouched⟩] ⟨.g,0⟩ #[] #[]
  let goal : Observation := ⟨⟨1,2⟩,some .advance,none,none,0⟩
  let g := buildGraph p #[goal]
  let ret := g.returnDistances
  let slices := prepare g ret #[goal]
  let collect := collectByClass p g ret #[goal] slices {}
  let start : State := {regs := [(erased,5)]}
  let (miss, cache) := collect start 10 {}
  let enabled := {start with regs := (guardSlot,1) :: start.regs}
  let (hit, cache) := collect enabled 10 cache
  unless miss.completions.isEmpty && hit.completions.size == 1 do
    throw (IO.userError "a cached miss masked a guard-changing input")
  let changed := {enabled with regs := (untouched,7) :: enabled.regs}
  let (shared, next) := collect changed 9 cache
  let count := fun (cs : SuffixClasses) => cs.fold (fun n _ cases => n + cases.size) 0
  unless count next == count cache && shared.completions.size == 1 do
    throw (IO.userError "an untouched register split the suffix class")
  -- A deterministic stretch can run out of pops with no branch expansions.
  let long := Scene.mk 3 #[] (.flat ((Array.mkArray 70 ⟨1,.syscom true⟩).push ⟨2,.returnmenu⟩))
  let program := Program.mk [long] #[⟨1,3,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let last := {goal with cursor := ⟨3,69⟩}
  let graph := buildGraph program #[last]
  let back := graph.returnDistances
  let query := collectByClass program graph back #[last] (prepare graph back #[last]) {} {}
  let (full, seen) := query 2 {}
  let (short, _) := query 0 seen
  unless full.exhausted && full.completions.size == 1 && short.hitPoppedLimit && short.completions.isEmpty do
    throw (IO.userError "a cached suffix crossed the smaller pop limit")
  let comp := shared.completions[0]!
  unless replay p changed (expand comp.moves) == some comp.endState &&
      comp.endState.regs == [(⟨.f,0⟩,4),(untouched,7),(guardSlot,1)] do
    throw (IO.userError "rebasing lost an input row or restored a cleared register")

/-- Cross-task suffix sharing via `SharedSuffixCache`: two `titleStateOnly` tasks
with identical `(goals, historySites)` share one precomputed `SuffixSearchReport`,
evaluate their distinct checkers accurately with `graftMoves`, and retire the state. -/
def checkSharedSuffixCacheAcrossTasks : IO Unit := do
  traceStartTests
  slicedHistoryTest
  checkReturnPorts
  checkSuffixClasses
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
  let cacheKey : SharedSuffixKey := ⟨goals, ⟨[],[]⟩, key⟩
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
  let blocked := {taskAccept with forbiddenMenus := [goal.cursor]}
  let (_, leaked, _) :=
    solvePending p graph ret {task := blocked} {} #[title] {} {} sharedCache guardMask
  unless leaked.isNone do
    throw (IO.userError "an unrestricted suffix leaked into a menu absence search")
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
  -- The menu is dead for the next instruction. Only a plan tracking its
  -- history enumerates choice 1. Owners sharing that plan still run their
  -- own checkers, including a rejecting owner before an accepting one.
  let next : Observation := ⟨⟨1, 1⟩, some .advance, none, none, 0⟩
  let tracked : Task := {
    key := ("test", "tracked")
    plans := [[next]]
    covered := fun _ => false
    accepts := fun cert => cert.history == [.enter 0, .choose 1] && checkCertificate p [next] cert
    historySites := Std.HashSet.ofList [goal.cursor]
    titleStateOnly := true }
  let untracked := {tracked with key := ("test", "untracked"), historySites := {}}
  let rejected := {tracked with key := ("test", "rejected"), accepts := fun _ => false}
  let together ← discover p (buildGraph p #[next]) #[untracked, rejected, tracked] {} {titles := #[{}]}
  unless together.proved.contains tracked.key && !together.proved.contains rejected.key &&
      !together.proved.contains untracked.key do
    throw (IO.userError "suffix grouping lost history or shared a checker's verdict")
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
