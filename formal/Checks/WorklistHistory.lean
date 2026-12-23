import Clannad.Generated.Program
import Clannad.Verify.Explore
import Clannad.Verify.Worklist

namespace Clannad.Verify
open Generated Solver Lean

set_option compiler.extract_closed false in
/-- The same cafeteria and combo inputs reach both outcomes of the real
Koumura clear test. Extract both entries again from their checked histories. -/
def inventoryProfileTest (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus)
    (runs : Option (Array InputRun) := none) : IO Unit := do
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
      for k in [:2] do IO.println s!"64-hit G15={k}: {src} → {dests[k]!}, {steps[k]!} checked steps"
      return
  throw (IO.userError "no checked opposite 64-hit outcomes for the same tape")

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
    (db : Corpus) : IO Unit := do
  let p := program
  let c ← IO.ofExcept (catalog p sections table)
  let claims ← IO.ofExcept (persistentClaims p sections c)
  let tasks := workItems p sections c claims #[] {}
  let mut checkedKinds : Std.HashSet String := {}
  let mut checkedHits := 0
  for task in tasks do
    let kind := task.key.1
    unless ["badge","choiceRef","includesSkipped","persistentOutcome"].contains kind do continue
    let some checkFrom := task.acceptsFrom | continue
    let hits := task.indexed.map (· db) |>.getD #[]
    let limit := min hits.size 4
    for i in [:limit] do
      let hit := hits[i]!
      let some run := db.traces[hit.trace]? | continue
      let history := run.slice 0 hit.start
      let actions := run.slice hit.start hit.stop
      let some start := replayStart p run.names history true | continue
      let some target := replay p start.state actions | continue
      let fast := checkFrom run.names start actions target
      let slow := task.accepts ⟨run.names, history, actions, target⟩
      if fast != slow then
        throw (IO.userError s!"acceptsFrom mismatch on {kind}:{task.key.2} (trace={hit.trace}, start={hit.start}, stop={hit.stop}): fast={fast}, slow={slow}")
      checkedKinds := checkedKinds.insert kind
      checkedHits := checkedHits + 1
  for required in ["badge","choiceRef","includesSkipped","persistentOutcome"] do
    unless checkedKinds.contains required do
      throw (IO.userError s!"acceptsFromParityTest did not exercise any {required} hits")
  IO.println s!"Checked acceptsFrom parity across {checkedHits} corpus hits (badge, choiceRef, includesSkipped, persistentOutcome)."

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
  let relevant := Std.HashSet.ofList [Cursor.mk 1 0]
  unless findPrepared p graph ret #[goal] slices #[start] 100 accept relevant matches .found .. do
    throw (IO.userError "slice merged a relevant choice before its guard")

  let contexts := callGraph p graph
  unless (← searchEntry p graph contexts [goal] #[{}] #[] relevant false accept).isSome do
    throw (IO.userError "context search lost the earlier choice at a merged state")
  if (← searchEntry p graph contexts [goal] #[{}] #[] relevant true accept).isSome then
    throw (IO.userError "context search crossed an excluded menu")

  -- Force reverse completion without relying on worker timing.
  let firstWon ← IO.mkRef false
  let secondWon ← IO.mkRef false
  let runPlan := fun (i : Nat) (priority : PlanPriority) =>
    searchEntry p graph contexts [{goal with action := some (.choose i)}] #[{}] #[] relevant false
      (fun path _ => checkWitness p ⟨{},expand path.moves,path.state⟩) 100 {} (some priority)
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
  fukoMasterExitsTest sections table db
  traceStartTests
  sliceCacheTest
  multiHitReplayCacheTest
  acceptsFromParityTest sections table db
  slicedHistoryTest
  savedProfileTest
  bridgeRunTest
  inventoryProfileTest sections table db runs

end Clannad.Verify
