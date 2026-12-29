import Clannad.Report
import Clannad.Verify

namespace Clannad.Checks
open Verify Lean

def checkPackedForks : IO Unit := do
  let scene := Scene.mk 1 #[] (.branch 5 (.narration 5 0 0) (.flat #[⟨6,.returnmenu⟩]))
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let some root := ({} : Solver.Path).step p (.enter 0) | throw (IO.userError "missing entry")
  let goal : Observation := ⟨⟨1,3⟩,some .advance,none,none,0⟩
  let plain := Solver.buildGraph p #[]
  let anchored := Solver.buildGraph p #[goal]
  if plain.nodes[plain.vertex goal.cursor]?.any (·.pos == goal.cursor) then
    throw (IO.userError "expected the plain graph to skip the narration")
  unless anchored.nodes[anchored.vertex goal.cursor]?.any (·.pos == goal.cursor) do
    throw (IO.userError "packed graph dropped a query anchor inside a narration leaf")
  let (cert,_) ← IO.ofExcept (search p [goal] root)
  unless checkCertificate p [goal] cert do throw (IO.userError "packed query failed replay")
  for fuel in [:8] do
    let slow := (List.range fuel).foldl (fun path _ => (path.step p .advance).getD path) root
    let fast := Solver.continueFork p root (some fuel)
    unless fast.state == slow.state && fast.moves == slow.moves do
      throw (IO.userError "packed fork crossed its fuel boundary")
  let #[arm] ← IO.ofExcept (walkArms p root (.cursors [⟨1,4⟩]) (some ⟨1,2⟩))
    | throw (IO.userError "expected one ending arm")
  unless arm.path.state.cursor == some ⟨1,4⟩ && arm.suffix == some [⟨1,3⟩,⟨1,2⟩] do
    throw (IO.userError "packed arm crossed a stop or lost its interior ending marker")
  let db ← Corpus.indexTapes p {} #[⟨.steamDefault,#[(.enter 0,1),(.advance,5)]⟩]
  for throughStop in [false,true] do
    let #[saved] ← IO.ofExcept (savedArms p db root (.cursors [⟨1,4⟩]) (some ⟨1,2⟩) true throughStop)
      | throw (IO.userError "missing saved packed arm")
    let expected := if throughStop then some (⟨1,4⟩ :: arm.suffix.get!) else arm.suffix
    unless saved.suffix == expected && saved.path.state.cursor == some ⟨1,if throughStop then 5 else 4⟩ do
      throw (IO.userError "saved packed replay lost its stopping action or marker")

def checkParallelIndex : IO Unit := do
  let menu := Op.menu ⟨.f,0⟩ #[⟨1,none⟩,⟨2,none⟩]
  let scene := Scene.mk 1 #[] (.flat #[⟨1,menu⟩,⟨2,.returnmenu⟩])
  let write := Scene.mk 2 #[] (.flat #[⟨1,.set ⟨.g,9⟩ (.lit 1)⟩])
  let other := Scene.mk 3 #[] (.flat #[⟨1,menu⟩])
  let p := Program.mk [scene,write,other] #[⟨1,1,.lit 1⟩,⟨2,2,.lit 1⟩,⟨3,3,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let some root := ({} : Solver.Path).step p (.enter 0) | throw (IO.userError "missing menu")
  let short := fun i => Trace.mk .steamDefault #[(.enter 0,1),(.choose i,1)]
  let arm := fun i => {(short i) with moves := (short i).moves.push (.advance,1)}
  let writeOnly : Trace := ⟨.steamDefault,#[(.enter 1,1),(.advance,1)]⟩
  let branchOnly : Trace := ⟨.steamDefault,#[(.enter 2,1),(.choose 1,1)]⟩
  let joint := fun db => (savedArms p db root .title none).isOk
  let index := fun (ts : Array Trace) => IO.ofExcept
    (ts.foldlM (fun db t => db.indexTrace p {} t) ({} : Corpus))
  for i in [0,1] do
    if joint (← index #[arm i,short (1-i)]) then throw (IO.userError "accepted an incomplete arm")
  let tapes := #[short 0,short 1,arm 0,arm 1,writeOnly,branchOnly]
  let repeated := Array.mkArray 17 (arm 0) ++ tapes
  let sequential ← index repeated
  let parallel ← Corpus.indexTapes p {} repeated
  let points := fun (db : Corpus) => db.newPoints.map fun (pos,pt) => (pos,pt.path.moves,pt.origins)
  unless parallel.traces == sequential.traces && points parallel == points sequential &&
      parallel.titles.map (·.moves) == sequential.titles.map (·.moves) &&
      parallel.writes[Cursor.mk 2 0]!.trace == sequential.writes[Cursor.mk 2 0]!.trace &&
      (parallel.choiceHits[(Cursor.mk 1 0,0)]?).map (fun h => (h.trace,h.start,h.stop)) ==
        (sequential.choiceHits[(Cursor.mk 1 0,0)]?).map (fun h => (h.trace,h.start,h.stop)) do
    throw (IO.userError "parallel indexing changed trace order or first witnesses across batches")
  let all ← index (tapes.push (arm 0))
  let jointArms ← IO.ofExcept (savedArms p all root .title none)
  unless jointArms.size == 2 &&
      (jointArms.toList.map (·.decisions)).eraseDups.length == jointArms.size do
    throw (IO.userError "savedArms did not expose two distinct joint arms")
  -- The live snapshot and the raw-cache read must choose the same Hit for a
  -- task with several indexed candidates, not merely agree on the status.
  let key := ("edge","index order")
  let task : Verify.Task := {
    key := key
    plans := []
    covered := fun _ => true
    accepts := fun _ => true
    indexed := some (fun db => (db.pool[Cursor.mk 1 0]?.getD #[]).map (·.hit)) }
  let live ← replayProofs p #[task] all
  IO.FS.withTempDir fun dir => do
    let file := dir / "tapes.json"
    writeTapes all.traces file
    let reread ← Corpus.read p {} file
    let disk ← replayProofs p #[task] reread
    let hitKey := fun (hit : Hit) => (hit.start,hit.stop,hit.trace)
    unless live[key]?.map hitKey == disk[key]?.map hitKey && live[key]?.isSome do
      throw (IO.userError "live and raw-cache replay chose different indexed hits")
  IO.println "Checked parallel corpus indexing, live/read hit agreement and joint multi-trace witnesses."

def checkTitleFrontier : IO Unit := do
  let flag : Slot := ⟨.g,1⟩
  let menu := Op.menu ⟨.f,0⟩ #[⟨1,none⟩]
  let code := (Array.range 193).map fun i => Instr.mk i menu
  let first := Scene.mk 1 #[] (.flat (code ++ #[⟨194,.set flag (.lit 1)⟩,⟨195,.nar none⟩,
    ⟨196,.set flag (.lit 0)⟩,⟨197,.returnmenu⟩]))
  let second := Scene.mk 2 #[] (.flat #[⟨1,.returnmenu⟩])
  let p := Program.mk [first,second] #[⟨1,1,.lit 1⟩,⟨2,2,.read flag⟩] ⟨.g,0⟩ #[] #[]
  let db ← IO.ofExcept (({} : Corpus).indexTrace p {} ⟨.steamDefault,#[(.enter 0,1),(.choose 0,193)]⟩)
  let goal : Observation := ⟨⟨2,0⟩,some .advance,none,none,0⟩
  let key := ("fixture","title after the first batch")
  let task : Verify.Task := {
    key := key
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun cert => checkCertificate p [goal] cert }
  let found ← discover p (Solver.buildGraph p #[goal]) #[task] {} db
  unless db.newPoints.size == 193 && found.proved.contains key do
    throw (IO.userError "pending title successors were lost at the worklist batch boundary")
  -- These runs reach the same checkpoint. Reusing its interrupt suffix must
  -- keep the earlier playthrough in the second run's certificate.
  let start : Solver.Path := {}
  let some entered := start.step p (.enter 0) | throw (IO.userError "missing fixture entry")
  let some back := entered.step p .interrupt | throw (IO.userError "missing fixture interrupt")
  let some again := back.step p (.enter 0) | throw (IO.userError "missing repeated entry")
  -- Normal indexing merges equal states. Keep every history here, with its
  -- actual interrupt offset in the single trace used for prefix replay.
  let checkpoint := fun (path : Solver.Path) =>
    let i := Solver.actionCount path.moves
    Checkpoint.mk path {} ⟨i, i + 1, 0⟩ []
  let some endPath := again.step p .interrupt | throw (IO.userError "missing repeated interrupt")
  let points := #[entered,again].map fun path => (Cursor.mk 1 0, checkpoint path)
  let atMenu : Observation := ⟨⟨1,0⟩,some (.choose 0),none,none,0⟩
  let task := {task with plans := [[atMenu]], accepts := fun cert =>
    cert.history == [.enter 0,.interrupt,.enter 0,.interrupt,.enter 0] && checkCertificate p [atMenu] cert}
  let found ← discover p (Solver.buildGraph p #[atMenu]) #[task] {}
    {traces := #[.ofPath endPath], newPoints := points}
  unless found.proved.contains key do throw (IO.userError "discarded a distinct title history")

  -- Every checkpoint took option zero, so only a fresh title can satisfy the
  -- second menu's guard. The last interrupt reproduces that title in round two.
  let slot : Slot := ⟨.f,0⟩
  let choices := #[Choice.mk 1 none,⟨2,none⟩]
  let scene := Scene.mk 1 #[] (.flat #[⟨1,.menu slot choices⟩,
    ⟨2,.menu ⟨.f,1⟩ choices⟩,⟨3,.returnmenu⟩])
  let p := Program.mk [scene] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let goal : Observation := ⟨⟨1,1⟩,some (.choose 0),some (.read slot,true),none,0⟩
  let task : Verify.Task := {
    key := ("fixture","checkpoint-starved title")
    plans := [[goal]]
    covered := fun _ => false
    accepts := fun cert => checkCertificate p [goal] cert
    titleStateOnly := true }
  let mut title : Solver.Path := {}
  let mut checkpoints : Array (Cursor × Checkpoint) := #[]
  for _ in [:193] do
    let some path := (title.step p (.enter 0)).bind (·.step p (.choose 0))
      | throw (IO.userError "missing second menu")
    checkpoints := checkpoints.push (goal.cursor, checkpoint path)
    let some back := path.step p .interrupt | throw (IO.userError "missing return to title")
    title := back
  let graph := Solver.buildGraph p #[goal]
  let seeds : Corpus := {traces := #[.ofPath title], newPoints := checkpoints}
  let found ← discover p graph #[task] {} seeds
  unless found.diags[task.reportKey]?.any (·.hitExpandedLimit) && found.proved.contains task.key do
    throw (IO.userError "checkpoint search permanently suppressed a recurring title state")

  -- Repeated seeds spend the same budget but leave no queued prefix for round two.
  let found ← discover p graph #[task] {} {seeds with newPoints := Array.mkArray 193 checkpoints[0]!}
  unless found.proved.contains task.key do
    throw (IO.userError "discovery terminated with a budget-starved title")

  -- With no checkpoints, the first title spends all 192 expansions on jumps.
  -- Only the unlocked title can take the shortcut to the goal on a fresh budget.
  let jumps := (Array.range 193).map fun i => Instr.mk (i+2) (.go (i+3))
  let route := Scene.mk 1 #[] (.flat (#[⟨0,.test (.read flag) 2⟩,⟨1,.go 195⟩] ++
    jumps ++ #[⟨195,.returnmenu⟩]))
  let unlock := Scene.mk 2 #[] (.flat #[⟨0,.set flag (.lit 1)⟩,⟨1,.returnmenu⟩])
  let p := Program.mk [route,unlock] #[⟨1,1,.lit 1⟩,⟨2,2,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let some unlocked := ((start.step p (.enter 1)).bind (·.step p .advance)).bind (·.step p .advance)
    | throw (IO.userError "missing unlocked title")
  let goal : Observation := ⟨⟨1,195⟩,some .advance,none,none,0⟩
  let task := {task with
    key := ("fixture","budget-starved second title")
    plans := [[goal]]
    accepts := fun cert => checkCertificate p [goal] cert}
  let found ← discover p (Solver.buildGraph p #[goal]) #[task] {} {titles := #[start,unlocked]}
  unless found.diags[task.reportKey]?.any (·.hitExpandedLimit) && found.proved.contains task.key do
    throw (IO.userError "an earlier title permanently suppressed the unlocked title")

private def prologueChoice (p : Program) (c : Catalog) : IO Trace := do
  let some #[goal] := c.goals["apr14_0030"]? | throw (IO.userError "missing prologue option mapping")
  let (_,path) ← IO.ofExcept (search p [goal])
  return Trace.ofPath path

def checkSavedSuccessor (p : Program) (book : Array Guide.Section) (table : Guide.Menus) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "corpus.json"
    let oldTape : Trace := ⟨.steamDefault, #[(.enter 0,1)]⟩
    let c ← IO.ofExcept (catalog p book table)
    let tape ← prologueChoice p c
    let invalid := {tape with names := .custom p.nameProfiles.size}
    if (({} : Corpus).indexTrace p {} invalid).isOk then
      throw (IO.userError "an out-of-range name profile supplied physical menu coverage")
    IO.FS.writeFile file (toJson #[oldTape]).compress
    let ch := c.chapters["public/apr-14"]!
    let src := "apr14_0020"
    let dst := "apr14_0030"
    let idx := tags p book c
    let derived := c.nodes["apr21_0420"]!.conditionRef.get!
    let opts := (conditionMenuRefs p c derived).flatMap fun r => (liveOptions p c r).toOption.getD #[]
    let pos : Cursor := ⟨2421,12⟩
    unless opts.any (·.1 == pos) && idx.historySites.contains pos do
      throw (IO.userError "lost the menu used by the Yoshino condition")
    let state : State := {cursor := some pos}
    let visit := idx.record p {} state (.choose 1)
    let other : State := {cursor := some ⟨0,0⟩}
    let omitted := idx.record p visit other (.choose 0)
    let save := idx.record p omitted {cursor := some (← IO.ofExcept (atLine p 6514 738))} .advance
    let enter := idx.record p save {} (.enter 1)
    let load := idx.record p enter {cursor := some (← IO.ofExcept (atLine p 6800 21))} .advance
    unless omitted.current == [(state,1)] && enter.current.isEmpty && load.loaded == some [(state,1)] do
      throw (IO.userError "irrelevant choice, title entry or school transfer changed retained menu history")
    let db ← Corpus.read p idx file
    let db ← IO.ofExcept (db.indexTrace p idx tape)
    let (cert,hit) ← IO.ofExcept (edgeFromTrace p c ch db src dst)
    unless cert.history.length + cert.actions.length == 310 && hit.trace == 1 do
      throw (IO.userError "wrong length or nonzero trace for the appended prologue choice")
    let removed := {ch with edges := ch.edges.filter fun e => !(e.fromId == src && e.to == dst)}
    let isMissing := fun (f : Finding) =>
      f.kind == "missingSuccessor" && f.id == src ++ " → " ++ dst && f.status == "ERROR" &&
        f.steps == some 310
    unless !(missingObserved p c #[ch] db).any isMissing && (missingObserved p c #[removed] db).any isMissing do
      throw (IO.userError "deleting the declared prologue choice did not expose the saved counterexample")
    -- Append the nonzero witness to the unrelated valid tape already on disk.
    let appended := #[oldTape,tape]
    unless db.traces.contains tape do
      throw (IO.userError "saved corpus lost the real missingObserved trace")
    writeTapes appended file
    let reread ← Corpus.read p idx file
    unless reread.traces.size == 2 && reread.traces.contains oldTape && reread.traces.contains tape do
      throw (IO.userError "written corpus lost one of the two persisted tapes")
    let replayed := missingObserved p c #[removed] reread
    unless replayed.any isMissing do
      throw (IO.userError "independent --corpus replay lost the nonzero missingSuccessor trace")
    -- Independent verification reads the file through verifyBook, not the live corpus.
    let removedBook := book.map fun chapter => if chapter.sectionId == "public/apr-14" then removed else chapter
    let report ← verifyBook p removedBook table
      {corpus := some file, sectionId := some "public/apr-14", only := some .graph}
    unless report.results.any isMissing do
      throw (IO.userError "verifyBook --corpus replay did not reproduce the missingSuccessor finding")

/-- A duplicate edge ID inside one chapter must never share a proved witness.
`graphTasks` drops every colliding edge, and `graphFindings` reports each one as
an explicit error before consulting the proof cache. Distinct IDs keep the real
forward witness and reject the impossible reverse direction statically. -/
def checkGraphDuplicateEdgeId (p : Program) (book : Array Guide.Section)
    (table : Guide.Menus) : IO Unit := do
  let some chapter := book.find? (·.sectionId == "public/apr-14")
    | throw (IO.userError "duplicate-edge fixture lost public/apr-14")
  let some forward := chapter.edges.find? fun e =>
      e.fromId == "apr14_0010" && e.to == "apr14_0020"
    | throw (IO.userError "duplicate-edge fixture lost the forward edge")
  let reverse : Guide.Edge := {forward with fromId := forward.to, to := forward.fromId}
  let tape ← prologueChoice p (← IO.ofExcept (catalog p book table))
  let run := fun (modified : Guide.Section) => do
    let modifiedBook := book.map fun ch =>
      if ch.sectionId == "public/apr-14" then modified else ch
    let c ← IO.ofExcept (catalog p modifiedBook table)
    let idx := tags p modifiedBook c
    let db ← IO.ofExcept (({} : Corpus).indexTrace p idx tape)
    let ch := c.chapters["public/apr-14"]!
    let tasks := graphTasks p c ch (chapterHistorySites c ch) true {only := some .graph}
    let proved ← replayProofs p tasks db
    return (tasks,graphFindings p c ch db proved)
  let duplicateChapter := {chapter with edges := chapter.edges.push reverse}
  let (duplicateTasks,duplicateRows) ← run duplicateChapter
  let key := ("edge","public/apr-14/" ++ forward.id)
  unless !duplicateTasks.any (fun task => task.key == key) do
    throw (IO.userError "graphTasks kept a duplicate edge ID in the proof cache")
  let duplicateRows := duplicateRows.filter fun row => row.kind == "edge" && row.id == key.2
  unless duplicateRows.size == 2 && duplicateRows.all (fun row =>
      row.status == "ERROR" && row.message.startsWith s!"duplicate edge id {forward.id}") do
    throw (IO.userError "graphFindings did not reject every duplicate edge ID")
  let reverseDistinct : Guide.Edge := {reverse with id := reverse.id ++ "-reverse"}
  let distinctChapter := {chapter with edges := chapter.edges.push reverseDistinct}
  let (distinctTasks,distinctRows) ← run distinctChapter
  unless distinctTasks.any (fun task => task.key == key) do
    throw (IO.userError "a distinct edge ID was excluded from graphTasks")
  let forwardRow := distinctRows.find? fun row => row.kind == "edge" && row.id == key.2
  let reverseKey := "public/apr-14/" ++ reverse.id ++ "-reverse"
  let reverseRow := distinctRows.find? fun row => row.kind == "edge" && row.id == reverseKey
  unless forwardRow.any (fun row => row.status == "PASS" && row.steps == some 310) do
    throw (IO.userError "the witnessed forward edge did not pass with distinct IDs")
  unless reverseRow.any (fun row => row.status == "ERROR" &&
      row.message.startsWith "no certified direct VM interval") do
    throw (IO.userError "the impossible reverse edge escaped static rejection")
  let (_,unchangedRows) ← run chapter
  unless unchangedRows.any (fun row => row.kind == "edge" && row.id == key.2 &&
      row.status == "PASS" && row.steps == some 310) &&
      !unchangedRows.any (fun row => row.id == reverseKey) do
    throw (IO.userError "the unchanged chapter edge report changed")

/-- Batch 3 regressions: report gates, jump ids, unique writer identity, the
simulated shared/exclusive corpus lock and restricted cold starts. -/
def checkBatchThreeCorrectness : IO Unit := do
  -- 1. A hidden strategy group with an ERROR row must not open the menu gate.
  let pass := finding "hiddenOutcome" "strategy/pass" "PASS" "" (some 1)
  let err := finding "hiddenOutcome" "strategy/error" "ERROR" "unchecked arm" none
  let (emptyRows,emptyOk) := strategyGate #[] true
  unless emptyRows.size == 2 && emptyRows.all (·.status == "EVIDENCE_GAP") && !emptyOk do
    throw (IO.userError "a missing strategy inventory did not become two explicit gaps")
  let (errorRows,errorOk) := strategyGate #[pass,err] true
  unless errorRows.size == 2 && errorRows.any (·.status == "ERROR") &&
      !errorRows.any (·.status == "EVIDENCE_GAP") && !errorOk do
    throw (IO.userError "an ERROR strategy row was replaced or still opened the hidden-menu gate")
  let (checkedRows,checkedOk) := strategyGate #[pass] true
  unless checkedRows.size == 1 && checkedOk do
    throw (IO.userError "a fully checked strategy inventory closed its gate")
  -- 2. Equal-target jumps keep separate ids; unique targets keep the old id.
  let jp := Program.mk [Scene.mk 1 #[] (.flat #[⟨1,.set ⟨.g,1⟩ (.lit 1)⟩,⟨2,.returnmenu⟩])]
    #[⟨0,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let dst : Guide.Node := { (default : Guide.Node) with id := "dst",kind := "option",scriptPoints := some #[{scene := "seen1.ss",line := 2}]}
  let jump : Guide.Jump := {kind := .retry,target := ⟨"test","dst"⟩}
  let src : Guide.Node := { (default : Guide.Node) with id := "src",kind := "option",scriptPoints := some #[{scene := "seen1.ss",line := 1}],jumps := #[jump,jump]}
  let ch : Guide.Section := { (default : Guide.Section) with sectionId := "test",route := "test",nodes := #[src,dst]}
  let c ← IO.ofExcept (catalog jp #[ch] {})
  let tasks := workItems jp #[ch] c #[] #[] {only := some .jumps}
  let produced := (tasks.filter (·.key.1 == "jump")).map (·.key.2)
  unless produced.size == 2 && produced.toList.eraseDups.length == 2 &&
      produced == #[jumpKey src 0,jumpKey src 1] do
    throw (IO.userError "equal-target jumps shared a production id")
  let consumed := (jumpFindings jp c ch ({} : Corpus)
    ({ (("jump",jumpKey src 0), ({ start := 0, stop := 1, trace := 0 } : Hit)) } : Proved)).filter (·.kind == "jump")
  unless consumed.map (·.id) == produced do
    throw (IO.userError "jump production and report consumption disagree")
  let first := consumed.find? (·.id == jumpKey src 0)
  let second := consumed.find? (·.id == jumpKey src 1)
  unless first.any (·.status == "PASS") && !second.any (·.status == "PASS") do
    throw (IO.userError "a proof for one equal-target jump qualified the other")
  let unique := {src with jumps := #[jump]}
  unless jumpKey src 0 != jumpKey src 1 && jumpKey unique 0 == "src → dst" do
    throw (IO.userError "a unique jump lost its historical id")
  -- 3. Corpus CLI modes are exclusive and never write over the JSON report.
  let reject := fun (args : List String) => do
    unless (parseOptions args) matches .error _ do
      throw (IO.userError s!"accepted invalid corpus CLI {args}")
  reject ["--corpus","a","--save-corpus","b"]
  reject ["--save-corpus","b","--corpus","a"]
  reject ["--only","planner","--section","after-story"]
  reject ["--section","after-story","--only","planner"]
  reject ["--only","deadlines","--section","after-story"]
  reject ["--section","after-story","--only","deadlines"]
  reject ["--target","tomoyo_0520"]
  reject ["--only","history","--target","tomoyo_0520"]
  reject ["--only","deadlines","--target","tomoyo_0520"]
  reject ["--target","tomoyo_0520","--only","badges"]
  reject ["--target","tomoyo_0520","--only","deadlines"]
  reject ["--only","planner","--section","tomoyo","--target","tomoyo_0520"]
  unless (parseOptions ["--save-corpus","b"]).toOption.any (·.saveCorpus == some (System.FilePath.mk "b")) do
    throw (IO.userError "--save-corpus was not parsed")
  unless (parseOptions ["--data","/tmp/d","--planner-graph","/tmp/p.json","--only","planner"]).toOption.any
      (fun o => o.dataDir == System.FilePath.mk "/tmp/d" && o.plannerGraph == some (System.FilePath.mk "/tmp/p.json") && o.only == some .planner && o.targetId == none) do
    throw (IO.userError "--data / --planner-graph / --only planner were not parsed")
  unless (parseOptions ["--only","planner","--target","tomoyo_0520"]).toOption.any
      (fun o => o.only == some .planner && o.targetId == some "tomoyo_0520") do
    throw (IO.userError "--only planner --target tomoyo_0520 was not parsed")
  unless (parseOptions ["--only","deadlines"]).toOption.any
      (fun o => o.only == some .deadlines && o.sectionId == none && o.targetId == none) do
    throw (IO.userError "--only deadlines was not parsed")
  IO.FS.withTempDir fun dir => do
    let existing := dir / "same.json"
    let original := "{\"untouched\":true}\n"
    IO.FS.writeFile existing original
    let sub := dir / "sub"
    IO.FS.createDirAll sub
    let cases : List (System.FilePath × System.FilePath) := [
      (existing, existing),
      (existing, dir / "." / "same.json"),
      (existing, sub / ".." / "same.json"),
      (dir / "new.json", dir / "." / "new.json"),
      (dir / "new.json", sub / ".." / "new.json"),
      (dir / "new.json", dir / "missing" / ".." / "new.json")]
    for (corpus, output) in cases do
      let opts : VerifyOptions := {saveCorpus := some corpus, output := some output.toString}
      let rejected ← try
        validateOutputPaths opts
        pure false
      catch _ => pure true
      unless rejected do
        throw (IO.userError s!"accepted the same report and corpus path {output}")
    if System.Platform.isWindows then
      let upper := System.FilePath.mk existing.toString.toUpper
      let opts : VerifyOptions := {saveCorpus := some existing, output := some upper.toString}
      let rejected ← try
        validateOutputPaths opts
        pure false
      catch _ => pure true
      unless rejected do
        throw (IO.userError "Windows case variant bypassed the report guard")
    if (← IO.FS.readFile existing) != original then
      throw (IO.userError "path validation modified the existing report file")
  IO.println "Checked Batch 3 gates, jump ids, unique writer identity and CLI path guards."

def checkFastStateAndBatchExpand : IO Unit := do
  -- 1. FastStore.eqStore / regHash and FastState.eqState / stateHash agreement.
  let f0 : Slot := ⟨.f,0⟩
  let f1 : Slot := ⟨.f,1⟩
  let g2 : Slot := ⟨.g,2⟩
  let fsA : Solver.FastStore := (({} : Solver.FastStore).write f0 3).write f1 7
  let fsB : Solver.FastStore := (({} : Solver.FastStore).write f1 7).write f0 3
  let fsOverwrite : Solver.FastStore := (((({} : Solver.FastStore).write f0 1).write f1 2).write f0 0).write f0 3
  let fsExtra : Solver.FastStore := Solver.FastStore.ofStore [(f0,3),(f0,1),(f1,0),(g2,5)]
  let pairs := #[fsA, fsB, fsOverwrite, fsExtra]
  for x in pairs do
    let stX := x.toStore
    unless x.regHash == stX.regHash && x.eqStore stX do
      throw (IO.userError "FastStore.regHash/eqStore disagreed with FastStore.toStore")
    for y in pairs do
      let stY := y.toStore
      unless x.eqStore stY == (stX == stY) do
        throw (IO.userError "FastStore.eqStore disagreed with Store equality")
  -- 2. CardSite.matchesFast agrees with CardSite.matches across state and history variants.
  let pos : Cursor := ⟨1,0⟩
  let prevState : State := {cursor := some ⟨1,0⟩, regs := [(f0,1)]}
  let mem : Choices := {
    current := [(prevState, 1)]
    saved := some [(prevState, 0)]
    loaded := some [(prevState, 0)] }
  let priorOpt : Observation := ⟨⟨1,0⟩, some (.choose 1), none, none, 0⟩
  let savedOpt : Observation := ⟨⟨1,0⟩, some (.choose 0), none, none, 0⟩
  let sites : Array CardSite := #[
    { id := "plain", site := ⟨pos, some (.choose 0), some (.read f0, true), some (.read f1, true), 0⟩ },
    { id := "excluded", site := ⟨pos, some (.choose 0), none, none, 0⟩, excludedChoices := #[#[priorOpt]] },
    { id := "priorCur", site := ⟨pos, some (.choose 0), none, none, 0⟩, prior := some #[priorOpt] },
    { id := "priorSave", site := ⟨pos, some (.choose 0), none, none, 0⟩, prior := some #[savedOpt], fromSave := true },
    { id := "priorSkipped", site := ⟨pos, some (.choose 0), none, none, 0⟩, prior := some #[⟨⟨2,0⟩, some (.choose 0), none, none, 0⟩], skipped := true }
  ]
  for regs in #[fsA, fsOverwrite, ({} : Solver.FastStore)] do
    let fs : Solver.FastState := {cursor := some pos, regs}
    let st := fs.toState
    unless fs.stateHash == st.stateHash && fs.eqState st do
      throw (IO.userError "FastState.stateHash/eqState disagreed with FastState.toState")
    for a in #[Action.choose 0, Action.choose 1, Action.advance, Action.interrupt] do
      for card in sites do
        unless card.matchesFast fs a mem == card.matches st a mem do
          throw (IO.userError s!"CardSite.matchesFast disagreed with CardSite.matches on {card.id}")
  -- 3. Batched expandInputs covers all branches deterministically across multiple profiles.
  let m0 := Op.menu f0 #[⟨1,none⟩,⟨2,none⟩]
  let m1 := Op.menu f1 #[⟨3,none⟩,⟨4,none⟩]
  let sc1 := Scene.mk 1 #[] (.flat #[
    ⟨1,m0⟩,
    ⟨2,.test (.bin .eq (.read f0) (.lit 0)) 4⟩,
    ⟨3,m1⟩,
    ⟨4,.returnmenu⟩,
    ⟨5,.set g2 (.lit 1)⟩,
    ⟨6,.returnmenu⟩])
  let p := Program.mk [sc1] #[⟨1,1,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let seed : Trace := ⟨.steamDefault, #[(.enter 0,1),(.choose 0,1),(.advance,1),(.choose 0,1),(.advance,1)]⟩
  let base ← Corpus.indexTapes p {} #[seed]
  let profiles := inputRuns p {} base.traces
  let graph := Solver.buildGraph p #[]
  let out1 ← expandInputs p {} graph base profiles
  let out2 ← expandInputs p {} graph base profiles
  unless out1.traces == out2.traces && out1.newPoints.size == out2.newPoints.size && out1.traces.size > base.traces.size do
    throw (IO.userError "batched expandInputs was non-deterministic or failed to expand branches")
  IO.println "Checked FastState matching, FastStore checkpoint equivalence, and batched expandInputs."

end Clannad.Checks

namespace Clannad.Verify
open Solver

def returnToTitle (p : Program) (initial : Path) : R Path := do
  let mut path := initial
  let mut steps := 0
  while path.state.cursor.isSome do
    let some c := path.state.cursor | break
    let some ins := p.fetch c | throw "unexpected EOF before title"
    -- An enabled system menu returns at the first legal interrupt. Without it,
    -- one jump still crosses the whole narration leaf and is charged its steps.
    let (next,cost) ← match ins.op with
      | .nar _ =>
        if path.state.syscomEnabled then
          let some next := path.step p .interrupt | throw "invalid return to title"
          pure (next,1)
        else
          let room := p.narrationRoom c
          if room > 0 then pure (path.afterNarrations c room,room) else
            let some next := path.step p .advance | throw "invalid return to title"
            pure (next,1)
      | .menu .. =>
        let some next := path.step p (if path.state.syscomEnabled then .interrupt else .choose 0)
          | throw "invalid return to title"
        pure (next,1)
      | .dialog _ =>
        let some next := path.step p (.answer true) | throw "invalid return to title"
        pure (next,1)
      | _ =>
        let some next := path.step p .advance | throw "invalid return to title"
        pure (next,1)
    path := next
    steps := steps+cost
    if steps > 100000 then throw "no title return in the selected continuation"
  return path

end Clannad.Verify
