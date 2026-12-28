import Clannad.BigStep
import Clannad.Generated.Program
import Clannad.Generated.UnlockData
import Clannad.Generated.EndingSegmentsData
import Clannad.Verify.Menus
import Clannad.Verify.EntrySearch

namespace Clannad.Verify
open Generated Solver Lean

/-- Report only additive exploration work; this does not decide any search. -/
private def exploreStats (label : String) (before after : Corpus) : IO Unit := do
  IO.println s!"{label}: {after.traces.size - before.traces.size} new traces, {after.features.size - before.features.size} new covered features."
  (← IO.getStdout).flush

private def segmentMoves (moves : Moves) (parts : List WitnessPart) : Moves :=
  parts.foldl (fun ms part => match part with
    | .enter i => push ms (.enter i)
    | .scene steps => steps.foldl (fun acc step => match step with
      | .act a => push acc a
      | .advances n => push acc .advance n
      | .narration n => push acc .advance n) ms) moves

private def segmentTapes : Array Trace :=
  let unlock := Generated.UnlockData.segments.foldl segmentMoves []
  let paths := unlock :: (EndingSegmentsData.epilogue :: EndingSegmentsData.endings).map (segmentMoves [])
  paths.toArray.map fun ms => Trace.mk .steamDefault ms.reverse.toArray

def continueRankedFork (p : Program) (start : Path) (limit : Option Nat := none)
    (interrupt := false) : Path :=
  continueFork p start limit interrupt (AutoDag.rank AutoDag.certificate)

/-- Replay the certified segments from the fresh title, including the composed
unlock run. Open every legal title entry for subsequent input exploration. -/
def initialCorpus (p : Program) (idx : Tags) : IO Corpus := do
  let mut db ← Corpus.indexTapes p idx segmentTapes 0
  let mut opened : Std.HashSet Nat := {}
  let titles := db.titles
  for title in titles do
    for i in [:p.entries.size] do
      if opened.contains i then continue
      if let some start := title.step p (.enter i) then
        opened := opened.insert i
        db ← IO.ofExcept (db.add p idx (continueRankedFork p start))
  return db

/-- Prefix state for trying another external input while keeping the decisions
    already recorded at subsequent menus. Full traces still go through Corpus.add. -/
structure InputPrefix where
  path : Path
  played : InputTape := {}
  memory : Choices := {}
  previous : Std.HashMap String String := {}
  deriving Inhabited

structure InputRun where
  start : InputPrefix
  tape : InputTape
  saved : Option Store := none
  loaded : Bool := false
  deriving Inhabited

abbrev InputCoverage := Std.HashSet TraceFeature

@[inline] private def isSchoolTransferInstr (pos : Cursor) (ins : Instr) (save : Bool) : Bool :=
  if save then
    pos.scene == 6514 && ins.line == 738 && ins.op == .set ⟨.g, 63⟩ (.read ⟨.f, 833⟩)
  else
    pos.scene == 6800 && ins.line == 21 && ins.op == .set ⟨.f, 833⟩ (.read ⟨.g, 63⟩)

@[noinline] private def pushInputForks (input : List Action) (chosen : Action)
    (state : Thunk State) (moves : Moves) (played : InputTape) (memory : Choices)
    (previous : Std.HashMap String String) (runTape : InputTape) (pos : Cursor)
    (used sequence : Array Action) (choices : Array InputRun) : Array InputRun := Id.run do
  let mut choices := choices
  for alt in input do
    if alt == chosen then continue
    let changed := (used.push alt) ++ sequence.extract (used.size + 1) sequence.size
    choices := choices.push { start := ⟨⟨state.get, moves⟩, played, memory, previous⟩, tape := runTape.insert pos changed }
  return choices

/-- A donor starts just after a legal entry, so only persistent registers
and the name profile can vary. Accumulate reads across all failed plans,
resetting the set of overwritten registers for each plan. -/
private structure TransferReads where
  needed : Std.HashSet Slot := {}
  written : Std.HashSet Slot := {}

private def TransferReads.visit (r : TransferReads) (slot : Slot) : TransferReads :=
  if slot.bank == .g && !r.written.contains slot then {r with needed := r.needed.insert slot}
  else r

private def TransferReads.observeExpr (r : TransferReads) (e : Expr) : TransferReads :=
  foldReads TransferReads.visit r e

private def TransferReads.observe (r : TransferReads) (op : Op) : TransferReads :=
  let r := match op with
    | .test e _ | .set _ e => r.observeExpr e
    -- Names are compared separately. Returning to the title ends the
    -- scan, so promotion guards cannot affect a later observation.
    | .nameCheck .. | .ret | .returnmenu | .call .. | .jump .. | .go _
    | .nar _ | .menu .. | .dialog _ | .syscom _ | .event _ => r
  match op.destination with
  | some slot => if slot.bank == .g then {r with written := r.written.insert slot} else r
  | none => r

private def interruptBefore (p : Program) (current : FastPath) (last : Nat) : Option Path := Id.run do
  let some pos := current.state.cursor | return none
  for pc in [pos.pc:last+1] do
    if let some t := (current.toPath.afterNarrations pos (pc-pos.pc)).step p .interrupt then return some t
  return none

/-- Do not cross a requested observation, mapped successor, persistent
write or archive load. Title/interrupt collection uses the full observer. -/
private def compileScan (p : Program) (g : Graph) (idx : Tags) (goals : List Cursor := []) :=
  let barriers := Std.HashSet.ofList goals
  BigStep.compile p g fun n =>
    idx.ordered.contains n.pos || barriers.contains n.pos ||
    n.ins.op.destination.any (·.bank == .g) || isSchoolTransferInstr n.pos n.ins false

-- Scans only append features. Hash at commitment, where a repeated
-- feature cannot change either novelty or the union with prior coverage.
private def observeBlock (coverage : Bool) (acc : Array TraceFeature × Option TransferReads)
    (regs : FastStore) (site : Option Cursor) (e : Expr) : Array TraceFeature × Option TransferReads :=
  let seen := match site with
    | some c => if coverage then acc.1.push (.branch c (guardBitsBy regs.eval e)) else acc.1
    | none => acc.1
  (seen, acc.2.map (·.observeExpr e))

private partial def scanLoop (p : Program) (graph : Graph) (blocks : BigStep.Table p) (idx : Tags) (run : InputRun)
    (forks firstUnrecorded : Bool) (stopBefore : Option Observation)
    (trackCoverage collectTitles hasOrdered hasHistory : Bool)
    (current : FastPath) (played : InputTape) (memory : Choices) (previous : Std.HashMap String String)
    (seen : Array TraceFeature) (choices : Array InputRun)
    (loops : Std.HashMap Cursor (List (Thunk State × Action))) (reads : Option TransferReads)
    (titles : Array Path) (dirty : Bool) (left : Nat) (extra : PendingCalls) :
    (InputPrefix × Array TraceFeature × Array InputRun) × Option TransferReads × Array Path :=
  match current.skipCues graph with
  | none =>
    ((⟨current.toPath,played,memory,previous⟩,seen,choices),if current.state.cursor.isNone then reads else none,
      if collectTitles && current.state.cursor.isNone then titles.push current.toPath else titles)
  | some (path,id) =>
    match if left == 0 then none else blocks[id]?.join with
    | some ⟨_,block⟩ =>
      -- Release the old state before the first write to its dense arrays.
      let ⟨⟨_,stack,regs,on,names⟩,moves⟩ := path
      let out := BigStep.run (observeBlock trackCoverage) block regs (seen,reads) 0 left on
      let next : FastState := ⟨some out.pos, out.frames ++ stack, out.regs, out.enabled, names⟩
      scanLoop p graph blocks idx run forks firstUnrecorded stopBefore trackCoverage collectTitles hasOrdered hasHistory
        ⟨next,push moves .advance out.steps⟩ played memory previous out.log.1 choices loops out.log.2 titles
        dirty out.left extra
    | none =>
      let n := graph.nodes[id]!
      let reads := reads.map (·.observe n.ins.op)
      if stopBefore.any (fun o => path.state.matches o (o.action.getD .advance)) then
        ((⟨path.toPath,played,memory,previous⟩,seen,choices),reads,titles)
      else
        let input := match n.ins.op with
          | .menu _ options => (List.range options.size).map Action.choose
          | .dialog _ => [.answer true,.answer false]
          | _ => []
        let record := fun action =>
          let seen := if trackCoverage then
              match traceFeatureAt n.ins.op path.state.regs.eval action with
              | some f => seen.push (.branch n.pos f)
              | none => seen
            else seen
          if !hasOrdered then (false,previous,seen) else
            (idx.ordered[n.pos]?.getD #[]).foldl (fun (mapped,prev,cov) tag =>
              if tag.card.matchesFast path.state action memory then
                let cov := if trackCoverage then
                    cov.push (.successor (prev[tag.sectionId]?.getD "") tag.card.id)
                  else cov
                (true,prev.insert tag.sectionId tag.card.id,cov)
              else (mapped,prev,cov)) (false,previous,seen)
        -- An interrupt inside skipped cues precedes the next instruction.
        let title := if dirty && current.state.syscomEnabled then
            interruptBefore p current n.pos.pc
          else none
        let titles := match title with | some t => titles.push t | none => titles
        let dirty := dirty && title.isNone
        if input.isEmpty then
          match (if left == 0 then rememberControl extra n.pos path.state.stack else some extra) with
          | none => ((⟨path.toPath,played,memory,previous⟩,seen,choices),none,titles)
          | some extra =>
            let (mapped,prev,seen) := record .advance
            match path.state.execute p n.pos n.ins.op .advance with
            | none => ((⟨path.toPath,played,memory,prev⟩,seen,choices),reads,titles)
            | some next =>
              let (seen,dirty) := match n.ins.op with
                | .set slot _ =>
                  if slot.bank == .g && path.state.regs.read slot != next.regs.read slot then
                    let seen := if trackCoverage && !mapped then
                        seen.push (.unmappedWrite n.pos slot (path.state.regs.read slot) (next.regs.read slot))
                      else seen
                    (seen,dirty || collectTitles)
                  else (seen,dirty)
                | _ => (seen,dirty)
              let memory := if isSchoolTransferInstr n.pos n.ins true then {memory with saved := some memory.current}
                else if isSchoolTransferInstr n.pos n.ins false then {memory with loaded := memory.saved}
                else memory
              scanLoop p graph blocks idx run forks firstUnrecorded stopBefore trackCoverage collectTitles hasOrdered hasHistory
                ⟨next,push path.moves .advance⟩ played memory prev seen choices loops reads titles
                dirty (left-1) extra
        else
          let state := Thunk.mk fun _ => path.state.toState
          let used := played[n.pos]?.getD #[]
          let sequence := run.tape[n.pos]?.getD #[]
          let recorded := sequence[used.size]?
          let visited := loops[n.pos]?.getD []
          let reads := if recorded.isNone && !visited.isEmpty then none else reads
          match recorded.orElse (fun _ =>
            if visited.length >= 128 then none
            else input.find? (fun a => !(visited.any fun (prev,a') => a' == a && prev.get == state.get))) with
          | none => ((⟨path.toPath,played,memory,previous⟩,seen,choices),reads,titles)
          | some a =>
            let choices := if forks || (firstUnrecorded && recorded.isNone && choices.isEmpty) then
                pushInputForks input a state path.moves played memory previous run.tape n.pos used sequence choices
              else choices
            let played := played.insert n.pos (used.push a)
            let (_,prev,seen) := record a
            match path.state.execute p n.pos n.ins.op a with
            | none => ((⟨path.toPath,played,memory,prev⟩,seen,choices),reads,titles)
            | some next =>
              let memory := match a with
                | .choose i => if hasHistory && idx.historySites.contains n.pos then
                    {memory with current := (state.get,i) :: memory.current} else memory
                | _ => memory
              scanLoop p graph blocks idx run forks firstUnrecorded stopBefore trackCoverage collectTitles hasOrdered hasHistory
                ⟨next,push path.moves a⟩ played memory prev seen choices (loops.insert n.pos ((state,a)::visited))
                reads titles dirty (AutoDag.rank AutoDag.certificate {cursor := next.cursor, stack := next.stack}) {}

private def scanInputsCore (p : Program) (graph : Graph) (idx : Tags) (run : InputRun)
    (forks firstUnrecorded : Bool) (stopBefore : Option Observation)
    (trackCoverage : Bool) (reads : Option TransferReads) (collectTitles := false)
    (blocks : BigStep.Table p := #[]) :
    (InputPrefix × Array TraceFeature × Array InputRun) × Option TransferReads × Array Path :=
  scanLoop p graph blocks idx run forks firstUnrecorded stopBefore trackCoverage collectTitles
    (!idx.ordered.isEmpty) (!idx.historySites.isEmpty) (FastPath.ofPath run.start.path graph.slots) run.start.played
    run.start.memory run.start.previous #[] #[] {} reads #[] false
    (AutoDag.rank AutoDag.certificate run.start.path.state) {}

def scanInputs (p : Program) (graph : Graph) (idx : Tags) (run : InputRun)
    (coverage : InputCoverage) (forks : Bool) (firstUnrecorded := false)
    (stopBefore : Option Observation := none) (trackCoverage : Bool := true) :
    InputPrefix × InputCoverage × Array InputRun :=
  let (stop, delta, choices) := (scanInputsCore p graph idx run forks firstUnrecorded stopBefore trackCoverage none).1
  (stop, delta.foldl (·.insert ·) coverage, choices)

/-- The source save ends with a consecutive block of school-to-title copies. -/
private def saveSlots (p : Program) (endPos : Cursor) : List (Slot × Slot) := Id.run do
  let mut pairs := []
  for offset in [:endPos.pc+1] do
    let some (.set dst (.read src)) := (p.fetch {endPos with pc := endPos.pc-offset}).map Instr.op | break
    unless dst.bank == .g && src.bank == .f do break
    pairs := (src,dst) :: pairs
  return pairs

private def savedValues (p : Program) (endPos : Cursor) (regs : Store) : Store :=
  (saveSlots p endPos).map fun (_,dst) => (dst,regs.read dst)

/-- Preserve the reachable prefix and saved menu history at each entry. Blank
title replays are additional candidates. Deduplicate only identical histories and inputs. -/
structure Profiles where
  runs : Array InputRun := #[]
  seen : Std.HashSet (NameMode × Moves × List (Cursor × Action) × Option Store × Bool) := {}
  deriving Inhabited

@[noinline] private def recordInputStarts (names : NameMode) (starts : Array InputPrefix)
    (tape : InputTape) (key : List (Cursor × Action)) (saved : Option Store) (loaded : Bool)
    (runs : Array InputRun)
    (unique : Std.HashSet (NameMode × Moves × List (Cursor × Action) × Option Store × Bool)) :
    Array InputRun × Std.HashSet (NameMode × Moves × List (Cursor × Action) × Option Store × Bool) := Id.run do
  let mut runs := runs
  let mut unique := unique
  for start in starts do
    let k := (names, start.path.moves, key, saved, loaded)
    unless unique.contains k do
      unique := unique.insert k
      runs := runs.push ⟨start, tape, saved, loaded⟩
  return (runs, unique)

private structure InputRunTraceState where
  path : Path
  mem : Choices := {}
  starts : Array InputPrefix := #[]
  tape : InputTape := {}
  key : List (Cursor × Action) := []
  saved : Option Store := none
  loaded : Bool := false
  i : Nat := 0
  runs : Array InputRun := #[]
  unique : Std.HashSet (NameMode × Moves × List (Cursor × Action) × Option Store × Bool) := {}

@[noinline] private def inputRunsAdvanceRun (p : Program) (idx : Tags) (names : NameMode)
    (size : Nat) (a : Action) (count : Nat) (st : InputRunTraceState) : InputRunTraceState := Id.run do
  let mut st := st
  let mut remaining := count
  while remaining > 0 do
    let room := if a == .advance then (st.path.state.cursor.map (p.narrationRoom ·)).getD 0 else 0
    let n := min remaining room
    let next : Path ← if n > 0 then pure ⟨st.path.state.afterNarrations st.path.state.cursor.get! n,push st.path.moves a n⟩
      else
        let some next := st.path.step p a | break
        pure next
    let mem := idx.record p st.mem st.path.state a
    let mut starts := st.starts
    let mut tape := st.tape
    let mut key := st.key
    let mut saved := st.saved
    let mut loaded := st.loaded
    if a matches .enter _ then
      starts := #[⟨next,{},mem,{}⟩]
      if !st.path.moves.isEmpty then
        if let some blank := ({state := {names}} : Path).step p a then starts := starts.push ⟨blank,{},{},{}⟩
      tape := {}
      key := []
      saved := none
      loaded := false
    if let some pos := st.path.state.cursor then
      if a == .advance then
        if schoolTransfer p pos true then saved := some (savedValues p pos next.state.regs)
        if schoolTransfer p pos false then loaded := true
    if (a matches .choose _ | .answer _) then
      if let some pc := st.path.state.cursor then
        tape := tape.insert pc ((tape[pc]?.getD #[]).push a)
        key := (pc,a)::key
    let steps := max 1 n
    remaining := remaining-steps
    let i := st.i + steps
    let mut runs := st.runs
    let mut unique := st.unique
    if next.state.cursor.isNone || i == size then
      let (r', u') := recordInputStarts names starts tape key saved loaded runs unique
      runs := r'
      unique := u'
      starts := #[]
    st := ⟨next, mem, starts, tape, key, saved, loaded, i, runs, unique⟩
  return st

@[noinline] private def inputRunsTrace (p : Program) (idx : Tags) (trace : Trace)
    (runs : Array InputRun)
    (unique : Std.HashSet (NameMode × Moves × List (Cursor × Action) × Option Store × Bool)) :
    Array InputRun × Std.HashSet (NameMode × Moves × List (Cursor × Action) × Option Store × Bool) := Id.run do
  let size := trace.moves.foldl (fun n r => n+r.2) 0
  let mut st : InputRunTraceState := { path := {state := {names := trace.names}}, runs, unique }
  for (a,count) in trace.moves do
    st := inputRunsAdvanceRun p idx trace.names size a count st
  return (st.runs, st.unique)

def inputRuns (p : Program) (idx : Tags) (traces : Array Trace)
    (previous : Profiles := {}) : Profiles := Id.run do
  let mut runs := previous.runs
  let mut unique := previous.seen
  for trace in traces do
    let (r', u') := inputRunsTrace p idx trace runs unique
    runs := r'
    unique := u'
  return ⟨runs,unique⟩

/-- Equal title inventories can restore different choices from the school save. -/
def savedProfileTest : IO Unit := do
  let pick := Op.menu ⟨.f,0⟩ #[⟨1,some 1⟩,⟨2,some 2⟩]
  let save := Scene.mk 6514 #[] (.flat #[⟨1,pick⟩,⟨738,.set ⟨.g,63⟩ (.read ⟨.f,833⟩)⟩,⟨739,.returnmenu⟩])
  let load_ := Scene.mk 6800 #[] (.flat #[⟨21,.set ⟨.f,833⟩ (.read ⟨.g,63⟩)⟩,⟨22,.returnmenu⟩])
  let p := Program.mk [save,load_] #[⟨1,6514,.lit 1⟩,⟨2,6800,.lit 1⟩] ⟨.g,0⟩ #[] #[]
  let mut db : Corpus := {}
  for i in [0,1] do
    let actions := [.enter 0,.choose i,.advance,.advance,.enter 1,.advance,.advance]
    let some last := actions.foldlM (fun path a => path.step p a) ({} : Path)
      | throw (IO.userError "invalid save fixture")
    db ← IO.ofExcept (db.add p {} last)
  let graph := buildGraph p #[]
  let mut restored := #[]
  let idx : Tags := {historySites := Std.HashSet.ofList [⟨6514,0⟩]}
  for run in (inputRuns p idx db.traces).runs do
    if run.start.path.state.cursor != some ⟨6800,0⟩ then continue
    let (stop,_,_) := scanInputs p graph {} run {} false
    if let some ((_,i)::_) := stop.memory.loaded then restored := restored.push i
  unless restored.contains 0 && restored.contains 1 do
    throw (IO.userError "profile extraction conflated two saved school histories")

private def hasNovelFeature (coverage : InputCoverage) (delta : Array TraceFeature) : Bool :=
  delta.any fun f => !coverage.contains f

def mergeNovel (coverage : InputCoverage) (delta : Array TraceFeature) : Bool × InputCoverage :=
  if hasNovelFeature coverage delta then
    (true, delta.foldl (fun acc f => if acc.contains f then acc else acc.insert f) coverage)
  else (false,coverage)

private instance : LawfulBEq TraceFeature where
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> try contradiction
    · change (_ == _ && _ == _) = true at h
      simp_all
    · change (_ == _ && _ == _) = true at h
      simp_all
    · change (_ == _ && (_ == _ && (_ == _ && _ == _))) = true at h
      simp_all
  rfl := by
    intro a
    cases a
    · change (_ == _ && _ == _) = true
      simp
    · change (_ == _ && _ == _) = true
      simp
    · change (_ == _ && (_ == _ && (_ == _ && _ == _))) = true
      simp
theorem mergeNovel_grows (base : InputCoverage) (delta : Array TraceFeature) (f : TraceFeature)
    (h : base.contains f) : (mergeNovel base delta).2.contains f := by
  unfold mergeNovel
  split
  · apply Array.foldl_induction (fun _ (c : InputCoverage) => c.contains f = true) h
    intro i c hc
    split <;> simp [hc, Std.HashSet.contains_insert]
  · exact h

/-- A rejected delta stays invisible after earlier siblings commit. Positive
results must still be checked against the actual ordered coverage. -/
theorem mergeNovel_stable (base later : InputCoverage) (delta : Array TraceFeature)
    (extendsBase : ∀ f, base.contains f → later.contains f)
    (miss : (mergeNovel base delta).1 = false) :
    mergeNovel later delta = (false,later) := by
  have h : hasNovelFeature base delta = false := by
    unfold mergeNovel at miss
    split at miss <;> simp_all
  have h' : hasNovelFeature later delta = false := by
    simp [hasNovelFeature, Array.any_eq_false'] at h ⊢
    exact fun f hf => extendsBase _ (h f hf)
  simp [mergeNovel, h']

private def expandBatchSize : Nat := 16

private abbrev ScanOutcome := InputPrefix × Array TraceFeature × Array InputRun

private abbrev Scan := InputRun → Bool → Bool → Bool → ScanOutcome

private def scanWith (p : Program) (idx : Tags) (graph : Graph) (blocks : BigStep.Table p) : Scan :=
  fun run forks first coverage =>
    (scanInputsCore p graph idx run forks first none coverage none false blocks).1

private abbrev Candidate := InputRun × InputPrefix × Array TraceFeature

/-- Only candidates which could add coverage cross the worker boundary.
When the first trial is already covered, evaluate its newly exposed arms
locally. Otherwise defer them until the ordered commit decides the trial. -/
private inductive Trial where
  | pending (first : Candidate) (arms : Array InputRun)
  | alternatives (arms : Array Candidate)

private def alternatives (scan : Scan) (coverage : InputCoverage) (arms : Array InputRun) :=
  arms.filterMap fun arm =>
    let (stop,delta,_) := scan arm false false true
    if hasNovelFeature coverage delta then some (arm,stop,delta) else none

private def trial (scan : Scan) (coverage : InputCoverage) (fork : InputRun) : Trial :=
  let (stop,delta,arms) := scan fork false true true
  if hasNovelFeature coverage delta then .pending (fork,stop,delta) arms
  else .alternatives (alternatives scan coverage arms)

/-- Seed scans already enumerate their forks while collecting coverage. -/
private structure ProfileJob where
  run : InputRun
  forks : Option (Array InputRun) := none

@[noinline] private def recordProductiveRun (start endPath : InputPrefix) (candidate : InputRun)
    (pendingPaths : Array Path) (added : Array ProfileJob) :
    Array Path × Array ProfileJob :=
  let tape := endPath.played.fold (fun tape pos used =>
    let prior := tape[pos]?.getD #[]
    tape.insert pos (used ++ prior.extract used.size prior.size)) candidate.tape
  (pendingPaths.push endPath.path, added.push {run := { start := start, tape }})

/-- Commit in profile and fork order, even when workers finish out of order. -/
private def expandBatch (p : Program) (idx : Tags) (scan : Scan) (done_ : Corpus → Bool)
    (entries : Array ProfileJob) (coverage : InputCoverage) (db : Corpus) :
    IO (InputCoverage × Corpus × Array ProfileJob × Bool) := do
  let jobs ← entries.mapM fun entry => do
    if let some forks := entry.forks then return pure forks
    let job ← IO.asTask (IO.lazyPure fun _ => (scan entry.run true false false).2.2)
    return (do IO.ofExcept (← IO.wait job) : IO (Array InputRun))
  let batches ← jobs.mapM fun getForks => do
    let forks ← getForks
    forks.mapM fun fork => IO.asTask (IO.lazyPure fun _ => trial scan coverage fork)
  let mut coverage := coverage
  let mut pending := #[]
  let mut added := #[]
  for (entry,batch) in entries.zip batches do
    let start := entry.run.start
    for job in batch do
      let candidates ← match ← IO.wait job >>= IO.ofExcept with
        | .alternatives arms => pure arms
        | .pending (fork,stop,delta) arms =>
          let (productive,next) := mergeNovel coverage delta
          if productive then
            coverage := next
            let (ps,as') := recordProductiveRun start stop fork pending added
            pending := ps
            added := as'
            continue
          pure (alternatives scan coverage arms)
      for (arm,stop,delta) in candidates do
        let (productive,next) := mergeNovel coverage delta
        if productive then
          coverage := next
          let (ps,as') := recordProductiveRun start stop arm pending added
          pending := ps
          added := as'
  let (db, stopped) ← indexPathBatch p idx done_ db pending
  return (coverage, db, added, stopped)

@[noinline] private def expandStep (p : Program) (idx : Tags) (scan : Scan) (done_ : Corpus → Bool)
    (head : Nat) (queue : Array ProfileJob) (coverage : InputCoverage) (db : Corpus) :
    IO (Nat × Array ProfileJob × InputCoverage × Corpus × Bool) := do
  let stop := min queue.size (head + expandBatchSize)
  let batch := queue.extract head stop
  let (coverage,db,added,stopped) ← expandBatch p idx scan done_ batch coverage db
  if stopped then
    IO.println s!"Input exploration: {stop} profiles, {db.traces.size} checked replays."
    (← IO.getStdout).flush
    return (stop,queue,coverage,db,true)
  let queue := queue ++ added
  if head / 100 < stop / 100 then
    IO.println s!"Input exploration: {stop}/{queue.size} profiles"
    (← IO.getStdout).flush
  return (stop,queue,coverage,db,false)

@[noinline] private def expandFinish (head : Nat) (db : Corpus) : IO Unit := do
  IO.println s!"Input exploration: {head} profiles, {db.traces.size} checked replays."
  (← IO.getStdout).flush

private partial def expandQueue (p : Program) (idx : Tags) (scan : Scan) (done_ : Corpus → Bool)
    (head : Nat) (queue : Array ProfileJob) (coverage : InputCoverage)
    (db : Corpus) : IO Corpus := do
  if head < queue.size then
    let (nextHead,queue,coverage,db,stopped) ← expandStep p idx scan done_ head queue coverage db
    if stopped then return db
    else expandQueue p idx scan done_ nextHead queue coverage db
  else
    expandFinish head db
    return db

private def expandRuns (p : Program) (idx : Tags) (scan : Scan)
    (initial : Corpus) (runs : Array InputRun) (done_ : Corpus → Bool) : IO Corpus := do
  let mut queue : Array ProfileJob := #[]
  let mut coverage := initial.features
  let mut db := initial
  for base in [:runs.size:expandBatchSize] do
    let batch := runs.extract base (base + expandBatchSize)
    let jobs ← batch.mapM fun run =>
      IO.asTask (IO.lazyPure fun _ => scan run true false true)
    let mut pending := #[]
    for (run, job) in batch.zip jobs do
      let (stop,features,forks) ← IO.wait job >>= IO.ofExcept
      queue := queue.push ⟨run, some forks⟩
      let (novel,next) := mergeNovel coverage features
      if novel then
        coverage := next
        pending := pending.push stop.path
    let (next, stopped) ← indexPathBatch p idx done_ db pending
    if stopped then return next
    db := next
  expandQueue p idx scan done_ 0 queue coverage db

/-- Expand downstream decisions on existing legal input profiles. A changed
    guard or successor can expose another useful fork on the same continuation. -/
def expandInputs (p : Program) (idx : Tags) (graph : Graph) (initial : Corpus) (profiles : Profiles)
    (done_ : Corpus → Bool := fun _ => false) : IO Corpus := do
  let runs := profiles.runs.qsort (fun a b => a.start.path.moves.length < b.start.path.moves.length)
  expandRuns p idx (scanWith p idx graph (compileScan p graph idx)) initial runs done_

/-- Replay a donor entry's external choices from a different reachable title.
The title history includes its original save and every promotion. -/
private def titleHistory (p : Program) (title : Path) : Option Choices := do
  let (_,mem) ← withHistoryMoves p {names := title.state.names} {} title.moves
  return mem

private def fromTitle (p : Program) (title : Path) (mem : Choices) (donor : InputRun) :
    Option InputRun := do
  let (.enter i,_) :: _ := donor.start.path.moves | none
  let start ← title.step p (.enter i)
  return {donor with start := ⟨start,{},recordChoice p mem title.state (.enter i),{}⟩}

private def donorRuns (p : Program) (idx : Tags) (db : Corpus) :=
  db.traces.map fun tape => Thunk.mk fun _ =>
    (inputRuns p idx #[tape]).runs.map fun r => (actionCount r.start.path.moves, r)

/-- Retain the observed entry that actually reached each requested checkpoint.
A trace may contain several entries with different input tapes. -/
private def planInputs {α : Type} [BEq α] [Hashable α] (db : Corpus)
    (cache : Array (Thunk (Array (Nat × InputRun))))
    (sites : List Cursor) (keyOf : Nat → InputRun → α) : Array InputRun := Id.run do
  let mut donors := #[]
  let mut known : Std.HashSet α := {}
  for site in sites.eraseDups do
    let mut traces : Std.HashSet Nat := {}
    for point in db.pool[site]?.getD #[] do
      if traces.contains point.hit.trace then continue
      traces := traces.insert point.hit.trace
      let some cached := cache[point.hit.trace]? | unreachable!
      let runs := cached.get
      let mut best := none
      let mut offset := 0
      for (n, run) in runs do
        if offset < n && n ≤ point.hit.start then
          best := some run
          offset := n
      let some run := best | continue
      let (.enter j,_) :: _ := run.start.path.moves | continue
      let key := keyOf j run
      if known.contains key then continue
      known := known.insert key
      donors := donors.push run
  return donors

/-- Fork the observed inputs that reached outstanding declarations. Only the
original donors are expanded, each with its own reachable title history. -/
def neighboringInputs (p : Program) (idx : Tags) (g : Graph) (db : Corpus)
    (sites : List Cursor) : IO Corpus := do
  let runs := planInputs db (donorRuns p idx db) sites fun _ run =>
    (run.start.path.state.names,run.start.path.moves,run.tape.toList)
  let runs := runs.qsort (fun a b => a.start.path.moves.length < b.start.path.moves.length)
  let mut coverage := db.features
  let mut result := db
  let scan := scanWith p idx g (compileScan p g idx)
  let entries := runs.map fun run => ProfileJob.mk run none
  for base in [:entries.size:expandBatchSize] do
    let batch := entries.extract base (min entries.size (base + expandBatchSize))
    let (next,added,_,_) ← expandBatch p idx scan (fun _ => false) batch coverage result
    coverage := next
    result := added
  return result

@[noinline] private def tryTransferPlan (p : Program) (g : Graph) (blocks : BigStep.Table p) (initial : InputRun)
    (plan : List Observation) (reads : Option TransferReads) :
    Option (Path × Nat) × Option TransferReads := Id.run do
  let mut run := initial
  let mut cut := none
  let mut reads := reads.map fun r => {r with written := {}}
  for goal in plan do
    let deps := reads.map fun r =>
      (goal.branch.toList ++ goal.scope.toList).foldl (fun acc pred => acc.observeExpr pred.1) r
    let ((stop, _, _), observed, _) := scanInputsCore p g {} run false false (some goal) false deps false blocks
    reads := observed
    let a := goal.action.getD .advance
    unless goal.matches stop.path.state a do return (none, reads)
    let some path := stop.path.step p a | return (none, reads)
    if cut.isNone then cut := some (actionCount stop.path.moves)
    let played := if a matches .choose _ | .answer _ then
      stop.played.alter goal.cursor fun arr? => some ((arr?.getD #[]).push a)
      else stop.played
    run := { run with start := { stop with path, played } }
  return (cut.map (run.start.path, ·), reads)

/-- Reuse external inputs from a run visiting a mapped site. A different
reachable title can change the guards along the run or enable a repeat award. -/
def transferPlans (p : Program) (g : Graph) (db : Corpus)
    (plans : List (List Observation)) (accept : Path → Nat → Bool) : Option Path := Id.run do
  let donors := planInputs db (donorRuns p {} db) (plans.flatten.map (·.cursor)) fun entry run => (entry, run.tape.toList)
  let blocks := compileScan p g {} (plans.flatten.map (·.cursor))
  for donor in donors do
    for title in db.titles do
      let some initial := fromTitle p title {} donor | continue
      for plan in plans do
        if let some (path, cut) := (tryTransferPlan p g blocks initial plan none).1 then
          if accept path cut then return some path
  return none

private structure TitleGroup where
  minIdx : Nat
  rep : Path
  members : Array (Nat × Path × Nat)
  deriving Inhabited

private def groupTitles (p : Program) (titles : Array Path) :
    Array TitleGroup := Id.run do
  let stateKey := titleKeyStateWithMask (titleGuardMask p)
  let mut groups : Array TitleGroup := #[]
  let mut byKey : Std.HashMap State Nat := {}
  for idx in [:titles.size] do
    let title := titles[idx]!
    let key := stateKey title.state
    match byKey[key]? with
    | some gIdx =>
      let g := groups[gIdx]!
      groups := groups.set! gIdx {g with members := g.members.push (idx, title, actionCount title.moves)}
    | none =>
      let gIdx := groups.size
      byKey := byKey.insert key gIdx
      groups := groups.push ⟨idx, title, #[(idx, title, actionCount title.moves)]⟩
  return groups

/-- Scan one donor in title order. A structural miss applies to later
entries with the same inputs. Reaching the checker, even on a rejection,
invalidates that shortcut because it can inspect the entire prefix. -/
private def transferDonor (p : Program) (g : Graph) (blocks : BigStep.Table p) (groups : Array TitleGroup)
    (plans : List (List Observation)) (accept : Path → Nat → Bool)
    (titleStateOnly : Bool) (donor : InputRun) (priority : PlanPriority) : IO (Option Path) := do
  let mut failed : Array (NameMode × Store) := #[]
  let mut best : Option (Nat × Path) := none
  for group in groups do
    if best.any (fun (idx, _) => idx ≤ group.minIdx) then break
    let some initial := fromTitle p {state := group.rep.state} {} donor | continue
    let state := initial.start.path.state
    if failed.any (fun (names, inputs) => names == state.names &&
        inputs.all fun (slot, value) => state.regs.read slot == value) then continue
    let mut reads : Option TransferReads := some {}
    for plan in plans do
      if ← priority.cancelled then return none
      let (candidate, observed) := tryTransferPlan p g blocks initial plan reads
      reads := observed
      let some (suffixPath, suffixCut) := candidate | continue
      reads := none
      for (titleIdx, title, titleMoveCount) in group.members do
        if titleStateOnly && titleIdx != group.minIdx then break
        if best.any (fun (idx, _) => idx ≤ titleIdx) then break
        let grafted : Path := {state := suffixPath.state, moves := graftMoves title.moves suffixPath.moves}
        if accept grafted (titleMoveCount + suffixCut) then
          priority.ownWon.set true
          if titleIdx == group.minIdx then return some grafted
          best := some (titleIdx, grafted)
          break
    if let some deps := reads then
      let inputs := deps.needed.toList.map fun slot => (slot, state.regs.read slot)
      failed := failed.push (state.names, inputs)
  return best.map (·.2)

/-- Jobs are enqueued in priority order, so the first success for each task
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

private def transferWaveSize : Nat := 16

structure TransferRequest where
  plans : List (List Observation)
  accept : Path → Nat → Bool
  titleStateOnly : Bool

/-- Share donor replays, title groups and a block table with barriers at every
requested goal. Extra barriers just execute more individual instructions. -/
def transferPlansIO (p : Program) (g : Graph) (db : Corpus) (requests : Array TransferRequest) :
    IO (Array (Option Path)) := do
  if requests.isEmpty || db.titles.isEmpty then return Array.mkArray requests.size none
  let sites := requests.map fun r => r.plans.flatten.map (·.cursor)
  let blocks := compileScan p g {} sites.toList.flatten
  let groups := groupTitles p db.titles
  let cache := donorRuns p {} db
  let sources ← sites.mapM fun goals =>
    IO.asTask (IO.lazyPure fun _ => planInputs db cache goals fun entry run => (entry,run.tape.toList))
  let donors ← sources.mapM fun job => IO.wait job >>= IO.ofExcept
  let mut winners := Array.mkArray requests.size (none : Option Path)
  let mut base := 0
  repeat
    let mut jobs := #[]
    for (request, i) in requests.zipWithIndex do
      if winners[i]!.isSome then continue
      let batch := donors[i]!.extract base (base + transferWaveSize)
      let flags ← batch.mapM fun _ => IO.mkRef false
      for ((donor, flag), j) in (batch.zip flags).zipWithIndex do
        let job ← IO.asTask (transferDonor p g blocks groups request.plans request.accept
          request.titleStateOnly donor ⟨flags.extract 0 j, flag⟩)
        jobs := jobs.push (i, job)
    if jobs.isEmpty then break
    winners ← awaitEntryWave winners jobs
    base := base + transferWaveSize
  return winners

private def titleBefore (p : Program) (run : InputRun) : Option Path := do
  let (.enter _,1) :: moves := run.start.path.moves | none
  return ⟨← replay p {names := run.start.path.state.names} (expand moves),moves⟩

private def readsOnlyTitle : Expr → Bool
  | .lit _ => true
  | .read r => r.bank == .g
  | .bin _ a b => readsOnlyTitle a && readsOnlyTitle b

/-- Follow legal instructions until an interrupt or natural title return. -/
private def firstTitle (p : Program) (start : Path) : Option Path :=
  let stop := continueRankedFork p start (interrupt := true)
  if stop.state.cursor.isNone then some stop else none

def certifiedInputRuns (p : Program) : Array InputRun :=
  (inputRuns p {} segmentTapes).runs

/-- Replay observed inputs from alternate title inventories. Prefer inventories
satisfying rare promotion conjuncts while retaining the requested predicate. -/
def guardedEntry (p : Program) (graph : Graph) (db : Corpus) (entry : Nat)
    (goal : Expr × Bool) (profiles : Thunk (Array InputRun)) : Option Path := Id.run do
  unless readsOnlyTitle goal.1 do return none
  let eligible := fun (t : Path) => (goal.1.eval t.state.regs != 0) == goal.2
  let opens := fun (t : Path) => (t.step p (.enter entry)).isSome
  if db.titles.any (fun t => eligible t && opens t) then return none
  let some rule := p.promotions.find? fun rule =>
    (p.entries[entry]!).guard.eval (Store.write [] p.mode rule.mode) != 0 | return none
  let terms := conjuncts rule.guard
  let score := fun (t : Path) => terms.map (fun e => e.eval t.state.regs != 0)
  -- Queue each promotion signature once, retaining its first legal witness.
  let mut seen : Std.HashSet (List Bool) := {}
  let mut todo := #[]
  for title in db.titles do
    unless eligible title do continue
    let key := score title
    unless seen.contains key do
      seen := seen.insert key
      todo := todo.push (key,title)
  let weight := terms.map fun term =>
    (db.titles.size + 1) / (1 + (todo.filter (fun t => term.eval t.2.state.regs != 0)).size)
  let rank := fun (key : List Bool) => (key.zip weight).foldl (fun n (ok,w) => if ok then n+w else n) 0
  -- Replacing the start discards donor history. Identical entry/tape pairs
  -- induce exactly the same scan at every candidate title.
  let mut donors := #[]
  let mut known : Std.HashSet (Nat × List (Cursor × Array Action)) := {}
  if todo.isEmpty then return none
  for donor in profiles.get do
    let (.enter i,_) :: _ := donor.start.path.moves | continue
    let key := (i,donor.tape.toList)
    unless known.contains key do
      known := known.insert key
      donors := donors.push donor
  while !todo.isEmpty do
    let (_,title) := todo[0]!
    todo := todo.extract 1 todo.size
    for donor in donors do
      let some run := fromTitle p title {} donor | continue
      let (_,_,titles) := scanInputsCore p graph {} run false false none false none true
      for next in titles do
        unless eligible next do continue
        if opens next then return some next
        let key := score next
        unless seen.contains key do
          seen := seen.insert key
          todo := todo.push (key,next)
    todo := todo.qsort fun a b => rank a.1 > rank b.1
  return none

/-- Candidate save observations for `savedEntry`, used to precompute shared phases. -/
def savedEntryGoals (p : Program) (graph : Graph) (db : Corpus)
    (entry : Nat) (goal : Observation) : Array Observation := Id.run do
  let conditions := goal.branch.toList ++ goal.scope.toList
  let slots := (conditions.flatMap (fun (e,_) => readSlots e)).eraseDups
  if slots.isEmpty then return #[]
  let some start := p.entries[entry]? | return #[]
  unless graph.nodes.any (fun n => n.pos.scene == start.scene && schoolTransfer p n.pos false) do return #[]
  let titles := db.titles.filter fun t => (t.step p (.enter entry)).isSome
  let mut out := #[]
  for node in graph.nodes do
    unless schoolTransfer p node.pos true do continue
    let pairs := saveSlots p node.pos
    unless slots.all (fun k => (pairs.lookup k).isSome) do continue
    let ready := fun (t : Path) =>
      let locals := pairs.map fun (src,dst) => (src,t.state.regs.read dst)
      conditions.all fun (e,b) => (e.eval locals != 0) == b
    if titles.any ready then continue
    out := out.push {goal with cursor := node.pos, action := some .advance}
  return out

/-- Try the consumer's tests on the school locals immediately before archiving
them. The original consumer still checks the save, load and full history. -/
def savedEntry (p : Program) (graph : Graph) (cg : CallGraph) (db : Corpus)
    (entry : Nat) (goal : Observation) (phaseCache : PhaseCache := {}) : IO (Option Path) := do
  let conditions := goal.branch.toList ++ goal.scope.toList
  let slots := (conditions.flatMap (fun (e,_) => readSlots e)).eraseDups
  if slots.isEmpty then return none
  let some start := p.entries[entry]? | return none
  unless graph.nodes.any (fun n => n.pos.scene == start.scene && schoolTransfer p n.pos false) do return none
  let titles := db.titles.filter fun t => (t.step p (.enter entry)).isSome
  let mut candidates : Array (Observation × (Path → Nat → Bool)) := #[]
  for node in graph.nodes do
    unless schoolTransfer p node.pos true do continue
    let pairs := saveSlots p node.pos
    unless slots.all (fun k => (pairs.lookup k).isSome) do continue
    let ready := fun (t : Path) =>
      let locals := pairs.map fun (src,dst) => (src,t.state.regs.read dst)
      conditions.all fun (e,b) => (e.eval locals != 0) == b
    if titles.any ready then continue
    let save := {goal with cursor := node.pos, action := some .advance}
    let accept := fun (path : Path) (_ : Nat) =>
      (firstTitle p path).any fun t => ready t && (t.step p (.enter entry)).isSome
    candidates := candidates.push (save, accept)
  let searches ← candidates.mapM fun (save, accept) =>
    newEntrySearch p graph cg [save] titles #[] {} false accept phaseCache
  for tierBudget in [100000, 500000, 5000000] do
    for search in searches do
      let some path ← search tierBudget | continue
      return firstTitle p path
  return none

private def titlePredicates (g : Graph) : Array Expr := Id.run do
  let mut predicates := #[]
  for node in g.nodes do
    let .test e _ := node.ins.op | continue
    for pred in (conjuncts e).flatMap disjuncts do
      if readsOnlyTitle pred && !predicates.contains pred then predicates := predicates.push pred
  return predicates

/-- An increment can move two inventories on the same side of a test to
different outcomes on the next entry. Keep counter values up through the
largest tested literal and one class above it. -/
private def titleCounters (tests : Array Expr) : Array (Slot × Int) := Id.run do
  let mut upper : Std.HashMap Slot Int := {}
  for e in tests do
    let .bin _ (.read k) (.lit n) := e | continue
    if n > 1 then upper := upper.insert k (max (upper[k]?.getD n) n)
  return upper.toList.toArray

/-- Reuse input profiles at observed guarded menus, then compose actual save
producers and consumers. Choose the longest observed consumer tape to retain
downstream decisions while the ordinary fork worklist explores its alternatives. -/
@[noinline] private def findMenuGoalPath (p : Program) (idx : Tags) (graph : Graph)
    (titleHistories : Array (Path × Choices)) (profiles : Array InputRun)
    (goal : Observation) (action : Action) : Option Path := Id.run do
  for (title, mem) in titleHistories do
    unless goal.scope.all (fun (e, b) => (e.eval title.state.regs != 0) == b) do continue
    for donor in profiles do
      unless donor.tape.contains goal.cursor do continue
      let some run := fromTitle p title mem donor | continue
      let (stop, _, _) := scanInputs p graph idx run {} false false (some goal) (trackCoverage := false)
      unless goal.matches stop.path.state action do continue
      let some next := stop.path.step p action | continue
      return some next
  return none

@[noinline] private def collectArchiveStarts (p : Program) (idx : Tags) (graph : Graph)
    (profiles : Array InputRun) (consumer : InputRun) (base : Path) (mem : Choices) : Array InputRun := Id.run do
  let mut archives : Std.HashSet Store := {}
  let mut starts := #[]
  for donor in profiles do
    let some archive := donor.saved | continue
    if archives.contains archive then continue
    let some run := fromTitle p base mem donor | continue
    let (endSchool, _, _) := scanInputs p graph idx run {} false (trackCoverage := false)
    unless endSchool.path.state.cursor.isNone && archive.all (fun (r, v) => endSchool.path.state.regs.read r == v) do continue
    let some schoolMem := titleHistory p endSchool.path | continue
    let some story := fromTitle p endSchool.path schoolMem consumer | continue
    archives := archives.insert archive
    starts := starts.push story
  return starts

@[noinline] private def collectFreshConsumerRuns (p : Program) (db : Corpus) (offset : Nat)
    (consumer : InputRun) (predicates : Array Expr) (counters : Array (Slot × Int))
    (consumed : Std.HashSet (List Int × Nat × Bool)) :
    Array InputRun × Std.HashSet (List Int × Nat × Bool) := Id.run do
  let mut consumed := consumed
  let mut fresh := #[]
  let (.enter i, _) :: _ := consumer.start.path.moves | return (fresh, consumed)
  for t in [offset:db.titles.size] do
    let title := db.titles[t]!
    unless (title.step p (.enter i)).isSome do continue
    let counts := counters.toList.map fun (k, upper) => min (upper + 1) (title.state.regs.read k)
    let mut novel := false
    for i in [:predicates.size] do
      let feature := (counts, i, predicates[i]!.eval title.state.regs != 0)
      unless consumed.contains feature do
        novel := true
        consumed := consumed.insert feature
    unless novel do continue
    let some mem := titleHistory p title | continue
    if let some run := fromTitle p title mem consumer then fresh := fresh.push run
  return (fresh, consumed)

private def crossEntryInputs (p : Program) (idx : Tags) (graph : Graph) (initial : Corpus)
    (profiles : Array InputRun) (atMenus : Array Observation) : IO Corpus := do
  let mut db := initial
  let titleHistories := initial.titles.filterMap fun title =>
    (titleHistory p title).map fun mem => (title, mem)
  for goal in atMenus do
    let action := goal.action.getD .advance
    if (db.atSite goal.cursor).any (fun path => goal.matches path.state action) then continue
    if let some next := findMenuGoalPath p idx graph titleHistories profiles goal action then
      db ← IO.ofExcept (db.add p idx next)
  let mut loads : Std.HashMap Cursor InputRun := {}
  for run in profiles do
    let some pos := run.start.path.state.cursor | continue
    if run.loaded && (loads[pos]?).all (fun prev => prev.tape.size < run.tape.size) then
      loads := loads.insert pos run
  let scan := scanWith p idx graph (compileScan p graph idx)
  let predicates := titlePredicates graph
  let counters := titleCounters predicates
  for (_, consumer) in loads do
    let some base := titleBefore p consumer | continue
    let some mem := titleHistory p base | continue
    let mut starts := collectArchiveStarts p idx graph profiles consumer base mem
    -- Replay on newly witnessed outcomes of source tests over persistent registers. A
    -- fresh predicate outcome after another award can enable the next ending.
    let mut consumed : Std.HashSet (List Int × Nat × Bool) := {}
    let mut offset := 0
    repeat
      let (fresh0, nextConsumed) := collectFreshConsumerRuns p db offset consumer predicates counters consumed
      consumed := nextConsumed
      let fresh := starts ++ fresh0
      starts := #[]
      offset := db.titles.size
      if fresh.isEmpty then break
      db ← expandRuns p idx scan db fresh (fun _ => false)
  exploreStats "Cross-entry inputs" initial db
  return db

/-- Forward intraprocedural reachability is used only to rank search seeds.
Calls may return and retries are left to concrete execution. -/
private def localGuards (p : Program) (target : Cursor) : Array (Cursor × Expr × Bool) := Id.run do
  let some sc := p.findScene? target.scene | return #[]
  let code := sc.code
  let mut reaches := (Array.mkArray (target.pc+1) false).set! target.pc true
  let mut guards := #[]
  for offset in [:target.pc] do
    let pc := target.pc-1-offset
    let falls := reaches[pc+1]!
    let possible := match code[pc]!.op with
      | .go dst => pc < dst && reaches[dst]?.getD false
      | .test _ dst => falls || (pc < dst && reaches[dst]?.getD false)
      | .jump .. | .ret | .returnmenu => false
      | _ => falls
    if let .test e dst := code[pc]!.op then
      let other := pc < dst && reaches[dst]?.getD false
      if falls != other then guards := guards.push (⟨sc.id,pc⟩,e,falls)
    reaches := reaches.set! pc possible
  return guards

/-- Keep the continuation which actually reached a guarding test, and try it
after a different history at a shared input. Prefer a prefix which already has
the needed guard value and agrees on the remaining story registers. -/
private def bridgeGuard (p : Program) (graph : Graph) (db : Corpus) (donor : Path)
    (e : Expr) (polarity : Bool) (goal : Observation) : Option Path := Id.run do
  let mut tape : InputTape := {}
  let mut decisions := []
  let mut state : State := {names := donor.state.names}
  for (a,count) in donor.moves.reverse do
    let mut remaining := count
    while remaining > 0 do
      if a matches .enter _ then
        tape := {}
        decisions := []
      if (a matches .choose _ | .answer _) then
        let some pos := state.cursor | return none
        decisions := (pos,state,tape)::decisions
        tape := tape.insert pos ((tape[pos]?.getD #[]).push a)
      -- Only a run of advances inside narration can skip its leaf. Every other
      -- input, including an advance over a write or test, executes once.
      let room := if a == .advance then (state.cursor.map (p.narrationRoom ·)).getD 0 else 0
      let n := min remaining room
      if n > 0 then
        state := state.afterNarrations state.cursor.get! n
        remaining := remaining-n
        continue
      let some next := transition p state a | return none
      state := next
      remaining := remaining-1
  for (pos,s,played) in decisions do
    if (e.eval s.regs != 0) == polarity then continue
    let sLookup := s.regs.foldl (fun m (k,v) => m.insertIfNew k v) ({} : Std.HashMap Slot Int)
    let mut best := none
    let mut distance := 0
    for point in db.pool[pos]?.getD #[] do
      let t := point.path.state
      unless t.stack == s.stack && (e.eval t.regs != 0) == polarity do continue
      -- First-wins lookup matches `Store.read`; count every original row so
      -- repeated slots, zeros and ties keep the old distance exactly.
      let tLookup := t.regs.foldl (fun m (k,v) => m.insertIfNew k v) ({} : Std.HashMap Slot Int)
      let missing := s.regs.foldl (fun n (k,v) => if tLookup.getD k 0 != v then n+1 else n) 0
      let extra := t.regs.foldl (fun n (k,_) => if sLookup.getD k 0 == 0 then n+1 else n) 0
      let different := missing + extra
      if best.isNone || different < distance then
        best := some point
        distance := different
    let some point := best | continue
    let run : InputRun := {start := ⟨point.path,played,point.memory,{}⟩, tape}
    let (stop,_,_) := scanInputs p graph {} run {} false false (some goal) (trackCoverage := false)
    if goal.matches stop.path.state (.choose 0) then return some stop.path
  return none

/-- Two adjacent menus can share one compressed run of the same choice. Every
actual input step keeps its own cursor, tape and played prefix. -/
def bridgeRunTest : IO Unit := do
  let choices : Array Choice := #[⟨0,some 0⟩,⟨1,some 1⟩]
  let code := Code.flat #[
    ⟨10,.menu ⟨.f,0⟩ choices⟩,
    ⟨11,.menu ⟨.f,1⟩ choices⟩,
    ⟨12,.menu ⟨.f,2⟩ choices⟩,
    ⟨13,.returnmenu⟩]
  let p : Program := ⟨[Scene.mk 1 #[] code],#[⟨1,1,.lit 1⟩],⟨.g,0⟩,#[],#[]⟩
  let some entered := ({} : Path).step p (.enter 0) | throw (IO.userError "missing bridge entry")
  let some alt := entered.step p (.choose 0) | throw (IO.userError "missing alternate history")
  let some donor := (entered.step p (.choose 1)).bind (·.step p (.choose 1))
    | throw (IO.userError "missing repeated decision donor")
  let point : Checkpoint := ⟨alt,{},⟨0,0,0⟩,[]⟩
  let db : Corpus := {pool := ({} : Std.HashMap Cursor (Array Checkpoint)).insert ⟨1,1⟩ #[point]}
  let goal : Observation := ⟨⟨1,2⟩,some (.choose 0),none,none,0⟩
  let some path := bridgeGuard p (buildGraph p #[]) db donor (.read ⟨.f,0⟩) false goal
    | throw (IO.userError "bridge lost the second decision in one input run")
  unless path.state.cursor == some ⟨1,2⟩ do
    throw (IO.userError "bridge did not replay the alternate second decision")

/-- Search unseen physical menus from covered tests in the same scene. Each
accepted splice executes the real inputs again from its own reachable prefix. -/
def bridgeMenus (p : Program) (graph : Graph) (idx : Tags) (initial : Corpus) : IO Corpus := do
  let mut db := initial
  for m in gameMenus p do
    if db.choiceHits.contains (m.cursor,0) then continue
    let goal : Observation := ⟨m.cursor,some (.choose 0),none,none,0⟩
    let mut found := false
    for (pos,e,polarity) in localGuards p m.cursor do
      for donor in db.atSite pos do
        if (e.eval donor.state.regs != 0) == polarity then continue
        let some path := bridgeGuard p graph db donor e polarity goal | continue
        for i in [:m.choices.size] do
          let some next := path.step p (.choose i) | continue
          db ← IO.ofExcept (db.add p idx (continueRankedFork p next))
        found := true
        break
      if found then break
  exploreStats "Bridge menus" initial db
  return db

/-- Expand all physical arms for which the corpus already has a reachable
menu state. Each new continuation can expose further menus in any chapter. -/
private def forkMenus (p : Program) (idx : Tags) (initial : Corpus) : IO Corpus := do
  let menus := gameMenus p
  let mut db := initial
  repeat
    let old := db.choiceHits.size
    for menu in menus do
      let some points := db.pool[menu.cursor]? | continue
      let some point := points[0]? | continue
      for i in [:menu.choices.size] do
        if db.choiceHits.contains (menu.cursor,i) then continue
        let some next := point.path.step p (.choose i) | continue
        db ← IO.ofExcept (db.add p idx (continueRankedFork p next))
    if old == db.choiceHits.size then break
  exploreStats "Fork menus" initial db
  return db

/-- Explore input variations on the legally replayed starting corpus. -/
def inputCorpus (p : Program) (index : Tags) (graph : Graph) (initial : Corpus) : IO Corpus := do
  let profiles := inputRuns p index initial.traces
  let explored ← expandInputs p index graph initial profiles
  let profiles := inputRuns p index (explored.traces.extract initial.traces.size explored.traces.size) profiles
  let composed ← crossEntryInputs p index graph explored profiles.runs ((strategyInventories p).map (·.2))
  forkMenus p index (← bridgeMenus p graph index composed)

end Clannad.Verify
