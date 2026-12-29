import Clannad.Verify.SubEvent
import Clannad.PromptAnchor
import Clannad.CastDispatch
import Clannad.MenuOutcome
import Clannad.MenuPartition
import Clannad.MenuAvailability
import Clannad.AutoDag
import Clannad.MenuCycles
import Clannad.Hidden
import Clannad.Locale
import Clannad.Verify.Formula
import Clannad.Verify.MenuContinuations
import Clannad.Verify.Persistent
import Clannad.Verify.Task

namespace Clannad.Verify
open Solver Lean

private structure BranchVisit where
  prefixMoves : List Action
  action : Action
  arity : Nat

private def matchesStopCursor (stop : ArmStop) (cursor : Option Cursor) : Bool :=
  match stop with
  | .title => cursor.isNone
  | .cursors sites => cursor.any sites.contains
  | .scenes ids => cursor.any fun pos => ids.contains pos.scene

private def suffixAfterNarrations (suffix : Option (List Cursor)) (pos : Cursor) (count : Nat)
    (endingMarker : Option Cursor) : Option (List Cursor) := Id.run do
  let marker := endingMarker.filter fun m =>
    m.scene == pos.scene && pos.pc ≤ m.pc && m.pc < pos.pc+count
  let mut out := if marker.isSome then some [] else suffix
  if let some tail := out then
    let first := (marker.getD pos).pc
    out := some <| (List.range (pos.pc+count-first)).foldl
      (fun xs i => {pos with pc := first+i} :: xs) tail
  return out

/-- Consume only the suffix actually recorded after this reachable prefix. -/
private def savedArm (p : Program) (root : Path) (moves : Moves) (stop : ArmStop)
    (marker : Option Cursor) (throughStop : Bool) : Option (Arm × List BranchVisit) := Id.run do
  let mut state := FastState.ofState root.state p.sceneTable.slotTable
  let mut pathMoves := root.moves
  let mut armDecisions : List (Cursor × Nat) := []
  let mut suffix : Option (List Cursor) := none
  let mut visits := []
  let mut decisions := []
  for (a,n) in moves do
    let mut left := n
    while left > 0 do
      let reached := matchesStopCursor stop state.cursor
      if reached && !throughStop then
        return some (⟨⟨state.toState,pathMoves⟩,armDecisions,suffix⟩,visits)
      let some pos := state.cursor | return none
      if a == .advance then
        let boundary := if reached then 1 else stop.room pos left
        let skip := min boundary (p.narrationRoom pos)
        if skip > 0 then
          suffix := suffixAfterNarrations suffix pos skip marker
          state := {state with cursor := some ⟨pos.scene,pos.pc+skip⟩}
          pathMoves := push pathMoves .advance skip
          if reached then
            return some (⟨⟨state.toState,pathMoves⟩,armDecisions,suffix⟩,visits)
          left := left-skip
          continue
      let some ins := p.fetch pos | return none
      let arity := match ins.op with
        | .menu _ opts => opts.size
        | .dialog _ => 2
        | _ => 0
      if a == .interrupt || (a matches .enter _) then return none
      if arity > 0 then
        visits := ⟨decisions,a,arity⟩ :: visits
        decisions := a :: decisions
      let some nextState := state.execute p pos ins.op a | return none
      pathMoves := push pathMoves a
      if let .choose i := a then armDecisions := (pos,i)::armDecisions
      suffix := if marker == some pos then some [pos] else suffix.map (pos :: ·)
      state := nextState
      left := left-1
      if reached then
        return some (⟨⟨state.toState,pathMoves⟩,armDecisions,suffix⟩,visits)
  if !throughStop && matchesStopCursor stop state.cursor then
    return some (⟨⟨state.toState,pathMoves⟩,armDecisions,suffix⟩,visits)
  return none

private def cmpNameMode (a b : NameMode) : Ordering :=
  match a, b with
  | .steamDefault, .steamDefault => .eq
  | .steamDefault, .custom _ => .lt
  | .custom _, .steamDefault => .gt
  | .custom i, .custom j => compare i j

private def cmpAction (a b : Action) : Ordering :=
  match a, b with
  | .advance, .advance => .eq
  | .advance, _ => .lt
  | _, .advance => .gt
  | .interrupt, .interrupt => .eq
  | .interrupt, _ => .lt
  | _, .interrupt => .gt
  | .enter i, .enter j => compare i j
  | .enter _, _ => .lt
  | _, .enter _ => .gt
  | .choose i, .choose j => compare i j
  | .choose _, _ => .lt
  | _, .choose _ => .gt
  | .answer x, .answer y => compare x y

private def cmpMove (a b : Action × Nat) : Ordering :=
  match cmpAction a.1 b.1 with
  | .eq => compare a.2 b.2
  | other => other

private def cmpTrace (a b : Trace) : Ordering := Id.run do
  match cmpNameMode a.names b.names with
  | .eq =>
    let n := min a.moves.size b.moves.size
    for i in [:n] do
      match cmpMove a.moves[i]! b.moves[i]! with
      | .eq => pure ()
      | other => return other
    return compare a.moves.size b.moves.size
  | other => return other

private structure TraceIndex where
  sorted : Array (Nat × Trace)

private def TraceIndex.ofCorpus (corpus : Corpus) : TraceIndex :=
  let entries := corpus.traces.zipWithIndex.map fun (t, i) => (i, t)
  ⟨entries.qsort fun a b =>
    match cmpTrace a.2 b.2 with
    | .lt => true
    | .gt => false
    | .eq => a.1 < b.1⟩

private def normalizedRuns (runs : Array (Action × Nat)) : Bool := Id.run do
  for i in [:runs.size - 1] do
    if runs[i]!.1 == runs[i + 1]!.1 then return false
  return true

/-- All traces matching a normalized prefix form a single contiguous range in
lexicographic order. Return their suffixes in original corpus trace order. -/
private def TraceIndex.matchingSuffixes (idx : TraceIndex) (root : Path) :
    Option (Array Moves) := Id.run do
  let runs := root.moves.reverse.toArray
  unless normalizedRuns runs do return none
  let key : Trace := ⟨root.state.names, runs⟩
  let mut lo := 0
  let mut hi := idx.sorted.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if cmpTrace idx.sorted[mid]!.2 key == .lt then lo := mid + 1 else hi := mid
  let mut found : Array (Nat × Moves) := #[]
  let mut pos := lo
  while pos < idx.sorted.size do
    let (traceIdx, trace) := idx.sorted[pos]!
    match trace.afterPrefix root with
    | some suffix =>
      found := found.push (traceIdx, suffix)
      pos := pos + 1
    | none => break
  let ordered := found.qsort fun a b => a.1 < b.1
  return some (ordered.map Prod.snd)

def savedArms (p : Program) (corpus : Corpus) (root : Path) (stop : ArmStop)
    (marker : Option Cursor) (exhaustive := true) (throughStop := false)
    (traceIndex : Option TraceIndex := none) : R (Array Arm) := do
  let mut arms := #[]
  let mut unique : Std.HashSet (List Action) := {}
  let mut branches : Std.HashMap (List Action) (Std.HashSet Action × Nat) := {}
  let suffixes : Array Moves := match traceIndex.bind (·.matchingSuffixes root) with
    | some xs => xs
    | none => corpus.traces.filterMap (·.afterPrefix root)
  for suffix in suffixes do
    let some (arm,visits) := savedArm p root suffix stop marker throughStop | continue
    let key := visits.map (·.action)
    if unique.contains key then continue
    unique := unique.insert key
    arms := arms.push arm
    for visit in visits do
      let (seen,_) := branches[visit.prefixMoves]?.getD ({},0)
      branches := branches.insert visit.prefixMoves (seen.insert visit.action,visit.arity)
  if arms.isEmpty then
    throw "saved corpus is missing a completed arm from the shared checkpoint (no arm)"
  if exhaustive then
    let missing := branches.toList.filter fun (_,seen,arity) => seen.size != arity
    unless missing.isEmpty do
      let detail := missing.map (fun (_,seen,arity) => s!"{seen.size}/{arity}")
      throw s!"saved corpus is missing a completed arm from the shared checkpoint (options seen/arity: {String.intercalate ", " detail})"
  return arms

/-- Keep a real checker error next to the report row that swallowed it. A
candidate group note is explicitly labelled with its root position and is never
treated as this row's own error. -/
def hiddenMenuMessage (seen : Bool) (lastError : Option String)
    (groupNote : Option String := none) : String :=
  let message := if seen then "checked the downstream branches from a shared legal prefix"
    else appendLastError "no checked downstream comparison for this menu arm" lastError
  match groupNote with
  | some note => s!"{message} ({note})"
  | none => message

/-- Ordinary hidden menus read the arm-group error for their exact root
`(scene,line)`. The 6428 checkpoint is gated by the strategy inventory, so it
prefers that real failure reason when present. -/
def hiddenMenuLastError (groupErrors : Std.HashMap (Nat × Nat) (Option String))
    (strategyError : Option String) (scene line : Nat) : Option String :=
  let exact := groupErrors[(scene,line)]?.getD none
  if scene == 6428 then
    match strategyError with | some error => some error | none => exact
  else exact

/-- A nested menu cannot prove which same-scene group owns it. Report the
same-scene root positions instead of assigning one group's error to this row. -/
def hiddenMenuGroupNote (groupErrors : Std.HashMap (Nat × Nat) (Option String))
    (scene : Nat) : Option String :=
  let failures := groupErrors.toList.filterMap fun ((rootScene,line),error) =>
    if rootScene == scene then error.map fun message => (line,message) else none
  match failures with
  | [] => none
  | [(line,message)] => some s!"candidate group at {scene}:{line}: {message}"
  | entries => some <| "candidate groups " ++ String.intercalate ", "
      (entries.map fun (line,message) => s!"{scene}:{line}: {message}")

/-- A real ERROR outcome is a stronger, later failure than the last arm-replay
error, so the 6428 hidden menus must point at it first. -/
def strategyFailure (results : Array Finding) (fallback : Option String) : Option String :=
  match results.find? (·.status == "ERROR") with
  | some row => some row.message
  | none => fallback

/-- Keep a real checker error next to the report row that swallowed it. -/
def strategyGate (results : Array Finding) (empty : Bool) (lastError : Option String := none) :
    Array Finding × Bool :=
  let results := if results.isEmpty then
    let message := "no checked strategy fork with the required inventory"
    #[false,true].map fun i => finding "hiddenOutcome"
      (s!"6429/light/{!empty && i}/meeting/{i}" ++ (if empty then "/empty" else ""))
      "EVIDENCE_GAP" (appendLastError message lastError) none
    else results
  (results,results.all (·.status == "PASS"))

/-- Replay the current playthrough and compare the guide's event and incoming
branch with the actual durable flag write, inventory debit and subsequent meeting. -/
def lightOutcome (p : Program) (c : Catalog) (book : Array Guide.Section) (path : Path)
    (sc : Nat) (spent : Bool) (met := spent) : R Nat := do
  let (flagLine,orbLine,meetingLine) := if sc == 6429 then
    (413,414,543) else (321,322,463)
  let flag ← atLine p sc flagLine
  let orb ← atLine p sc orbLine
  let meeting ← atLine p sc meetingLine
  let #[(chapter,binding)] := book.flatMap (fun ch =>
    ((ch.lightOutcomes.getD #[]).filter (·.scene == sc)).map (ch,·))
    | throw s!"expected one light outcome binding for scene {sc}"
  let arm := binding.armId
  let id := binding.cardId
  unless chapter.edges.any (fun e => e.fromId == arm && e.to == id) do
    throw s!"missing declared light outcome {arm} → {id}"
  let some card := c.nodes[id]? | throw s!"missing light event {id}"
  let sites := (c.goals[id]?.getD #[]).map (mappedSite c card)
  unless sites.size == 1 && sites[0]!.site.cursor == orb do
    throw s!"{id} does not identify the inventory write at {sc}:{orbLine}"
  let some branch := c.nodes[arm]? | throw s!"missing light condition outcome {arm}"
  let guards := (c.goals[arm]?.getD #[]).map (mappedSite c branch)
  let mut s : State := {names := path.state.names}
  let mut mem := ({} : Choices)
  let mut events := (#[] : Array Nat)
  let watched := #[flag,orb,meeting] ++ guards.map (·.site.cursor)
  let mut steps := 0
  for (a,count) in path.moves.reverse do
    steps := steps+count
    let mut left := count
    while left > 0 do
      if a == .advance then
        if let some pos := s.cursor then
          let room := min left (p.narrationRoom pos)
          if room > 0 then
            let n := watched.foldl (fun n pc => PackedReplay.before pos pc n) room
            if n > 0 then
              s := s.afterNarrations pos n
              left := left-n
              continue
      let some t := transition p s a | throw "illegal action in hidden outcome witness"
      if a matches .enter _ then events := #[]
      if guards.any (fun g => g.matches s a mem) then events := events.push 0
      if s.cursor == some flag then
        unless s.regs.read ⟨.g,32⟩ == 0 && t.regs.read ⟨.g,32⟩ == 1 do throw "missing persistent spend flag"
        events := events.push 1
      if s.cursor == some orb then
        unless sites[0]!.matches s a mem && s.regs.read ⟨.g,0⟩ > 0 &&
            t.regs.read ⟨.g,0⟩ == s.regs.read ⟨.g,0⟩ - 1 do throw s!"{id}: missing orb debit"
        events := events.push 2
      if s.cursor == some meeting then
        unless s.regs.read ⟨.f,29⟩ == 0 && t.regs.read ⟨.f,29⟩ == 1 do throw "missing meeting event"
        events := events.push 3
      mem := recordChoice p mem s a
      s := t
      left := left-1
  unless s == path.state && events == ((if spent then #[0,1,2] else #[]) ++ (if met then #[3] else #[])) do
    throw s!"{id}: wrong downstream events on the replay"
  return steps

def outcomeFinding (p : Program) (c : Catalog) (book : Array Guide.Section) (path : Path)
    (sc : Nat) (spent : Bool) (met := spent) : Finding :=
  let key := s!"{sc}/light/{spent}/meeting/{met}"
  match lightOutcome p c book path sc spent met with
  | .ok steps => finding "hiddenOutcome" key "PASS"
      "verified the event card against both inventory writes and the meeting" (some steps)
  | .error msg => finding "hiddenOutcome" key "ERROR" msg none

/-- The physical debit, flag and meeting must all occur in the current
playthrough. An existing G32 from a previous entry cannot qualify a guide error. -/
def spendSequence (p : Program) : R (List Observation) := do
  let changed := fun sc line reg (before : Expr) => do
    let pos ← atLine p sc line
    let some (.set k value) := (p.fetch pos).map Instr.op | throw "missing source write"
    unless k == reg do throw "wrong register at light outcome"
    let expected := if k == ⟨.g,0⟩ then Expr.bin .sub (.read k) (.lit 1) else .lit 1
    return Observation.mk pos (some .advance) none (some (.bin .and before (.bin .eq value expected),true)) 0
  let once := fun k => Expr.bin .eq (.read k) (.lit 0)
  return [← changed 6729 321 ⟨.g,32⟩ (once ⟨.g,32⟩),
    ← changed 6729 322 ⟨.g,0⟩ (.bin .gt (.read ⟨.g,0⟩) (.lit 0)),
    ← changed 6729 463 ⟨.f,29⟩ (once ⟨.f,29⟩)]

private def inCurrentRun (p : Program) (goals : List Observation) (path : Path) : Bool :=
  let moves := expand path.moves
  let run := moves.reverse.takeWhile (fun a => !(a matches .enter _))
  checkCertificate p goals ⟨path.state.names,moves.take (moves.length-run.length),run.reverse,path.state⟩

def secondLightFinding (p : Program) (c : Catalog) (book : Array Guide.Section) (db : Corpus) : Finding := Id.run do
  let gap := fun msg => finding "hiddenOutcome" "6729/light/true/meeting/true" "EVIDENCE_GAP" msg none
  let .ok goals := spendSequence p | return gap "missing source mapping for the second debit and meeting"
  for (path,_hit) in db.atSiteHits goals.getLast!.cursor do
    let some next := path.step p .advance | continue
    if inCurrentRun p goals next then return outcomeFinding p c book next 6729 true true
  return gap "no checked second light debit and meeting in the current run"

def watchLight (p : Program) (idx : Tags) : Tags := Id.run do
  let .ok goals := spendSequence p | return idx
  let pos := goals.getLast!.cursor
  return idx.withSites (idx.sites.insert pos (idx.sites[pos]?.getD #[]))

def strategyInventories (p : Program) : Array (Bool × Observation) := Id.run do
  let .ok pos := atLine p 6428 4542 | return #[]
  return #[false,true].map fun empty =>
    let guard := Expr.bin .and (.bin .eq (.read ⟨.g,2⟩) (.lit 1))
      (.bin .and (.bin .eq (.read ⟨.g,32⟩) (.lit 0))
        (.bin (if empty then .eq else .gt) (.read ⟨.g,0⟩) (.lit 0)))
    (empty,⟨pos,some (.choose 0),none,some (guard,true),0⟩)

private def savedLightArms (p : Program) (db : Corpus) (root : Path)
    (traceIndex : Option TraceIndex := none) : R (Array Path) := do
  let joinPoint ← atLine p 6429 569
  let arms ← savedArms p db root (.cursors [joinPoint]) none false true traceIndex
  [0,1].toArray.mapM fun i => do
    let some arm := arms.find? (fun a => a.decisions.getLast?.map Prod.snd == some i &&
      (checkLightArm root a.path i).isOk) | throw "missing strategy arm in saved corpus"
    return arm.path

structure Downstream where
  groups : Std.HashSet (Nat × Nat) := {}
  seen : Std.HashSet (Cursor × Nat) := {}
  strategies : Std.HashMap Bool (Array Finding) := {}
  second : Option Finding := none
  partners : Std.HashMap String (Array Nat) := {}
  deriving Inhabited

-- Discovery checks try checkpoints in append order. A successful arm remains
-- first after earlier jobs append traces. Retry misses on the grown corpus.
private abbrev ArmJob (α : Type) := Corpus → IO (Corpus × α)

private def schedule {α : Type} (p : Program) (discover : Option Tags) (initial : Corpus)
    (check : Corpus → α × Array Path) : IO (ArmJob α) := do
  let some idx := discover | do
    let job ← IO.asTask (IO.lazyPure fun _ => (check initial).1)
    return fun db => do return (db, ← IO.wait job >>= IO.ofExcept)
  let job ← IO.asTask (IO.lazyPure fun _ => check initial)
  return fun db => do
    let candidate ← IO.wait job >>= IO.ofExcept
    let (result, arms) := if candidate.2.isEmpty && db.traces.size > initial.traces.size then
        check db
      else candidate
    let (db, _) ← indexPathBatch p idx (fun _ => false) db arms
    return (db, result)

/-- Keep the original replay diagnostics ahead of any static rejection.
The same source binding must identify the positive guard and its debit. -/
private def lightBinding (p : Program) (c : Catalog) (book : Array Guide.Section)
    (d : HiddenOutcome.Day) : Bool := Id.run do
  let #[pair] := book.flatMap (fun ch =>
    ((ch.lightOutcomes.getD #[]).filter (·.scene == d.scene)).map (ch,·)) | return false
  let (chapter,b) := pair
  let (flag,orb,meet) := if d.scene == 6429 then (413,414,543) else (321,322,463)
  let #[arm] := sitesFor c b.armId | return false
  let #[card] := sitesFor c b.cardId | return false
  return chapter.edges.any (fun e => e.fromId == b.armId && e.to == b.cardId) &&
    (atLine p d.scene flag).toOption == some (d.atPc d.flag) &&
    (atLine p d.scene orb).toOption == some (d.atPc (d.flag+1)) &&
    (atLine p d.scene meet).toOption == some (d.atPc d.meet) &&
    arm == {id := b.armId,site := {cursor := d.atPc d.gate,branch := some (HiddenOutcome.positive,true)}} &&
    card == {id := b.cardId,site := {cursor := d.atPc (d.flag+1)}}

def hiddenErrors (p : Program) (graph : Graph) (c : Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) (needMenus needStrategy needLights : Bool) : Array Finding := Id.run do
  let mut errors := #[]
  if needStrategy && !(HiddenOutcome.strategy p &&
      (atLine p 6428 4542).toOption == some ⟨6428,1398⟩ &&
      (atLine p 6429 569).toOption == some ⟨6429,206⟩ &&
      lightBinding p c book HiddenOutcome.first) then
    for empty in [true,false] do
      for row in (strategyGate #[] empty).1 do
        errors := errors.push (finding "hiddenOutcome" row.id "ERROR"
          "uncertified strategy dispatch, light binding or meeting" none)
  if needLights && !(HiddenOutcome.second p && lightBinding p c book HiddenOutcome.wish) then
    errors := errors.push (finding "hiddenOutcome" "6729/light/true/meeting/true" "ERROR"
      "uncertified wish, light binding or meeting" none)
  if needMenus then
    for (sc,line,pc,q,paths) in SubEvent.bindings p do
      let key := scriptKey sc line
      if table.bindings.any (·.scriptMenuId == key) then
        unless (atLine p sc line).toOption == some ⟨sc,pc⟩ && paths && SubEvent.check p graph q do
          errors := errors.push (finding "hiddenMenu" key "ERROR"
            "uncertified optional event or divergent continuation" none)
    let obs := localObservers c
    for j in localJoins do
      let key := scriptKey j.position.1 j.position.2
      if (table.hidden.any (·.scriptMenuId == key) || table.bindings.any (·.scriptMenuId == key)) &&
          !localBinding p graph obs table j then
        errors := errors.push (finding "hiddenMenu" key "ERROR"
          "uncertified local join or observable register difference" none)
    for m in table.bindings do
      if (m.variants.isSome || m.scriptMenuId == scriptKey 6430 4376) && !partnerBinding p c m then
        errors := errors.push (finding "partner" m.scriptMenuId "ERROR"
          "uncertified final shot roster or route dispatch" none)
  return errors

structure DownstreamJobs where
  errors : Array Finding
  db : Corpus
  cache : Downstream
  requires6428 : Bool
  strategy : Cursor
  needMenus : Bool
  table : Guide.Menus
  p : Program
  groupJobs : Array ((Nat × Nat) × ArmJob (R (Array (Cursor × Nat))))
  strategyJobs : Array (Bool × ArmJob (Array Finding × Option String))
  secondJob : Option (ArmJob Finding)
  partnerJobs : Array (String × Guide.Variant × ArmJob (Array Nat))

private def checkGroup (paths : Array Path) (check : Path → R (Array Arm)) (saved : Bool) :
    R (Array (Cursor × Nat)) × Array Path := Id.run do
  let mut lastError := none
  for path in paths do
    match check path with
    | .error err =>
      if !saved || lastError.isNone || !err.startsWith "saved corpus is missing" then
        lastError := some err
    | .ok arms =>
      -- A same-root group supports all its decisions, even undisplayed ones.
      return (.ok (arms.flatMap fun arm => arm.decisions.toArray), arms.map (·.path))
  return (.error (lastError.getD "no reachable checkpoint candidates"), #[])

private def checkStrategy (p : Program) (c : Catalog) (book : Array Guide.Section)
    (paths : Array Path) (empty : Bool) (check : Path → R (Array Path)) :
    (Array Finding × Option String) × Array Path := Id.run do
  let mut lastError := none
  for path in paths do
    let regs := path.state.regs
    unless regs.read ⟨.g,2⟩ == 1 && regs.read ⟨.g,32⟩ == 0 &&
        (regs.read ⟨.g,0⟩ == 0) == empty do continue
    match check path with
    | .error err => lastError := some err
    | .ok arms =>
      let mut results := #[]
      for (i,arm) in arms.toList.enum do
        let f := outcomeFinding p c book arm 6429 (!empty && i == 1) (i == 1)
        results := results.push {f with id := f.id ++ (if empty then "/empty" else "")}
      return ((results,lastError), arms)
  return ((#[], some (lastError.getD "no reachable checkpoint prefix carries this inventory")), #[])

private def staticChecks (p : Program) (graph : Graph) (c : Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) (needMenus needLights : Bool) : Thunk (Array Finding) := Thunk.mk fun _ =>
  let strategy := needLights || (needMenus && table.hidden.any fun m => (sceneId m.scene).toOption == some 6428)
  hiddenErrors p graph c book table needMenus strategy needLights

private def prepareDownstream (p : Program) (graph : Graph) (c : Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) (initial : Corpus) (needMenus needLights : Bool)
    (previous : Downstream) (discover : Option Tags) (errors : Thunk (Array Finding)) : IO DownstreamJobs := do
  let hidden := if needMenus then table.hidden else #[]
  let requiresScene := fun sc => hidden.any fun m => (sceneId m.scene).toOption == some sc
  let traceIndex := if discover.isSome then none else some (TraceIndex.ofCorpus initial)
  let replayArms : ArmReplay := if discover.isSome then (fun root stop marker => walkArms p root stop marker) else
    fun root stop marker => savedArms p initial root stop marker (traceIndex := traceIndex)
  let mut groups : Array ((Nat × Nat) × (Path → R (Array Arm))) := #[
    ((7500,1243),fun root => do
      let arms ← misaeArmsAt p root replayArms
      checkMisaeShrinkingQuiz p c table arms
      return arms),
    ((555,283),fun root => bookArmsAt p root replayArms)]
  for join in localJoins do
    groups := groups.push (join.position,fun path => do
      let next ← atLine p join.nextMenu.1 join.nextMenu.2
      let arms ← replayArms path (.cursors [next]) none
      localAgreement p graph c join arms
      return arms)
  let strategy ← IO.ofExcept (atLine p 6428 4542)
  let menus := gameMenus p
  let mut groupJobs := #[]
  for ((sc,line),check) in groups do
    if previous.groups.contains (sc,line) || !requiresScene sc then continue
    let pos ← IO.ofExcept (atLine p sc line)
    let job ← schedule p discover initial fun db => checkGroup (db.atSite pos) check discover.isNone
    groupJobs := groupJobs.push ((sc,line),job)
  let mut strategyJobs := #[]
  if needLights || requiresScene 6428 then
    for empty in [true,false] do
      let job ← if let some prev := previous.strategies[empty]? then
          pure (fun db => pure (db, prev, none))
        else schedule p discover initial fun db =>
          checkStrategy p c book (db.atSite strategy) empty fun path =>
            if discover.isSome then lightArmsAt p path (base := some graph) else savedLightArms p db path traceIndex
      strategyJobs := strategyJobs.push (empty, job)
  let secondJob ← if !needLights then pure none
    else if let some row := previous.second then pure (some (fun db => pure (db, row)))
    else some <$> schedule p discover initial (fun db => (secondLightFinding p c book db, #[]))
  let mut partnerJobs := #[]
  if needMenus then
    for m in table.bindings do
      for v in m.variants.getD #[] do
        let sc ← IO.ofExcept (sceneId m.scene)
        let key := m.scriptMenuId ++ "/" ++ v.id
        let proved := previous.partners[key]?.getD #[]
        let job ← if !proved.isEmpty then pure (fun db => pure (db, proved))
          else schedule p discover initial fun db => Id.run do
            let #[site] := menus.filter (fun x => x.cursor.scene == sc && exactOptions x.choices v.choices)
              | return (#[], #[])
            for path in db.atSite site.cursor do
              let .ok arms := partnerArmsAt p site v path replayArms | continue
              return (arms.map (·.decisions.head!.2), arms.map (·.path))
            return (#[], #[])
        partnerJobs := partnerJobs.push (key, v, job)
  return ⟨errors.get, initial, previous, requiresScene 6428, strategy, needMenus,
    table, p, groupJobs, strategyJobs, secondJob, partnerJobs⟩

/-- Launch read-only downstream leaf tasks without mutating `initial`.
All `IO.wait` calls are deferred to `joinDownstream` on the main thread. -/
def launchDownstream (p : Program) (graph : Graph) (c : Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) (initial : Corpus) (needMenus needLights : Bool)
    (previous : Downstream := {}) : IO DownstreamJobs :=
  prepareDownstream p graph c book table initial needMenus needLights previous none
    (staticChecks p graph c book table needMenus needLights)

@[noinline] private def appendHiddenMenuFindings (p : Program) (table : Guide.Menus)
    (cache : Downstream) (groupErrors : Std.HashMap (Nat × Nat) (Option String))
    (strategyError : Option String) (rows : Array Finding) : IO (Array Finding) := do
  let mut rows := rows
  for m in table.hidden do
    let sc ← IO.ofExcept (sceneId m.scene)
    let pos ← IO.ofExcept (atLine p sc m.menuLine)
    for opt in m.choices do
      let key := s!"{m.scriptMenuId}/{opt.index}"
      let seen := cache.seen.contains (pos, opt.index)
      let lastError := hiddenMenuLastError groupErrors strategyError sc m.menuLine
      let groupNote := if lastError.isNone && sc != 6428 then hiddenMenuGroupNote groupErrors sc else none
      rows := rows.push (finding "hiddenMenu" key
        (if seen then "PASS" else "EVIDENCE_GAP") (hiddenMenuMessage seen lastError groupNote) none)
  return rows

def joinDownstream (jobs : DownstreamJobs) : IO (Corpus × Downstream × Array Finding) := do
  let mut db := jobs.db
  let mut cache := jobs.cache
  let mut groupErrors : Std.HashMap (Nat × Nat) (Option String) := {}
  for (key, job) in jobs.groupJobs do
    let (next, result) ← job db
    db := next
    match result with
    | .ok opts =>
      cache := {cache with groups := cache.groups.insert key, seen := opts.foldl (·.insert ·) cache.seen}
    | .error err => groupErrors := groupErrors.insert key (some err)
  let mut rows := #[]
  let mut checkedStrategy := true
  let mut strategyError := none
  for (empty,job) in jobs.strategyJobs do
    let (next,results,localError) ← job db
    db := next
    if jobs.cache.strategies.contains empty then
      rows := rows ++ results
      continue
    let (groupRows, checked) := strategyGate results empty localError
    if strategyError.isNone then strategyError := strategyFailure results localError
    if checked then
      cache := {cache with strategies := cache.strategies.insert empty results}
    else checkedStrategy := false
    rows := rows ++ groupRows
  if checkedStrategy && jobs.requires6428 then
    cache := {cache with seen := (cache.seen.insert (jobs.strategy, 0)).insert (jobs.strategy, 1)}
  if let some job := jobs.secondJob then
    let (_,second) ← job db
    rows := rows.push second
    if second.status == "PASS" then cache := {cache with second := some second}
  if jobs.needMenus then
    rows ← appendHiddenMenuFindings jobs.p jobs.table cache groupErrors strategyError rows
    for (key, v, job) in jobs.partnerJobs do
      let (next, proved) ← job db
      db := next
      if !proved.isEmpty then cache := { cache with partners := cache.partners.insert key proved }
      for opt in v.choices do
        let rowKey := s!"{v.id}/{opt.index}"
        rows := rows.push (if proved.contains opt.index then
          finding "partner" rowKey "PASS"
            "checked the final shot and route dispatch" none
        else finding "partner" rowKey "EVIDENCE_GAP"
          "no checked dispatch from this roster" none)
  for err in jobs.errors do
    if let some i := rows.findIdx? (fun row => row.kind == err.kind && row.id == err.id) then
      if rows[i]!.status != "ERROR" then rows := rows.set! i err
    else rows := rows.push err
  return (db, cache, rows)

/-- Bind the static checks to one verification run, across all discovery passes. -/
def newDownstreamPass (p : Program) (graph : Graph) (c : Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) (discover : Option Tags) (needMenus needLights : Bool) :
    IO (Corpus → Downstream → IO (Corpus × Downstream × Array Finding)) := do
  let errors := staticChecks p graph c book table needMenus needLights
  return fun initial previous => do
    joinDownstream (← prepareDownstream p graph c book table initial needMenus needLights previous discover errors)

def downstream (p : Program) (graph : Graph) (c : Catalog) (book : Array Guide.Section)
    (table : Guide.Menus) (idx : Tags) (initial : Corpus) (discoverArms : Bool)
    (needMenus needLights : Bool) (previous : Downstream := {}) : IO (Corpus × Downstream × Array Finding) := do
  let run ← newDownstreamPass p graph c book table (if discoverArms then some idx else none) needMenus needLights
  run initial previous

/-- Verify the single choice step from a cached `EdgeStart` (or from a single
prefix replay when uncached) via `replayVisits`, matching `checkCertificate` by
`checkCertificate_of_once`. -/
private def menuChoiceTarget? (p : Program) (db : Corpus) (menu : Cursor) (index : Nat)
    (cached : Option EdgeStart := none) : Option (Trace × Hit × List Action × State) := do
  let hit ← db.choiceHits[(menu,index)]?
  let run ← db.traces[hit.trace]?
  let actions := run.slice hit.start hit.stop
  guard (actions == [.choose index])
  guard (validProfile p run.names && Epoch.sameRun.permits actions)
  let start ← match cached with
    | some edgeStart => some edgeStart.state
    | none => replay p {names := run.names} (run.slice 0 hit.start)
  let option : Observation := ⟨menu,some (.choose index),none,none,0⟩
  let (target, rem) ← replayVisits p start [option] actions
  guard rem.isEmpty
  return (run, hit, actions, target)

/-- The checked witness for one physical menu option: the exact interval that
the corpus recorded executing that option, extracted and replayed. Merely
booking a trace number, or a checkpoint at the menu that never chose this
option, is not evidence. Read mode therefore keeps unexecuted options as gaps. -/
def menuChoiceWitness? (p : Program) (db : Corpus) (menu : Cursor) (index : Nat)
    (cached : Option EdgeStart := none) : Option Certificate := do
  let (run, hit, actions, target) ← menuChoiceTarget? p db menu index cached
  return ⟨run.names, run.slice 0 hit.start, actions, target⟩

/-- The first return after a recorded menu option must pop exactly the caller
that was on the stack when the menu was presented. Only ordinary automatic
advances may occur in between: a retry-menu presentation, another player choice
or an interrupt cannot stand in for this option's own exit. This is a witness
for one recorded reachable run, not a claim about every eligible entry. -/
private def firstCallerReturn (p : Program) (depth : Nat) (caller : Cursor)
    (tail : List Cursor) (start : State) (steps : Nat) :
    List Action → Option (Cursor × Cursor × Nat)
  | [] => none
  | a :: rest =>
    if a != .advance then none else
    match start.cursor with
    | none => none
    | some site =>
      match transition p start a with
      | none => none
      | some next =>
        if next.stack.length < depth then
          match p.fetch site with
          | some ins =>
            if ins.op == .ret && next.cursor == some caller && next.stack == tail then
              some (site,caller,steps+1)
            else none
          | none => none
        else firstCallerReturn p depth caller tail next (steps+1) rest

/-- Replay the recorded continuation of one menu option until it returns to the
caller. The returned cursor pair is the return instruction and the caller. -/
def menuExitWitness? (p : Program) (db : Corpus) (menu : Cursor) (index : Nat) :
    Option (Cursor × Cursor × Nat) := do
  let cert ← menuChoiceWitness? p db menu index
  let some caller := cert.target.stack.head? | none
  let hit ← db.choiceHits[(menu,index)]?
  let trace ← db.traces[hit.trace]?
  let total := trace.moves.foldl (fun n (_,count) => n+count) 0
  guard (hit.stop ≤ total)
  firstCallerReturn p cert.target.stack.length caller cert.target.stack.tail
    cert.target 0 (trace.slice hit.stop total)

/-- First menus reachable without another input, plus the possibility of
returning to the caller without an input. Bit i names graph vertex i. -/
private structure FirstMenus where
  sites : Nat := 0
  returns : Bool := false
  deriving Inhabited, BEq

private def firstMenusAt (i : Nat) (node : Solver.Node) (table : Array FirstMenus) :
    FirstMenus :=
  let next := table[node.next]!
  let dest := table[node.dest]!
  match node.ins.op with
  | .menu .. => { sites := 1 <<< i }
  | .dialog .. | .returnmenu => {}
  | .ret => { returns := true }
  | .go .. | .jump .. => dest
  | .test .. => ⟨next.sites ||| dest.sites, next.returns || dest.returns⟩
  | .call .. =>
    -- Instantiate the callee's return only at this call's continuation.
    if dest.returns then ⟨dest.sites ||| next.sites, next.returns⟩ else dest
  | _ => next

/-- Evaluate all options together, in ascending automatic rank. Both test
successors and both parts of a call rank below the instruction. For other
programs (including recursive fixtures) a newly learned bit invalidates
already processed parents. Each bit can be added only once. -/
private def firstMenus (g : Solver.Graph) : Array FirstMenus := Id.run do
  let n := g.nodes.size
  let ranked := g.nodes.map fun node => AutoDag.weight AutoDag.certificate node.pos
  let mut queue := (Array.range n).qsort fun i j => ranked[i]! < ranked[j]!
  let mut pending := Array.mkArray n true
  let mut table := Array.mkArray (n+1) ({} : FirstMenus)
  let mut head := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    pending := pending.set! i false
    let summary := firstMenusAt i g.nodes[i]! table
    if summary != table[i]! then
      table := table.set! i summary
      for parent in g.pred[i]! do
        unless pending[parent]! do
          pending := pending.set! parent true
          queue := queue.push parent
  return table

/-- A structurally located first-decision loop option. The scan is over the VM
control flow, not a page list or a table of known menu ids. -/
structure LoopSite where
  menu : Cursor
  line : Nat
  index : Nat
  entry : Nat
  boundary : Nat
  deriving Inhabited, Repr

def directLoopSites (p : Program) (menus : Array GameMenu := gameMenus p) : Array LoopSite := Id.run do
  let g := Solver.buildGraph p #[]
  let table := firstMenus g
  let mut sites := #[]
  for m in menus do
    let some boundary := menuDispatchEnd? p m.cursor | continue
    for i in [:m.choices.size] do
      let some entry := menuOptionEntry? p m.cursor i | continue
      if table[g.vertex ⟨m.cursor.scene,entry⟩]!.sites.testBit (g.vertex m.cursor) then
        sites := sites.push ⟨m.cursor,m.line,i,entry,boundary⟩
  return sites

/-- Recorded first boundaries for one physical option, classified once while the
corpus was indexed. A truncated occurrence contributes no row. -/
def optionContinuations (db : Corpus) (menu : Cursor) (index : Nat) : Array MenuOutcome :=
  db.menuOutcomes[(menu,index)]?.getD #[]

private def parseOutcomeKind : String → Option String
  | "retry" => some "retry"
  | "conditional-retry" => some "conditional-retry"
  | "exit" => some "exit"
  | "advance" => some "advance"
  | _ => none

private def countShape (rows : Array MenuOutcome) (shape : MenuOutcomeShape) : Nat :=
  (rows.filter (·.shape == shape)).size

def judgeOutcome (declared : String) (rows : Array MenuOutcome) :
    String × String × Option Nat :=
  match parseOutcomeKind declared with
  | none => ("ERROR",s!"unknown declared outcome kind {declared}",none)
  | some kind =>
    let retries := countShape rows .retry
    let exits := countShape rows .exit
    let advances := countShape rows .advance
    let terminal := exits + advances
    let steps := rows[0]?.map (·.steps)
    let witness := if rows.size == 1 then "single replay witness"
      else s!"{rows.size} replay witnesses (existential coverage, not a universal claim)"
    let basis := s!"{witness}: {retries} retry, {exits} exit, {advances} advance"
    if rows.isEmpty then
      ("EVIDENCE_GAP","no recorded automatic continuation follows this option",none)
    else if kind == "retry" then
      if terminal > 0 then
        ("ERROR",s!"declared retry but {terminal} recorded continuation(s) leave the menu; {basis}",steps)
      else
        ("PASS",s!"declared retry; every recorded continuation returns to the same menu; {basis}",steps)
    else if kind == "conditional-retry" then
      if retries > 0 && terminal > 0 then
        ("PASS",s!"declared conditional-retry; both retry and terminal realizations observed; {basis}",steps)
      else if retries > 0 then
        ("EVIDENCE_GAP",s!"only retry realizations observed; no terminal witness for the conditional outcome; {basis}",steps)
      else if terminal > 0 then
        ("EVIDENCE_GAP",s!"only terminal realizations observed; no retry witness for the conditional outcome; {basis}",steps)
      else
        ("EVIDENCE_GAP",s!"no classified continuation for the conditional outcome; {basis}",steps)
    else if kind == "exit" then
      if retries > 0 then
        ("ERROR",s!"declared exit but {retries} recorded continuation(s) return to the menu; {basis}",steps)
      else if advances > 0 then
        ("ERROR",s!"declared exit but the continuation executes post-menu instructions (advance); {basis}",steps)
      else if exits > 0 then
        ("PASS",s!"declared exit; the continuation returns to the caller without post-menu instructions; {basis}",steps)
      else
        ("EVIDENCE_GAP",s!"no classified exit continuation; {basis}",steps)
    else
      if retries > 0 then
        ("ERROR",s!"declared advance but {retries} recorded continuation(s) return to the menu; {basis}",steps)
      else if exits > 0 && advances == 0 then
        ("ERROR",s!"declared advance but the continuation only performs the menu's terminal return; {basis}",steps)
      else if advances > 0 then
        ("PASS",s!"declared advance; the continuation executes post-menu instructions before returning to the caller; {basis}",steps)
      else
        ("EVIDENCE_GAP",s!"no classified advance continuation; {basis}",steps)

private structure ExpectedOutcome where
  scriptMenuId : String
  serial : String
  textId : String
  declaration : Option (Guide.Menu × Guide.Choice × Guide.Outcome) := none
  langs : Std.HashMap String String := {}
  deriving Inhabited

private def expectedKey (scriptMenuId serial : String) :=
  s!"{scriptMenuId}/{serial}"

private def expectedFromLocale (locale : Array LocaleOutcome) : Std.HashMap String ExpectedOutcome := Id.run do
  let mut rows : Std.HashMap String ExpectedOutcome := {}
  for row in locale do
    let key := expectedKey row.scriptMenuId row.serial
    let current := rows[key]?.getD
      ⟨row.scriptMenuId,row.serial,row.textId,none,{}⟩
    rows := rows.insert key {current with langs := current.langs.insert row.lang row.rendered}
  return rows

private def declarationCursor (p : Program) (menu : Guide.Menu) : Except String Cursor := do
  let scene ← sceneId menu.scene
  let pos ← atLine p scene menu.menuLine
  let some ins := p.fetch pos | throw s!"missing instruction for {menu.scriptMenuId}"
  let some (.menu _ opts) := some ins.op | throw s!"{menu.scriptMenuId}: expected a menu at {menu.scene}:{menu.menuLine}"
  unless menu.scriptMenuId == scriptKey scene menu.menuLine do
    throw s!"{menu.scriptMenuId}: declared menu id does not match {scriptKey scene menu.menuLine}"
  unless opts.size == menu.choices.size do
    throw s!"{menu.scriptMenuId}: declared {menu.choices.size} option(s), script has {opts.size}"
  return pos

private def optionFromDeclared (p : Program) (menu : Guide.Menu) (choice : Guide.Choice) :
    Except String (Cursor × Nat) := do
  let cursor ← declarationCursor p menu
  let some (.menu _ opts) := (p.fetch cursor).map Instr.op | throw "missing menu"
  let some opt := opts[choice.index]? | throw s!"option {choice.index} is out of range"
  let some serial := choice.serial.bind String.toNat? | throw "missing option serial"
  unless opt.serial == some serial do throw s!"serial {serial} does not match script option {choice.index}"
  return (cursor,choice.index)

private def localeText (row : ExpectedOutcome) (lang : String) : Option String :=
  row.langs[lang]?

private def localeMissing (allLangs : Std.HashSet String) (row : ExpectedOutcome) : Array String :=
  allLangs.toList.filter (fun lang => (localeText row lang).isNone) |>.toArray

private def localeBlank (allLangs : Std.HashSet String) (row : ExpectedOutcome) : Array String :=
  allLangs.toList.filter (fun lang =>
    match localeText row lang with
    | some text => text.trim.isEmpty
    | none => false) |>.toArray

/-- Bind every loaded language's exact rendered text to the reviewed vocabulary.
Unknown prose is an error rather than a guessed kind. -/
private def localeSemantics (allLangs : Std.HashSet String) (row : ExpectedOutcome)
    (declaredKind : String) : Except String (Array (String × String)) := do
  let mut found := #[]
  for lang in allLangs.toList do
    let some text := localeText row lang | throw s!"missing rendered outcome in {lang}"
    let some kind := Clannad.semanticOutcomeKind? row.serial declaredKind lang text
      | throw s!"unrecognized rendered outcome text in {lang}: {text}"
    found := found.push (lang,kind)
  return found

def menuOutcomeFindings (p : Program) (table : Guide.Menus) (db : Corpus)
    (locale : Array LocaleOutcome) (languages : Array String := #[])
    (certify : Bool := true) : Array Finding := Id.run do
  let mut rows := #[]
  let allLangs :=
    if languages.isEmpty then locale.foldl (fun s row => s.insert row.lang) ({} : Std.HashSet String)
    else languages.foldl (fun s lang => s.insert lang) ({} : Std.HashSet String)
  let expected := Id.run do
    let mut map := expectedFromLocale locale
    for menu in table.bindings do
      for choice in menu.choices do
        let some outcome := choice.outcome | continue
        let some serial := choice.serial | continue
        let key := expectedKey menu.scriptMenuId serial
        let row := map[key]?.getD ⟨menu.scriptMenuId,serial,outcome.textId.getD "",none,{}⟩
        map := map.insert key {row with declaration := some (menu,choice,outcome)}
    return map
  let contextOK := certify && Outcome.context p
  for (id,want) in expected.toList do
    let some (menu,choice,outcome) := want.declaration | do
      rows := rows.push (finding "menuOutcome" id "ERROR" s!"missing outcome declaration for {id}" none)
      continue
    let some declaredText := outcome.textId | do
      rows := rows.push (finding "menuOutcome" id "ERROR" "missing outcome textId" none)
      continue
    if declaredText != want.textId then
      rows := rows.push (finding "menuOutcome" id "ERROR"
        s!"outcome textId {declaredText} does not match locale binding {want.textId}" none)
      continue
    let missing := localeMissing allLangs want
    unless missing.isEmpty do
      rows := rows.push (finding "menuOutcome" id "ERROR"
        s!"locale outcome binding missing in {String.intercalate ", " missing.toList}" none)
      continue
    let blank := localeBlank allLangs want
    unless blank.isEmpty do
      rows := rows.push (finding "menuOutcome" id "ERROR"
        s!"locale outcome text is blank in {String.intercalate ", " blank.toList}" none)
      continue
    match optionFromDeclared p menu choice with
    | .error message =>
      rows := rows.push (finding "menuOutcome" id "ERROR" message none)
    | .ok (cursor,index) =>
      let rowsForOption := optionContinuations db cursor index
      let (status,message,steps) := judgeOutcome outcome.kind rowsForOption
      if certify && !(contextOK && Outcome.check p cursor index outcome.kind) then
        let reason := if contextOK then s!"uncertified {outcome.kind} at {cursor.scene}:{cursor.pc}#{index}"
          else "uncertified panel caller or room entry guard"
        let detail := if status == "ERROR" then s!"{reason}; VM: {message}" else reason
        rows := rows.push (finding "menuOutcome" id "ERROR" detail steps)
        continue
      let semanticError := fun text =>
        let text := if status == "ERROR" then s!"{text}; VM: {message}" else text
        finding "menuOutcome" id "ERROR" text none
      if allLangs.isEmpty then
        rows := rows.push (finding "menuOutcome" id status message steps)
      else
        match localeSemantics allLangs want outcome.kind with
        | .error text => rows := rows.push (semanticError text)
        | .ok semantics =>
          let kinds := (semantics.toList.map (·.2)).eraseDups
          let detail := String.intercalate ", " (semantics.toList.map fun (lang,kind) => s!"{lang}={kind}")
          if kinds.length != 1 then
            rows := rows.push (semanticError s!"locale outcome texts disagree: {detail}")
          else if kinds[0]! != outcome.kind then
            rows := rows.push (semanticError
              s!"rendered outcome text means {kinds[0]!} but declaration says {outcome.kind} ({detail})")
          else
            rows := rows.push (finding "menuOutcome" id status message steps)
  return rows.qsort fun a b => a.id < b.id

/-- Map a physical menu option to the guide nodes that display it. -/
private def optionNodes (p : Program) (table : Guide.Menus) :
    Std.HashMap (Cursor × Nat) (Array String) := Id.run do
  let mut map := {}
  for menu in table.bindings do
    let .ok cursor := declarationCursor p menu | continue
    for choice in menu.choices do
      match choice.nodeId with
      | some node =>
        map := map.insert (cursor,choice.index)
          ((map[(cursor,choice.index)]?.getD #[]).push node)
      | none => pure ()
  return map

private def nodeMenuParents (p : Program) (table : Guide.Menus) : Std.HashMap String Cursor := Id.run do
  let mut map := {}
  for menu in table.bindings do
    let .ok cursor := declarationCursor p menu | continue
    map := map.insert menu.parentId cursor
  return map

private def chapterDirectTargets (book : Array Guide.Section) : Std.HashMap String (Array String) := Id.run do
  let mut map := {}
  for chapter in book do
    for edge in chapter.edges do
      map := map.insert edge.fromId ((map[edge.fromId]?.getD #[]).push edge.to)
    for node in chapter.nodes do
      for jump in node.jumps do
        map := map.insert node.id ((map[node.id]?.getD #[]).push jump.target.nodeId)
  return map

private def chapterNodesAt (book : Array Guide.Section) : Std.HashMap (Nat × Nat) (Array String) := Id.run do
  let mut map := {}
  for chapter in book do
    for node in chapter.nodes do
      for point in (node.scriptPoints.getD #[]) do
        match (sceneId point.scene).toOption with
        | some scene =>
          map := map.insert (scene,point.line) ((map[(scene,point.line)]?.getD #[]).push node.id)
        | none => pure ()
  return map

/-- A chapter retry expression directly on this option or on a source position
from its own recorded automatic retry continuation. The target must resolve to
the same physical menu. -/
private def retryEvidence? (parents : Std.HashMap String Cursor)
    (optNodes : Std.HashMap (Cursor × Nat) (Array String))
    (targets : Std.HashMap String (Array String)) (nodesAt : Std.HashMap (Nat × Nat) (Array String))
    (site : LoopSite) (witness : Option MenuOutcome) : Option String := do
  let starts := optNodes[(site.menu,site.index)]?.getD #[]
  let recent := match witness with
    | some row => row.recent.flatMap fun (scene,line) => nodesAt[(scene,line)]?.getD #[]
    | none => #[]
  for node in starts ++ recent do
    for target in targets[node]?.getD #[] do
      if parents[target]? == some site.menu then
        return s!"{node} → {target}"
  none

private def completeOutcomeInventory (p : Program) (table : Guide.Menus) (menu : Cursor) : Bool :=
  table.bindings.any fun m =>
    match declarationCursor p m with
    | .ok cursor => cursor == menu && m.choices.size > 0 &&
        m.choices.all (fun c => c.outcome.isSome) &&
        m.choices.map (·.index) == (Array.range m.choices.size)
    | .error _ => false

/-- Every candidate first-decision loop must be expressed either by a complete
outcome inventory on its physical menu or by a chapter retry expression directly
from the option/the recorded automatic continuation back to that same menu. The
scan is exact over the VM call stack; it is still candidate discovery and never a
universal guarantee, so a corpus retry witness is required. Full unscoped runs
enumerate every VM loop; scoped runs filter by the selected section. -/
def menuLoopFindings (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (sectionId : Option String := none) (menus : Array GameMenu := gameMenus p) (certify : Bool := true) :
    Array Finding := Id.run do
  -- Share the exact physical inventory used by the menu checks. A recap can
  -- name a historical menu in a scene whose other menus belong to another chapter.
  let sites := directLoopSites p menus
  let targets := chapterDirectTargets book
  let nodesAt := chapterNodesAt book
  let parents := nodeMenuParents p table
  let optNodes := optionNodes p table
  let mut byMenu : Std.HashMap Cursor (Array LoopSite) := {}
  for site in sites do
    byMenu := byMenu.insert site.menu ((byMenu[site.menu]?.getD #[]).push site)
  let entries := byMenu.toList.toArray.qsort fun a b =>
    a.1.scene < b.1.scene || (a.1.scene == b.1.scene && a.1.pc < b.1.pc)
  let mut rows := #[]
  -- Check the whole feedback inventory, including components with intervening
  -- menus that directLoopSites cannot see. Keep independent retry evidence below.
  let regions := KleeneLoop.MenuCycles.regions
  if certify && regions.any (fun r => (p.findScene? r.site.scene).isSome) then
    unless KleeneLoop.MenuCycles.globalCheck p && AutoDag.check p AutoDag.certificate do
      rows := rows.push (finding "menuLoop" "condensation" "ERROR"
        "VM control flow violates the global menu component order" none)
    for r in regions do
      if sectionId.isSome && !menus.any (·.cursor == r.site) then continue
      unless KleeneLoop.MenuCycles.certify p r do
        rows := rows.push (finding "menuLoop" s!"{r.site.scene}@{r.site.pc}" "ERROR"
          "VM loop violates its feedback rank, progress writes or retry protocol" none)
    for (menu,_) in entries do
      unless regions.any (·.site == menu) do
        rows := rows.push (finding "menuLoop" s!"{menu.scene}@{menu.pc}" "ERROR"
          "direct retry has no certified feedback region" none)
  let loops := Std.HashSet.ofList (sites.toList.map fun s => (s.menu,s.index))
  let chapters := book.filter fun ch => sectionId.all (· == ch.sectionId)
  rows := rows ++ MenuContinuations.findings p c chapters table db parents loops certify
  for (menu,options) in entries do
    let line := options[0]!.line
    let id := scriptKey menu.scene line
    let inventory := completeOutcomeInventory p table menu
    let mut details := #[]
    let mut bad := false
    let mut gap := false
    for site in options do
      let rowsForOption := optionContinuations db site.menu site.index
      let retryWitness := rowsForOption.find? (·.shape == .retry)
      let path := if inventory then none else retryEvidence? parents optNodes targets nodesAt site retryWitness
      if inventory then
        details := details.push s!"option {site.index}: complete outcome inventory (option rows carry the outcome evidence)"
      else
        match path with
        | some evidence =>
          if retryWitness.isSome then
            details := details.push s!"option {site.index}: chapter retry edge {evidence} after a recorded retry continuation"
          else
            gap := true
            details := details.push s!"option {site.index}: chapter retry edge {evidence} has no recorded retry continuation"
        | none =>
          if retryWitness.isSome then
            bad := true
            details := details.push s!"option {site.index}: recorded retry has no declared outcome inventory or chapter retry edge"
          else
            gap := true
            details := details.push s!"option {site.index}: candidate has no recorded retry and no declared retry edge"
    let status := if bad then "ERROR" else if gap then "EVIDENCE_GAP" else "PASS"
    let message := s!"candidate first-decision loop options {String.intercalate ", " (options.toList.map (toString ·.index))}; " ++
      String.intercalate "; " details.toList
    rows := rows.push (finding "menuLoop" id status message none)
  return rows.qsort fun a b => a.id < b.id

/-- Strategy inventories, physical menu options, and the second light outcome.
The 6428/6429/6729 checkpoints live with the downstream checks that share them. -/
def menuTasks (p : Program) (c : Catalog) (book : Array Guide.Section)
    (menus : Array GameMenu) (scope : VerifyOptions) : Array Task := Id.run do
  let mut work := #[]
  for (empty,o) in strategyInventories p do
    unless (scope.includes .menus && menus.any (·.cursor == o.cursor)) || (scope.lights book) do break
    work := work.push {
      key := ("strategyInventory",toString empty)
      plans := [[o]]
      covered := fun db => (db.atSite o.cursor).any (fun path => o.matches path.state (.choose 0))
      accepts := fun cert => checkCertificate p [o] cert
      extend := true
      titleStateOnly := true }
  for m in menus do
    unless scope.includes .menus do break
    for i in [:m.choices.size] do
      let o : Observation := ⟨m.cursor,some (.choose i),none,none,0⟩
      work := work.push {
        key := ("menuOption",s!"{scriptKey m.cursor.scene m.line}/{i}")
        plans := [[o]]
        covered := fun db => (menuChoiceWitness? p db m.cursor i).isSome
        accepts := fun cert => checkCertificate p [o] cert
        extend := true
        titleStateOnly := true }
  if (scope.lights book) then
    if let .ok goals := spendSequence p then
      work := work.push {
        key := ("hiddenOutcome","6729/light/true/meeting/true")
        plans := [goals]
        covered := fun db => (secondLightFinding p c book db).status != "EVIDENCE_GAP"
        accepts := fun cert => checkCertificate p goals cert
        titleStateOnly := true }
  return work

def menuFindings (p : Program) (menus : Array GameMenu) (corpus : Corpus)
    (cache : TracePrefixCache := #[]) : Array Finding := Id.run do
  let mut rows := #[]
  for m in menus do
    for i in [:m.choices.size] do
      let id := s!"{scriptKey m.cursor.scene m.line}/{i}"
      let cached := corpus.choiceHits[(m.cursor,i)]?.bind fun hit =>
        cache[hit.trace]?.bind (·[hit.start]?)
      rows := rows.push (match menuChoiceTarget? p corpus m.cursor i cached with
        | some _ => finding "menuOption" id "PASS"
          "replayed the physical option from a reachable prefix" none
        | none => finding "menuOption" id "EVIDENCE_GAP"
          "mapped physical option has no legal replay in this corpus" none)
  return rows

def launchMenuFindings (p : Program) (menus : Array GameMenu) (corpus : Corpus)
    (cache : TracePrefixCache := #[]) : IO (Array (_root_.Task (Except IO.Error (Array Finding)))) := do
  if menus.size <= 16 then
    return #[← IO.asTask (IO.lazyPure fun _ => menuFindings p menus corpus cache)]
  let chunkSize := max 1 ((menus.size + 7) / 8)
  let mut jobs := #[]
  let mut pos := 0
  while pos < menus.size do
    let shard := menus.extract pos (min menus.size (pos + chunkSize))
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ => menuFindings p shard corpus cache))
    pos := pos + chunkSize
  return jobs

def joinMenuFindings (jobs : Array (_root_.Task (Except IO.Error (Array Finding)))) : IO (Array Finding) := do
  let mut rows := #[]
  for job in jobs do
    rows := rows ++ (← IO.wait job >>= IO.ofExcept)
  return rows

def menuFindingsIO (p : Program) (menus : Array GameMenu) (corpus : Corpus)
    (cache : TracePrefixCache := #[]) : IO (Array Finding) := do
  if menus.size <= 16 then return menuFindings p menus corpus cache
  let jobs ← launchMenuFindings p menus corpus cache
  joinMenuFindings jobs

private def anchorOK (p : Program) (pos : Cursor) (menu : Observation)
    (source : Guide.PromptSource) : Bool := Id.run do
  let some serial := source.serial.toNat? | return false
  let some silence := source.trailingSilence.mapM String.toNat? | return false
  return PromptAnchor.check p pos menu.cursor serial silence menu.scope

/-- A displayed anchor needs a legal choice with this exact last numbered
message and scope, allowing only an explicitly identified trailing silence. -/
def promptFinding (p : Program) (db : Corpus) (id : String) (menu : Observation)
    (source : Guide.PromptSource) (certify : Bool := true) : Finding := Id.run do
  let key := s!"{source.scene}:{source.line}/{source.serial}"
  let pos := do atLine p (← sceneId source.scene) source.line
  let .ok pos := pos | return finding "prompt" id "ERROR" s!"invalid prompt coordinate {key}" none
  let some serial := source.serial.toNat? | return finding "prompt" id "ERROR" s!"invalid serial {key}" none
  unless (p.fetch pos).map Instr.op == some (.nar (some serial)) do
    return finding "prompt" id "ERROR" s!"expected numbered message at {key}" none
  let visits := (db.promptVisits[menu.cursor]?.getD #[]).filter fun v =>
    menu.scope.all fun (e,taken) => (e.eval v.regs != 0) == taken
  let matchesPrompt := fun (v : PromptVisit) => match source.trailingSilence with
    | none => v.source == pos
    | some silence => v.previous == some pos && silence.toNat?.any fun n =>
        (p.fetch v.source).map Instr.op == some (.nar (some n))
  let witness := visits.find? matchesPrompt
  let missing := fun status =>
    let seen := (visits.toList.map fun v =>
      scriptKey v.source.scene (((p.fetch v.source).map Instr.line).getD 0)).eraseDups
    finding "prompt" id status s!"no scoped replay with {key} as the last message, observed {seen}" none
  if witness.isNone && !visits.isEmpty then return missing "ERROR"
  if certify && !anchorOK p pos menu source then
    return finding "prompt" id "ERROR" s!"uncertified VM prompt segment from {key}" none
  if let some v := witness then
    return finding "prompt" id "PASS" s!"{key} before choice in trace {v.hit.trace}" (some v.hit.stop)
  return missing "EVIDENCE_GAP"

/-- Additional numbered messages on retries and the first-option jump.
These VM coordinates bound the residual cases independently of the guide.
They are not declared prompts and never discharge a forward witness. -/
private def otherMessages (goal : Cursor) : List (Nat × Nat) :=
  match goal.scene,goal.pc with
  | 1003,31 => [(34,4001800)]
  | 1004,113 => [(116,4004930),(258,4006130)]
  | 1005,41 => [(44,4009610),(186,4010810),(333,4012220)]
  | 1006,12 => [(15,4013340),(194,4014800),(200,4014850),(204,4014870),
                (208,4014910),(212,4014930)]
  | 1008,3 => [(6,4015110),(50,4015510),(54,4015530),(59,4015580),
               (63,4015600),(68,4015650),(72,4015670)]
  | 1009,13 => [(16,4016330),(121,4017250),(125,4017290)]
  | 6428,249 | 6428,251 | 6428,903 =>
    [(254,18071140),(262,18071190),(272,18071290),(518,18073720),(579,18074300),
     (594,18074440),(599,18074480),(826,18076690),(897,18077410),(901,18077450),
     (907,18077530),(910,18077550),(927,18077690),(1089,18079300),(1094,18079340)]
  | _,_ => []

private def promptAt (p : Program) (src : Guide.PromptSource) := do
  atLine p (← sceneId src.scene) src.line

private def reversePrompt (p : Program) (g : Graph) (f : PromptAnchor.Fence)
    (menu : Observation) (src : Guide.PromptSource) (alts : Array Guide.AlternatePrompt)
    (row : Finding) : PromptAnchor.Fence × Finding := Id.run do
  if row.status == "ERROR" then return (f,row)
  let .ok c := promptAt p src | return (f,row) -- Already rejected by promptFinding.
  let goal := menu.cursor
  if alts.isEmpty then
    if let some fence := PromptAnchor.protect p f c goal then return (fence,row)
  let mut sources := [(c,src.trailingSilence.bind String.toNat?)]
  for alt in alts do
    let a := alt.promptSource
    -- A hidden copy's anchor cannot justify an arrival at this physical menu.
    if let .ok pos := promptAt p a then
      if anchorOK p pos menu a then sources := (pos,a.trailingSilence.bind String.toNat?) :: sources
  let others := otherMessages goal
  for (pc,n) in others do
    let pos := {goal with pc}
    if (p.fetch pos).map Instr.op == some (.nar (some n)) then sources := (pos,none) :: sources
  unless MenuAvailability.check p g (MenuAvailability.latestSpec goal menu.scope sources) do
    return (f,finding "prompt" row.id "ERROR" "uncertified latest numbered message at menu" none)
  let note := if others.isEmpty then "declared prompts only" else
    s!"also permits non-prompt messages at {goal.scene} PCs {others.map Prod.fst}"
  return (f,{row with message := s!"{row.message}, reverse check: {note}"})

def promptFindings (p : Program) (table : Guide.Menus) (db : Corpus)
    (certify : Bool := true) : Array Finding := Id.run do
  let mut rows := #[]
  let actual := gameMenus p
  let mut fence : PromptAnchor.Fence := {}
  let graph := if certify then buildGraph p #[] else default
  for m in table.bindings do
    let suffix := m.scope.map (fun g => s!"/{g.scene}:{g.line}/{g.taken}") |>.getD ""
    let id := s!"{m.scriptMenuId}/{m.parentId}{suffix}"
    let .ok pos := declarationCursor p m | do
      rows := rows.push (finding "prompt" id "ERROR" "invalid menu coordinate" none)
      continue
    let .ok scope := menuScope p m pos | do
      rows := rows.push (finding "prompt" id "ERROR" "invalid menu scope" none)
      continue
    let some src := m.promptSource | do
      rows := rows.push (finding "prompt" id "ERROR" "missing prompt source" none)
      continue
    let menu : Observation := {cursor := pos,scope}
    let row := promptFinding p db id menu src certify
    let alts := m.alternatePrompts.getD #[]
    let (updated,result) := if certify then reversePrompt p graph fence menu src alts row else (fence,row)
    fence := updated
    rows := rows.push result
    if certify && !alts.isEmpty then
      -- An alternate can address a hidden physical copy of this question.
      let parents := (table.bindings.filter fun b =>
        b.scriptMenuId == m.scriptMenuId && b.role == "live-choice").map (·.parentId)
      let copies := table.hidden.filterMap fun h => do
        let parent ← h.parentId
        guard (parent == m.parentId || parents.contains parent)
        (declarationCursor p {m with
          scriptMenuId := h.scriptMenuId, scene := h.scene,
          menuLine := h.menuLine, choices := h.choices}).toOption
      for (i,alt) in alts.toList.enum do
        unless (promptAt p alt.promptSource).toOption.any (fun c =>
            (copies.push pos).any fun cursor => anchorOK p c {cursor,scope} alt.promptSource) do
          rows := rows.push (finding "prompt" s!"{id}/altPrompt/{i}" "ERROR"
            "uncertified alternate VM prompt segment" none)
    for v in m.variants.getD #[] do
      let some src := v.promptSource | continue
      let #[site] := actual.filter (fun a => a.cursor.scene == pos.scene && exactOptions a.choices v.choices)
        | do
          rows := rows.push (finding "prompt" (id ++ "/" ++ v.id) "ERROR" "expected a unique variant menu" none)
          continue
      let menu : Observation := {cursor := site.cursor,scope}
      let row := promptFinding p db (id ++ "/" ++ v.id) menu src certify
      let (updated,result) := if certify then reversePrompt p graph fence menu src #[] row else (fence,row)
      fence := updated
      rows := rows.push result
  if certify && !PromptAnchor.checkFence p fence then
    rows := rows.push (finding "prompt" "approaches" "ERROR" "unexpected VM entry inside a prompt segment" none)
  return rows

private def validateFormulaRefs (c : Catalog) (f : Guide.ConditionFormula) : Except String Unit := do
  for (r, pick) in formulaRefs f do
    checkRefSection c r
    unless (sitesFor c r.nodeId).any (fun g => !pick || (g.site.action matches some (.choose _))) do
      throw s!"no matching event for {r.nodeId}"

private def promptMatcher (p : Program) (source : Guide.PromptSource) :
    Except String (PromptVisit → Bool) := do
  let key := s!"{source.scene}:{source.line}/{source.serial}"
  let pos ← atLine p (← sceneId source.scene) source.line
  let some serial := source.serial.toNat? | throw s!"invalid serial {key}"
  unless (p.fetch pos).map Instr.op == some (.nar (some serial)) do
    throw s!"expected numbered message at {key}"
  return fun v => match source.trailingSilence with
    | none => v.source == pos
    | some silence => v.previous == some pos && silence.toNat?.any fun n =>
        (p.fetch v.source).map Instr.op == some (.nar (some n))

private def scopeMatches (scope : Option (Expr × Bool)) (regs : Store) : Bool :=
  scope.all fun (e, taken) => (e.eval regs != 0) == taken

/-- Check a predicate at the decision itself, before filtering out either arm.
A positive-only corpus cannot distinguish the rule from a tautology. -/
private def checkAvailability (kind id label : String) (f : Guide.ConditionFormula)
    (samples : Array (Bool × FormulaEvents × Hit)) : Finding := Id.run do
  let mut yes : Option Hit := none
  let mut no := false
  for (actual, events, hit) in samples do
    let predicted := evalFormula events f
    if actual != predicted then
      return finding kind id "ERROR"
        s!"trace {hit.trace} step {hit.start} at {label}: observed={actual}, availability={predicted}" (some hit.stop)
    if actual then
      if yes.isNone then yes := some hit
    else no := true
  if yes.isNone || !no then
    return finding kind id "EVIDENCE_GAP"
      s!"missing {if yes.isNone then "positive" else "negative"} witness at {label}" none
  return finding kind id "PASS"
    s!"checked both outcomes on {samples.size} replay(s) at {label}" (yes.map (·.stop))

private def checkAvailabilityGuard (p : Program) (db : Corpus) (kind id : String)
    (g : Guide.ScriptGuard) (scope : Option Guide.ScriptGuard) (f : Guide.ConditionFormula) : Finding :=
  let resolved := do
    let pos ← atLine p (← sceneId g.scene) g.line
    let (expr, taken) ← sourceGuard p g
    let context ← scope.mapM (sourceGuard p)
    return (pos, expr, taken, context)
  match resolved with
  | .error why => finding kind id "ERROR" why none
  | .ok (pos, expr, taken, context) =>
    let samples := (db.availabilityGuardHits[pos]?.getD #[]).filterMap fun (regs, events, hit) =>
      if scopeMatches context regs then some ((expr.eval regs != 0) == taken, events, hit) else none
    checkAvailability kind id s!"{g.scene}:{g.line}" f samples

/-- Multi-step prerequisites bind each conjunct to its own decision. Checking
the final state alone would make earlier choices redundant on every visit. -/
private def availabilityClauses (spec : Guide.NodeAvailability) :
    Option (Array (Guide.AvailabilityGuard × Guide.ConditionFormula)) := do
  let clauses := match spec.availability with
    | .all items => if spec.guards.size > 1 then items else #[spec.availability]
    | _ => #[spec.availability]
  guard (clauses.size == spec.guards.size)
  return spec.guards.zip clauses

private def availabilityFinding (p : Program) (c : Catalog) (db : Corpus)
    (kind nodeId : String) (spec : Guide.NodeAvailability) : Finding := Id.run do
  let fail := fun why => finding kind nodeId "ERROR" why none
  if let .error why := validateFormulaRefs c spec.availability then return fail why
  let some clauses := availabilityClauses spec |
    return fail s!"expected one prerequisite for each of {spec.guards.size} script guards"
  let mut witness := none
  for (g,f) in clauses do
    let row := checkAvailabilityGuard p db kind nodeId g.source g.scope f
    if row.status != "PASS" then return row
    witness := row.steps
  -- A target is additional evidence. Some notes describe necessary conditions
  -- only, so the converse belongs to the individual guards, not the target.
  if let some target := spec.target then
    let hits := db.formulaHits[target]?.getD #[]
    if hits.isEmpty then
      return finding kind nodeId "EVIDENCE_GAP" s!"no replay reached target {target}" none
    if let some bad := hits.find? fun h => !evalFormula h.events spec.availability then
      return finding kind nodeId "ERROR"
        s!"trace {bad.hit.trace} step {bad.hit.start} reached {target} with availability false" (some bad.hit.stop)
    witness := some hits[0]!.hit.stop
  return finding kind nodeId "PASS"
    s!"checked both outcomes of {spec.guards.size} script guard(s)" witness

/-- Check each physical menu once across all logical parents. The same
parent may have several bindings here, already combined in its catalog.
History filters apply after these observations, so replay is still needed. -/
private def partitionErrors (p : Program) (c : Catalog) (table : Guide.Menus) :
    Array Finding := Id.run do
  let mut groups : Std.HashMap Cursor (List (String × Observation)) := {}
  let mut errors := #[]
  let observations := fun (pos : Cursor) (id : String) =>
    (c.goals[id]?.getD #[]).toList.filter (·.cursor == pos)
  let fail := fun id why => finding "menuPartition" id "ERROR" why none
  for m in table.bindings do
    unless m.role == "live-choice" do continue
    let id := s!"{m.scriptMenuId}/{m.parentId}"
    let .ok pos := declarationCursor Generated.program m | do
      errors := errors.push (fail id "invalid physical menu")
      continue
    let some (.menu dst opts) := (Generated.program.fetch pos).map Instr.op | unreachable!
    unless (p.fetch pos).map Instr.op == some (.menu dst opts) do
      errors := errors.push (fail id "VM menu dispatch differs from the certified program")
    let parents := observations pos m.parentId
    if parents.isEmpty then errors := errors.push (fail id "missing prompt observation")
    let .ok scope := menuScope Generated.program m pos | do
      errors := errors.push (fail id "invalid menu scope")
      continue
    unless (menuScope p m pos).toOption == some scope do
      errors := errors.push (fail id "VM scope differs from the certified program")
    groups := groups.alter pos fun entries =>
      some ((m.parentId, {cursor := pos, scope}) :: entries.getD [])
    for i in [:opts.size] do
      let #[ch] := m.choices.filter (·.index == i) | do
        errors := errors.push (fail id s!"missing or duplicate option {i}")
        continue
      let some n := ch.nodeId | continue -- extra outcomes have no logical answer
      unless MenuPartition.aligned pos opts.size i parents (observations pos n) do
        errors := errors.push (fail id s!"option {i} ({n}) differs from the parent scope or VM action")
  for (pos,entries) in groups do
    -- Chapter guards must not mask overlapping explicit menu scopes.
    -- Without explicit scopes the chapters alone disambiguate the prompt.
    let raw := entries.map Prod.snd
    let rows := (entries.map Prod.fst).eraseDups.flatMap (observations pos)
    unless MenuPartition.exclusive rows &&
        (raw.all (·.scope.isNone) || MenuPartition.exclusive raw) do
      errors := errors.push (fail s!"{pos.scene}:{pos.pc}" "cannot separate logical menu scopes")
  return errors

private def certifyDecision (p : Program) (g : Graph) (c : Catalog) (guard : Guide.ScriptGuard)
    (context : Option Guide.ScriptGuard) (f : Guide.ConditionFormula) : Bool := Id.run do
  let .ok scene := sceneId guard.scene | return false
  let .ok pos := atLine p scene guard.line | return false
  let .ok test := sourceGuard p guard | return false
  let .ok scope := context.mapM (sourceGuard p) | return false
  return MenuAvailability.certify p g c [pos] scope.toList f (.decision test)

/-- After declining Yukine, uninterrupted advances reach the invitation gate.
Its true arm offers Misae. Declining her or taking the false arm reaches the
room-completion test, whose false branch reopens the search menu. -/
private def returnDestination (p : Program)
    (gate : Cursor) (taken : Bool) (nextMenu : Option String) : Bool := Id.run do
  let .ok yukine := atLine p 6428 3670 | return false
  let .ok misae := atLine p 6428 3798 | return false
  let .ok rooms := atLine p 6428 497 | return false
  let .ok search := atLine p 6428 769 | return false
  unless (atLine p 6428 3781).toOption == some gate do return false
  let some (.test _ retry) := (p.fetch rooms).map Instr.op | return false
  let decline := fun (menu dest : Cursor) =>
    GuidanceDispatch.check p menu (some 1) [] [] {dst := {cursor := dest}}
  return nextMenu == some (scriptKey 6428 (if taken then 3798 else 769)) &&
    retry == search.pc && decline yukine gate && decline misae rooms &&
    CastDispatch.check p gate (.fork (CastDispatch.flagTest 630) (.hit misae) (.hit rooms))

private def certifyPrompt (p : Program) (g : Graph) (c : Catalog) (positions : Array Cursor)
    (scope : Option (Expr × Bool)) (alts : Array Guide.AlternatePrompt)
    (a : Guide.AlternatePrompt) : Bool := Id.run do
  let source := fun (z : Guide.AlternatePrompt) => do
    let sc ← sceneId z.promptSource.scene
    atLine p sc z.promptSource.line
  let .ok src := source a | return false
  if a.promptSource.trailingSilence.isSome then return false
  let mut room := []
  let mut gate := none
  if a.returnGuard.isSome != a.returnNextMenuId.isSome then return false
  if let some r := a.returnGuard then
    if r.disjunct.isSome || r.conjunct.isSome || scope.isSome then return false
    let .ok scene := sceneId r.scene | return false
    let .ok pos := atLine p scene r.line | return false
    let .ok test := sourceGuard p r | return false
    unless returnDestination p pos r.taken a.returnNextMenuId do return false
    gate := some (pos,test)
    let paired := alts.filter (·.returnGuard.isSome)
    unless paired.size == 2 && paired.any (·.returnGuard == some {r with taken := !r.taken}) do
      return false
    let .ok sources := paired.mapM source | return false
    room := sources.toList
  return MenuAvailability.certify p g c (positions.toList ++ gate.toList.map Prod.fst)
    scope.toList a.availability (.prompt src room gate)

private def certifyAvailability (p : Program) (g : Graph) (c : Catalog) (spec : Guide.NodeAvailability) :
    Bool := Id.run do
  let some clauses := availabilityClauses spec | return false
  for (h,f) in clauses do
    unless certifyDecision p g c h.source h.scope f do return false
  if let some id := spec.target then
    let sites := sitesFor c id
    return !sites.isEmpty && sites.all fun z =>
      MenuAvailability.certify p g c [z.site.cursor] (z.site.scope.toList ++ z.site.branch.toList)
        spec.availability
  return true

private abbrev Variant := String × Cursor × Option (Expr × Bool) × Option Guide.ConditionFormula

private def certifySiblings (p : Program) (g : Graph) (c : Catalog)
    (rows : Array Variant) (positions : Array Cursor) : Bool := Id.run do
  for (_,_,scope,f) in rows, i in [:rows.size] do
    for (_,_,other,h) in rows.extract (i+1) rows.size do
      let some a := f | return false
      let some b := h | return false
      unless MenuAvailability.certify p g c positions.toList (scope.toList ++ other.toList)
          (.not (.all #[a,b])) do return false
  return true

/-- Structure-only checks shared with the dispatch and partition mutation tests. -/
def menuStructureErrors (p : Program) (c : Catalog) (table : Guide.Menus) :
    Array Finding := Id.run do
  let mut rows := partitionErrors p c table
  if let .error why := certifyHiddenDispatch p table then
    rows := rows.push (finding "hiddenMenu" "dispatch" "ERROR" why none)
  if let .error why := certifyQuiz p c table then
    rows := rows.push (finding "hiddenMenu" "shrinkingQuiz" "ERROR" why none)
  return rows

/-- The reference-room prompt also runs on April 19. Only its April 18
refusal selects the replacement menu. Track the date at the choice. -/
private def lunchHistory (replacement : Bool) : RunMonitor.Spec where
  goal := ⟨419,if replacement then 137 else 123⟩
  keys := [1089,500,501,1110]
  watch c := if c == ⟨5418,140⟩ then some ⟨.f,1110⟩ else none
  update h c day i := {h with first := h.first || (c == ⟨5418,140⟩ && day == 18 && i == 0)}
  accept h := h.first == replacement

/-- Compare continuations, not message serials. Even the two unchanged
answers have different serials in the two versions of the question. -/
def lunchSubstitution (p : Program) (graph : Graph) (c : Catalog) (table : Guide.Menus) :
    Except String Unit := do
  unless FlagBits.audit (fun k => k == ⟨.f,500⟩) p do throw "invalid reference-room flag"
  for (key,replaced) in [("0419:369",false),("0419:403",true)] do
    let #[m] := table.bindings.filter (fun m => m.scriptMenuId == key && m.role == "live-choice")
      | throw s!"missing live lunch menu {key}"
    let q := lunchHistory replaced
    let k ← declarationCursor p m
    let some (.menu _ opts) := (p.fetch k).map Instr.op | throw "missing lunch choices"
    unless k == q.goal && opts.size == 3 && m.choices.size == 3 do throw s!"wrong lunch menu {key}"
    for choice in m.choices, i in [:3] do
      let _ ← optionFromDeclared p m choice
      let some id := choice.nodeId | throw s!"missing lunch choice {i}"
      unless choice.index == i && (c.goals[id]?.getD #[]).any (fun o =>
          o.cursor == k && o.action == some (.choose i)) do throw s!"wrong lunch slot {key}/{i}"
    for (i,pc) in [(0,139),(1,157)] do
      unless GuidanceDispatch.check p k (some i) [] [] {dst := {cursor := ⟨419,pc⟩}} do
        throw s!"changed common lunch answer {key}/{i}"
    if replaced then
      for pc in [186,195] do
        unless GuidanceDispatch.check p k (some 2) [] [] {dst := {cursor := ⟨419,pc⟩}} do
          throw "missing go-home branch"
    else
      for (v,scene) in [(0,5418),(1,5419)] do
        unless GuidanceDispatch.check p k (some 2) [(⟨.f,500⟩,v)] [] {dst := {cursor := ⟨scene,0⟩}} do
          throw "missing reference-room branch"
    unless RunMonitor.check p graph q do throw s!"incorrect April 18 prerequisite for {key}"

/-- Certify prerequisites and exclusive variants on all VM plays.
Keep concrete contradictions and both sides of every replay obligation. -/
def menuAvailabilityFindings (p : Program) (c : Catalog) (table : Guide.Menus) (db : Corpus) (certify : Bool := true) :
    Array Finding := Id.run do
  let mut jobs : Array (Nat × (Program → Graph → Bool)) := #[]
  let mut rows := if certify then menuStructureErrors p c table else #[]
  for m in table.bindings do
    let suffix := m.scope.map (fun g => s!"/{g.scene}:{g.line}/{g.taken}") |>.getD ""
    let id := s!"{m.scriptMenuId}/{m.parentId}{suffix}"
    if m.availability.isNone && m.availabilityGuards.isSome then
      rows := rows.push (finding "menuAvailability" id "ERROR" "guards without availability" none)
    let hasAvail := m.availability.isSome || !(m.alternatePrompts.getD #[]).isEmpty
    unless hasAvail do continue
    let .ok pos := declarationCursor p m | do
      rows := rows.push (finding "menuAvailability" id "ERROR" "invalid menu coordinate" none)
      continue
    let .ok scope := menuScope p m pos | do
      rows := rows.push (finding "menuAvailability" id "ERROR" "invalid menu scope" none)
      continue
    let visits := (db.promptVisits[pos]?.getD #[]).filter fun v => scopeMatches scope v.regs
    if let some f := m.availability then
      let spec : Guide.NodeAvailability := {availability := f, guards := m.availabilityGuards.getD #[]}
      jobs := jobs.push (rows.size,fun p g =>
        MenuAvailability.certify p g c [pos] scope.toList f && certifyAvailability p g c spec)
      let decision := availabilityFinding p c db "menuAvailability" id spec
      if let some bad := visits.find? fun v => !evalFormula v.events f then
        rows := rows.push (finding "menuAvailability" id "ERROR"
          s!"trace {bad.hit.trace} step {bad.hit.start} reached {id} with availability false" (some bad.hit.stop))
      else if decision.status != "PASS" then
        rows := rows.push decision
      else if visits.isEmpty then
        rows := rows.push (finding "menuAvailability" id "EVIDENCE_GAP"
          "no scoped replay reached this menu binding" none)
      else
        rows := rows.push (finding "menuAvailability" id "PASS"
          s!"checked {visits.size} scoped replay(s), all satisfied availability" (visits[0]?.map (·.hit.stop)))
    let alts := m.alternatePrompts.getD #[]
    if !alts.isEmpty then
      let mut altPositions : Array Cursor := #[pos]
      let siblingParents := (table.bindings.filter fun b => b.scriptMenuId == m.scriptMenuId && b.role == "live-choice").map (·.parentId)
      for h in table.hidden do
        if h.parentId == some m.parentId || h.parentId.any (siblingParents.contains ·) then
          if let .ok hPos := declarationCursor p { m with scriptMenuId := h.scriptMenuId, scene := h.scene, menuLine := h.menuLine, choices := h.choices } then
            unless altPositions.contains hPos do altPositions := altPositions.push hPos
      let allAltPool := altPositions.foldl (init := #[]) fun acc pPos =>
        acc ++ ((db.promptVisits[pPos]?.getD #[]).filter fun v => scopeMatches scope v.regs)
      -- A search loop can return from several unrelated rooms. A return
      -- rule selects between the prompts of one room, not the initial visit
      -- or the returns from other rooms. Also check its upstream VM decision.
      let returns := alts.filterMap fun a =>
        if a.returnGuard.isSome then (promptMatcher p a.promptSource).toOption else none
      for idx in [:alts.size] do
        let alt := alts[idx]!
        let altId := s!"{id}/altPrompt/{idx}"
        if let .error why := validateFormulaRefs c alt.availability then
          rows := rows.push (finding "menuAvailability" altId "ERROR" why none)
          continue
        let matcher := promptMatcher p alt.promptSource
        if let .error why := matcher then
          rows := rows.push (finding "menuAvailability" altId "ERROR" why none)
          continue
        let .ok matchesAlt := matcher | continue
        jobs := jobs.push (rows.size,fun p g =>
          certifyPrompt p g c altPositions scope alts alt)
        if let some g := alt.returnGuard then
          let row := checkAvailabilityGuard p db "menuAvailability" altId g none alt.availability
          if row.status != "PASS" then
            rows := rows.push row
            continue
        let samples := allAltPool.filterMap fun v =>
          if alt.returnGuard.isNone || returns.any (· v) then some (matchesAlt v, v.events, v.hit) else none
        rows := rows.push (checkAvailability "menuAvailability" altId
          s!"{alt.promptSource.scene}:{alt.promptSource.line}/{alt.promptSource.serial}" alt.availability samples)
  -- Mutual exclusivity across sibling live-choice bindings sharing a parentId.
  let mut byParent : Std.HashMap String (Array Guide.Menu) := {}
  for m in table.bindings do
    if m.role == "live-choice" then
      byParent := byParent.alter m.parentId fun bs => some ((bs.getD #[]).push m)
  let siblingParents := (byParent.toArray.filter fun (_, bs) =>
    bs.size > 1 && bs.any fun m => m.availability.isSome || m.scope.isSome).qsort fun a b => a.1 < b.1
  for (parentId, group) in siblingParents do
    let mut prepared : Array Variant := #[]
    let mut prepError : Option String := none
    for m in group do
      let suffix := m.scope.map (fun g => s!"/{g.scene}:{g.line}/{g.taken}") |>.getD ""
      let label := s!"{m.scriptMenuId}{suffix}"
      if m.availability.isNone && m.scope.isNone then
        prepError := some s!"sibling {label} missing availability or scope predicate"
        break
      match declarationCursor p m with
      | .error why =>
        prepError := some s!"{label}: {why}"
        break
      | .ok pos =>
        match menuScope p m pos with
        | .error why =>
          prepError := some s!"{label}: {why}"
          break
        | .ok scope =>
          prepared := prepared.push (label, pos, scope, m.availability)
    if let some err := prepError then
      rows := rows.push (finding "menuExclusivity" parentId "ERROR" err none)
      continue
    let mut cursors : Array Cursor := #[]
    for (_, pos, _, _) in prepared do
      unless cursors.contains pos do cursors := cursors.push pos
    let mut overlap : Option (Array String × Hit) := none
    let mut totalVisits := 0
    for pos in cursors do
      for v in db.promptVisits[pos]?.getD #[] do
        totalVisits := totalVisits + 1
        let matching := prepared.filterMap fun (label, _, scope, avail) =>
          if scopeMatches scope v.regs && avail.all (evalFormula v.events ·) then some label else none
        if matching.size > 1 && overlap.isNone then
          overlap := some (matching, v.hit)
    jobs := jobs.push (rows.size,fun p g => certifySiblings p g c prepared cursors)
    if let some (matching, hit) := overlap then
      rows := rows.push (finding "menuExclusivity" parentId "ERROR"
        s!"sibling variants {String.intercalate ", " matching.toList} matched simultaneously on trace {hit.trace} step {hit.start}" (some hit.stop))
    else if totalVisits == 0 then
      rows := rows.push (finding "menuExclusivity" parentId "EVIDENCE_GAP"
        "no replay visits recorded for sibling menu group" none)
    else
      rows := rows.push (finding "menuExclusivity" parentId "PASS"
        s!"checked {totalVisits} replay state(s) across {group.size} sibling variants; mutually exclusive" none)
  -- Node-level availability predicates (from menus.json nodes).
  let nodeEntries := table.nodeAvailability.toArray.qsort fun a b => a.1 < b.1
  for (nodeId, spec) in nodeEntries do
    jobs := jobs.push (rows.size,fun p g => certifyAvailability p g c spec)
    rows := rows.push (availabilityFinding p c db "nodeAvailability" nodeId spec)
  unless certify do return rows
  -- Keep the hot PC directory local and avoid nested waits inside worker pools.
  unless jobs.isEmpty && table.optionLinks.isNone do
    let program := MenuAvailability.localIndex p
    let graph := buildGraph program #[]
    if table.optionLinks.isSome then
      if let .error why := lunchSubstitution program graph c table then
        rows := rows.push (finding "menuAvailability" "lunchSubstitution" "ERROR" why none)
    for (i,job) in jobs do
      let row := rows[i]!
      if row.status != "ERROR" && !job program graph then
        rows := rows.set! i (finding row.kind row.id "ERROR"
          "cannot certify availability against the VM paths and scoped choice history" none)
  return rows

end Clannad.Verify
