import Clannad.Verify.BadgeClaims
import Clannad.GuideHistory
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer

namespace Clannad.Verify
open Solver Lean

structure Finding where
  kind : String
  id : String
  status : String
  message : String
  steps : Option Nat := none
  deriving ToJson, FromJson, Inhabited

def finding (kind id status message : String) (steps : Option Nat) : Finding :=
  ⟨kind,id,status,message,steps⟩

structure Report where
  results : Array Finding := #[]
  deriving ToJson, FromJson, Inhabited

def Report.count (r : Report) (status : String) := (r.results.filter (·.status == status)).size

def result (kind id : String) (r : R Nat) (message := "replayed from the fresh title") : Finding :=
  match r with
  | .ok n => finding kind id "PASS" message (some n)
  | .error e => finding kind id "EVIDENCE_GAP" e none

/-- Keep the real checker text when one exists; Bool-only checkers report only
the candidate count and checker name at the call site. -/
def appendLastError (message : String) (lastError : Option String) : String :=
  match lastError with
  | some err => s!"{message}: {err}"
  | none => message

structure Tag where
  sectionId : String
  card : CardSite
  destinations : Array String := #[]
  deriving Inhabited

abbrev CardTags := Std.HashMap Cursor (Array Tag)

structure FormulaEvents where
  picked : Std.HashSet String := {}
  observed : Std.HashSet String := {}
  regs : Store := {}
  deriving Inhabited

def FormulaEvents.record (events : FormulaEvents) (card : CardSite) : FormulaEvents :=
  { events with
    observed := events.observed.insert card.id
    picked := if card.site.action matches some (.choose _) then events.picked.insert card.id
              else events.picked }

def formulaRefs : Guide.ConditionFormula → List (Guide.Ref × Bool)
  | .picked r => [(r,true)]
  | .observed r => [(r,false)]
  | .flag _ | .orbs .. => []
  | .not e => formulaRefs e
  | .all xs | .any xs | .atLeast _ xs =>
    xs.attach.toList.flatMap fun x => have := Array.sizeOf_lt_of_mem x.property; formulaRefs x.val

structure Tags where
  formulaArms : Std.HashSet String := {}
  formulaAtoms : Std.HashSet String := {}
  sites : CardTags := {}
  ordered : CardTags := {}
  levels : Std.HashMap Cursor (Array (Nat × Array Tag)) := {}
  pcs : Std.HashMap Nat (Array Nat) := {}
  historySites : Std.HashSet Cursor := {}
  deriving Inhabited

def Tags.withSites (idx : Tags) (sites : CardTags) : Tags := Id.run do
  let mut pcs : Std.HashMap Nat (Array Nat) := {}
  let mut levels : Std.HashMap Cursor (Array (Nat × Array Tag)) := {}
  for (pos,xs) in sites do
    pcs := pcs.insert pos.scene ((pcs[pos.scene]?.getD #[]).push pos.pc)
    let mut byLevel : Std.HashMap Nat (Array Tag) := {}
    for t in xs do
      let lv := t.card.site.order
      byLevel := byLevel.insert lv ((byLevel[lv]?.getD #[]).push t)
    levels := levels.insert pos (byLevel.toArray.qsort (fun a b => a.1 < b.1))
  return {idx with sites, levels, pcs := pcs.map fun _ xs => xs.qsort (· < ·)
                   ordered := sites.map fun _ xs => xs.qsort (fun a b => a.card.site.order < b.card.site.order)}

def Tags.graph (idx : Tags) (p : Program) : Graph :=
  buildGraph p (idx.sites.toList.map (fun (pc,_) => Observation.mk pc none none none 0)).toArray

def Tags.freeRoom (idx : Tags) (pos : Cursor) (room : Nat) : Nat := Id.run do
  let xs := idx.pcs[pos.scene]?.getD #[]
  let mut lo := 0
  let mut hi := xs.size
  while lo < hi do
    let mid := (lo+hi)/2
    if xs[mid]! < pos.pc then lo := mid+1 else hi := mid
  return min room ((xs[lo]?.getD (pos.pc+room))-pos.pc)

def Tags.record (idx : Tags) (p : Program) (mem : Choices) (s : State) (a : Action) :=
  if (a matches .choose _) && !s.cursor.any idx.historySites.contains then mem else recordChoice p mem s a

def tags (p : Program) (book : Array Guide.Section) (c : Catalog) : Tags := Id.run do
  let mut formulaArms : Std.HashSet String := {}
  let mut formulaAtoms : Std.HashSet String := {}
  let mut index : CardTags := {}
  let mut historySites : Std.HashSet Cursor := {}
  for (_,ch) in c.chapters do
    for n in ch.nodes do
      if let some f := n.conditionFormula then
        for (r,_) in formulaRefs f do formulaAtoms := formulaAtoms.insert r.nodeId
        for e in ch.edges do
          if e.fromId == n.id then formulaArms := formulaArms.insert e.to
      for pos in nodeHistorySites c n do
        historySites := historySites.insert pos
      let some ref := n.conditionRef | continue
      let children := (ch.edges.filter (·.fromId == n.id)).filterMap fun e => c.nodes[e.to]?
      if children.isEmpty || children.any (·.choiceRef.isSome) then continue
      for opt in conditionMenuRefs p c ref do
        let .ok options := liveOptions p c opt | continue
        for (site,_) in options do historySites := historySites.insert site
  for ch in book do
    let mut routes : Std.HashMap String (Array String) := {}
    for claim in badgeClaims ch do
      for src in claim.sources do
        for dst in routeTargets claim.badge.key do
          let ids := routes[src]?.getD #[]
          unless ids.contains dst do routes := routes.insert src (ids.push dst)
    for n in ch.nodes do
      let dests := routes[n.id]?.getD #[] ++ (n.jumps.filter (·.kind == .transition)).map (·.target.nodeId)
      for o in c.goals[n.id]?.getD #[] do
        index := index.insert o.cursor ((index[o.cursor]?.getD #[]).push
          ⟨ch.sectionId,mappedSite c n o,dests⟩)
  return ({historySites,formulaArms,formulaAtoms} : Tags).withSites index

structure Hit where
  start : Nat
  stop : Nat
  trace : Nat
  deriving Inhabited, ToJson

/-- Only histories that can affect a choice claim at this instruction split
an otherwise identical game state. Menus and unrelated sites use the empty key. -/
structure Checkpoint where
  path : Path
  memory : Choices
  hit : Hit
  origins : List (Option (Cursor × Nat))
  deriving Inhabited

def originsAt (cards : Array Tag) (mem : Choices) := cards.toList.flatMap fun t =>
  let visits := if t.card.fromSave then mem.loaded.getD [] else mem.current
  let origin := fun opts history => (lastVisit opts history).bind fun (s,i) => s.cursor.map (·,i)
  (t.card.prior.toList.map (origin · visits)) ++
    (t.card.excludedChoices.toList.map (origin · mem.current))

def nameModeToJson : NameMode → Json
  | .steamDefault => Json.str "steamDefault"
  | .custom profile => Json.mkObj [("custom", Json.mkObj [("profile", toJson profile)])]

def nameModeFromJson : Json → Except String NameMode
  | .str "steamDefault" => pure .steamDefault
  | j => do
    let obj ← j.getObjVal? "custom"
    return .custom (← obj.getObjValAs? Nat "profile")

def actionToJson : Action → Json
  | .advance => Json.str "advance"
  | .interrupt => Json.str "interrupt"
  | .enter index => Json.mkObj [("enter", Json.mkObj [("index", toJson index)])]
  | .choose index => Json.mkObj [("choose", Json.mkObj [("index", toJson index)])]
  | .answer yes => Json.mkObj [("answer", Json.mkObj [("yes", toJson yes)])]

def actionFromJson : Json → Except String Action
  | .str "advance" => pure .advance
  | .str "interrupt" => pure .interrupt
  | j =>
    if let .ok obj := j.getObjVal? "enter" then
      return .enter (← obj.getObjValAs? Nat "index")
    else if let .ok obj := j.getObjVal? "choose" then
      return .choose (← obj.getObjValAs? Nat "index")
    else if let .ok obj := j.getObjVal? "answer" then
      return .answer (← obj.getObjValAs? Bool "yes")
    else
      throw s!"expected Action JSON, got {j.compress}"

local instance : ToJson NameMode := ⟨nameModeToJson⟩
local instance : FromJson NameMode := ⟨nameModeFromJson⟩
local instance : ToJson Action := ⟨actionToJson⟩
local instance : FromJson Action := ⟨actionFromJson⟩

/-- Chronological runs, starting at a fresh title with the recorded name profile. -/
structure Trace where
  names : NameMode
  moves : Array (Action × Nat)
  deriving Inhabited, DecidableEq, Hashable, ToJson, FromJson

def Trace.ofPath (path : Path) : Trace :=
  ⟨path.state.names,path.moves.reverse.toArray⟩

def Trace.slice (t : Trace) (start stop : Nat) : List Action := Id.run do
  let mut offset := 0
  let mut result := []
  for (a,n) in t.moves do
    if offset ≥ stop then break
    let count := min stop (offset+n) - max start offset
    result := List.replicate count a ++ result
    offset := offset+n
  return result.reverse

def Trace.afterPrefix (t : Trace) (prefixPath : Path) : Option Moves := do
  guard (t.names == prefixPath.state.names)
  let mut rest := t.moves.toList
  for (a,n) in prefixPath.moves.reverse do
    let (b,k) :: tail := rest | none
    guard (a == b && n ≤ k)
    rest := if n == k then tail else (b,k-n)::tail
  return rest

/-- Count partial truth assignments too. Satisfying the first literal of a
    compound guard can make a later intervention productive. -/
def guardBitsBy (eval : Expr → Int) (e : Expr) (bits : Nat := 1) : Nat :=
  match e with
  | .bin .and a b | .bin .or a b => guardBitsBy eval b (guardBitsBy eval a bits)
  | other => 2 * bits + (if eval other != 0 then 1 else 0)

def guardBits (e : Expr) (regs : Store) := guardBitsBy (Expr.eval regs) e

/-- The branch value both corpus indexing and input exploration record at a site. -/
def traceFeatureAt (op : Op) (eval : Expr → Int) (action : Action) : Option Nat :=
  match op,action with
  | .test e _,_ => some (guardBitsBy eval e)
  | _,.choose i => some i
  | _,.answer b => some (if b then 1 else 0)
  | _,_ => none

inductive TraceFeature where
  | branch (site : Cursor) (value : Nat)
  | successor (src dst : String)
  | unmappedWrite (site : Cursor) (slot : Slot) (before after : Int)
  deriving BEq, Hashable, Inhabited

/-- Index in a compiled option-dispatch test. Other tests on the same register
(after the last option) are not another option. -/
def eqIndexFor (dst : Slot) : Expr → Option Nat
  | .bin .eq (.read r) (.lit n) =>
    if r == dst && n >= 0 then some n.toNat else none
  | _ => none

def menuShape (p : Program) (pos : Cursor) : Option (Slot × Array Choice) := do
  let some ins := p.fetch pos | none
  match ins.op with
  | .menu dst opts => return (dst,opts)
  | _ => none

/-- Entry PC of one option branch in the compiled dispatch chain. -/
def menuOptionEntry? (p : Program) (pos : Cursor) (index : Nat) : Option Nat := do
  let (dst,opts) ← menuShape p pos
  let mut pc := pos.pc+1
  for _ in [:opts.size+2] do
    let some ins := p.fetch ⟨pos.scene,pc⟩ | none
    match ins.op with
    | .test e off =>
      match eqIndexFor dst e with
      | some k => if k == index then return pc+1 else pc := off
      | none => none
    | _ => none
  none

/-- First PC after the option-dispatch chain. Executing a PC beyond it is a
post-menu advance rather than the menu's own terminal return. -/
def menuDispatchEnd? (p : Program) (pos : Cursor) : Option Nat := do
  let (dst,opts) ← menuShape p pos
  let mut pc := pos.pc+1
  let mut stop := pos.pc+1
  for _ in [:opts.size+2] do
    let some ins := p.fetch ⟨pos.scene,pc⟩ | none
    match ins.op with
    | .test e off =>
      match eqIndexFor dst e with
      | some _ => stop := off; pc := off
      | none => return stop
    | _ => return stop
  return stop

/-- The first semantic boundary after one recorded player choice. Only ordinary
automatic advances may intervene; a later choice/answer/interrupt is a different
input and is not this option's outcome. -/
inductive MenuOutcomeShape where
  | retry | exit | advance
  deriving DecidableEq, Repr, Inhabited

structure MenuOutcome where
  shape : MenuOutcomeShape
  steps : Nat
  trace : Nat
  hit : Hit
  start : Cursor
  /-- A bounded tail of source positions from this option's own automatic
  continuation. It is used only to bind a chapter retry edge to the same
  physical menu, never as a substitute for the boundary replay. -/
  recent : Array (Nat × Nat) := #[]
  deriving Inhabited

private structure PendingOutcome where
  menu : Cursor
  index : Nat
  boundary : Option Nat
  depth : Nat
  caller : Option Cursor
  tail : List Cursor
  advanced : Bool
  steps : Nat
  hit : Hit
  recent : Array (Nat × Nat) := #[]
  deriving Inhabited

private def pushRecent (recent : Array (Nat × Nat)) (pos : Nat × Nat) : Array (Nat × Nat) :=
  let next := recent.push pos
  if next.size > 16 then next.extract (next.size-16) next.size else next

/-- The menu's shared post-menu script, not raw PC ordering. Reaching the
dispatch end at a real instruction other than the terminal return is an advance;
reaching the return itself is the menu's own exit. -/
private def reachedPostMenu (pend : PendingOutcome) (pos : Cursor)
    (ins : Option Instr) : Bool :=
  pend.boundary == some pos.pc && pos.scene == pend.menu.scene &&
    match ins with
    | some i => i.op != .ret && i.op != .returnmenu
    | none => false

structure FormulaHit where
  hit : Hit
  cursor : Cursor
  branch : Option Bool
  events : FormulaEvents
  deriving Inhabited

/-- Chronological evidence produced only by legal VM transitions. Keep global
writes separately so a prefix can be reconstructed without retaining stores. -/
inductive ReplayEvent where
  | enter (regs : Store)
  | input (pos : Cursor) (action : Action)
  | cards (sectionId : String) (ids : Array String) (step : Nat)
  | global (flag : Nat) (value : Int)
  | transfer (save : Bool)
  deriving Inhabited

structure PromptVisit where
  source : Cursor
  previous : Option Cursor
  regs : Store
  hit : Hit

structure Corpus where
  promptVisits : Std.HashMap Cursor (Array PromptVisit) := {}
  observations : Array (Array ReplayEvent) := #[]
  formulaHits : Std.HashMap String (Array FormulaHit) := {}
  features : Array (Std.HashSet TraceFeature) := #[]
  newPoints : Array (Cursor × Checkpoint) := #[]
  traces : Array Trace := #[]
  edges : Std.HashMap String (Std.HashMap (String × String) (Array Hit)) := {}
  checkpoints : Std.HashMap UInt64 (Array (State × List (Option (Cursor × Nat)))) := {}
  pool : Std.HashMap Cursor (Array Checkpoint) := {}
  jumps : Std.HashMap (String × String) (Array Hit) := {}
  titles : Array Path := #[{}]
  titleSet : Std.HashSet State := ({} : Std.HashSet State).insert {}
  /-- The first recorded execution of each physical menu option. Coverage,
  discovery and the report all replay this exact trace interval; the trace
  number alone is never evidence. -/
  choiceHits : Std.HashMap (Cursor × Nat) Hit := {}
  /-- Classified continuations observed while indexing each trace. A truncated
  first occurrence simply contributes nothing; a later complete occurrence in
  either file order still contributes its own boundary. -/
  menuOutcomes : Std.HashMap (Cursor × Nat) (Array MenuOutcome) := {}
  optionCards : Std.HashMap String Hit := {}
  writes : Std.HashMap Cursor Hit := {}
  mappedWrites : Std.HashMap Cursor (String × Hit) := {}
  deriving Inhabited

private def addMenuOutcome (db : Corpus) (pend : PendingOutcome) (shape : MenuOutcomeShape)
    (steps : Nat) (recent : Array (Nat × Nat)) (trace : Nat) : Corpus :=
  {db with menuOutcomes := db.menuOutcomes.alter (pend.menu,pend.index) fun
    | some rows => some (rows.push ⟨shape,steps,trace,pend.hit,pend.menu,recent⟩)
    | none => some #[⟨shape,steps,trace,pend.hit,pend.menu,recent⟩]}

def Corpus.edgeHits (db : Corpus) (ch src dst : String) : Array Hit :=
  (db.edges[ch]?.bind (·[(src,dst)]?)).getD #[]

def Corpus.atSiteHits (db : Corpus) (pos : Cursor) : Array (Path × Hit) :=
  (db.pool[pos]?.getD #[]).map fun point => (point.path,point.hit)

def Corpus.atSite (db : Corpus) (pos : Cursor) : Array Path :=
  (db.atSiteHits pos).map (·.1)

private def Corpus.addTitle (db : Corpus) (path : Path) : Corpus :=
  if db.titleSet.contains path.state then db
  else {db with titles := db.titles.push path, titleSet := db.titleSet.insert path.state}

/-- Keep the most recent uninterrupted common-ending entry only for a
presentation check. Both modes produce the same starting state and choices.
`inputs` records current-run menu and dialog inputs `(pos, action)` since the
latest `.enter _`, newest first, so cached prefix checks can reconstruct fork
tapes without re-replaying history from step 0. -/
structure EdgeStart where
  state : State
  choices : Choices
  entry : Option State := none
  inputs : List (Cursor × Action) := []

def recordInput (inputs : List (Cursor × Action)) (s : State) (a : Action) : List (Cursor × Action) :=
  match a, s.cursor with
  | .enter _, _ => []
  | .choose _, some pos | .answer _, some pos => (pos, a) :: inputs
  | _, _ => inputs

def replayWithInputs (p : Program) (s : State) (mem : Choices) (inputs : List (Cursor × Action)) :
    List Action → Option (State × Choices × List (Cursor × Action))
  | [] => some (s, mem, inputs)
  | a :: rest => do
    let next ← transition p s a
    replayWithInputs p next (recordChoice p mem s a) (recordInput inputs s a) rest

abbrev TracePrefixCache := Array (Std.HashMap Nat EdgeStart)

def endingEntry (s : State) (entry : Option State) (a : Action) : Option State :=
  if a matches .enter _ | .interrupt then none
  else if s.cursor == some ⟨444,0⟩ then some s else entry

/-- Replay sorted prefix boundaries in one pass using `Solver.FastState`,
materializing `State` only when recording requested prefix offsets,
`endingEntry`, or choice states. -/
def replayTraceStarts (p : Program) (tape : Trace) (offsets : Array Nat) :
    Std.HashMap Nat EdgeStart := Id.run do
  let mut out : Std.HashMap Nat EdgeStart := {}
  let mut s : FastState := FastState.empty p.sceneTable.slotTable tape.names
  let mut mem : Choices := {}
  let mut entry : Option State := none
  let mut inputs : List (Cursor × Action) := []
  let mut offset := 0
  let mut run := 0
  let mut used := 0
  for target in offsets do
    while offset < target do
      let some (a,count) := tape.moves[run]? | return out
      if used == count then
        run := run + 1
        used := 0
        continue
      if a == .advance then
        if let some pos := s.cursor then
          let room := PackedReplay.before pos ⟨444,0⟩ (p.narrationRoom pos)
          let n := min room (min (count - used) (target - offset))
          if n > 0 then
            s := {s with cursor := some ⟨pos.scene, pos.pc + n⟩}
            used := used + n
            offset := offset + n
            continue
      let some next := (match s.cursor with
        | some pos => (p.fetch pos).bind fun ins => s.execute p pos ins.op a
        | none => match a with | .enter i => s.enter p i | _ => none) | return out
      if a matches .enter _ | .interrupt then
        entry := none
      else if s.cursor == some ⟨444,0⟩ then
        entry := some s.toState
      match a, s.cursor with
      | .enter _, _ =>
        mem := {saved := mem.saved}
        inputs := []
      | .choose i, some pos =>
        mem := {mem with current := (s.toState, i) :: mem.current}
        inputs := (pos, a) :: inputs
      | .answer _, some pos =>
        inputs := (pos, a) :: inputs
      | .advance, some pos =>
        if schoolTransfer p pos true then mem := {mem with saved := some mem.current}
        else if schoolTransfer p pos false then mem := {mem with loaded := mem.saved}
      | _, _ => pure ()
      s := next
      used := used + 1
      offset := offset + 1
    out := out.insert target ⟨s.toState,mem,entry,inputs⟩
  return out

abbrev PrefixCacheJobs := Array (Nat × _root_.Task (Except IO.Error (Std.HashMap Nat EdgeStart)))

/-- Launch leaf tasks to build a shared `TracePrefixCache` across needed traces. -/
def launchPrefixCache (p : Program) (db : Corpus)
    (needed : Std.HashMap Nat (Std.HashSet Nat)) : IO PrefixCacheJobs := do
  if needed.isEmpty then return #[]
  needed.toArray.mapM fun (traceIdx, offsetSet) => do
    let tape := db.traces[traceIdx]!
    let offsets := offsetSet.toArray.qsort (· < ·)
    let job ← IO.asTask (IO.lazyPure fun _ => replayTraceStarts p tape offsets)
    return (traceIdx, job)

/-- Join `launchPrefixCache` leaf tasks on the main thread. -/
def joinPrefixCache (traceCount : Nat) (jobs : PrefixCacheJobs) : IO TracePrefixCache := do
  let mut cache : TracePrefixCache := Array.mkArray traceCount {}
  for (traceIdx, job) in jobs do
    let computed ← IO.wait job >>= IO.ofExcept
    cache := cache.set! traceIdx computed
  return cache

/-- Build a shared `TracePrefixCache` across traces in parallel using `replayTraceStarts`. -/
def buildPrefixCache (p : Program) (db : Corpus)
    (needed : Std.HashMap Nat (Std.HashSet Nat)) : IO TracePrefixCache := do
  let jobs ← launchPrefixCache p db needed
  joinPrefixCache db.traces.size jobs

/-- Index the actual ordered observations of a replay. Title entry starts a new
run. The checker replays each reported interval with the chapter's own card set. -/
def Corpus.indexTrace (db : Corpus) (p : Program) (byPC : Tags) (tape : Trace)
    (expected : Option State := none) (trace := db.traces.size) : R Corpus := Id.run do
  unless validProfile p tape.names do return .error s!"invalid name profile in trace {trace}"
  let mut db : Corpus := {db with traces := db.traces.push tape}
  let mut departures : Std.HashMap String (List (String × Nat × Nat)) := {}
  let mut last : Std.HashMap String (Array String × Nat) := {}
  let mut current : FastPath := {state := FastState.empty p.sceneTable.slotTable tape.names, moves := []}
  let mut rows : Array ReplayEvent := #[]
  let mut events : FormulaEvents := {}
  let mut mem : Choices := {}
  let mut features : Std.HashSet TraceFeature := {}
  let mut previous : Std.HashMap String String := {}
  let mut dirty := false
  let mut previousMessage : Option Cursor := none
  let mut lastMessage : Option Cursor := none
  let mut menuPending : Option PendingOutcome := none
  let mut i := 0
  for (a,count) in tape.moves do
    let mut remaining := count
    while remaining > 0 do
      let s := current.state
      if a matches .enter _ then
        previousMessage := none
        lastMessage := none
        let st := s.toState
        rows := rows.push (.enter st.regs)
        events := { regs := st.regs.filter (·.1.bank == .g) }
        last := {}
        previous := {}
        departures := {}
        db := db.addTitle ⟨st,current.moves⟩
      if let some pos := s.cursor then
        -- Only a persistent write can change the next title during a run.
        if dirty then
          if let some ins := p.fetch pos then
            if let some restartState := s.execute p pos ins.op .interrupt then
              db := db.addTitle ⟨restartState.toState,push current.moves .interrupt⟩
              dirty := false
        if a == .advance then
          let room := min remaining (p.narrationRoom pos)
          if room > 0 then
            let n := byPC.freeRoom pos room
            if n > 0 then
              previousMessage := if n == 1 then lastMessage else some ⟨pos.scene,pos.pc+n-2⟩
              lastMessage := some ⟨pos.scene,pos.pc+n-1⟩
              let after : FastState := {s with cursor := some ⟨pos.scene,pos.pc+n⟩}
              if let some pend := menuPending then
                let advanced := pend.advanced || reachedPostMenu pend pos (p.fetch pos)
                let recent := pushRecent pend.recent
                  (pos.scene,(p.fetch pos).map (·.line) |>.getD 0)
                if after.cursor == some pend.menu then
                  db := addMenuOutcome db pend .retry (pend.steps+n) recent trace
                  menuPending := none
                else
                  menuPending := some {pend with advanced, steps := pend.steps+n, recent}
              current := ⟨after,push current.moves .advance n⟩
              i := i+n
              remaining := remaining-n
              continue
      let state := Thunk.mk fun _ => s.toState
      let mut stepHits : Array Tag := #[]
      if let some pos := s.cursor then
        if a matches .choose _ | .answer _ then rows := rows.push (.input pos a)
        let cards := byPC.sites[pos]?.getD #[]
        let mut levelHits : Array (Array Tag) := #[]
        if !cards.isEmpty then
          for (_,levelCards) in byPC.levels[pos]?.getD #[] do
            let mut matched : Array Tag := #[]
            for t in levelCards do
              if t.card.matchesFast s a mem then
                matched := matched.push t
                stepHits := stepHits.push t
            if !matched.isEmpty then
              levelHits := levelHits.push matched
        for tag in stepHits do
          features := features.insert (.successor (previous[tag.sectionId]?.getD "") tag.card.id)
          previous := previous.insert tag.sectionId tag.card.id
        if !stepHits.isEmpty then
          -- Take the strict prefix before any simultaneous card at the same stage.
          -- State-based checkpoint deduplication must never discard a formula occurrence.
          for levelCards in levelHits do
            for t in levelCards do
              if byPC.formulaArms.contains t.card.id then
                let row : FormulaHit :=
                  ⟨⟨i,i+1,trace⟩,pos,t.card.site.branch.map (·.2),{events with regs := state.get.regs.filter (·.1.bank == .g)}⟩
                db := {db with formulaHits := db.formulaHits.alter t.card.id fun hs => some ((hs.getD #[]).push row)}
            for t in levelCards do
              if byPC.formulaAtoms.contains t.card.id then events := events.record t.card
          for t in stepHits do
            if (t.card.site.action matches some (.choose _)) && !db.optionCards.contains t.card.id then
              db := {db with optionCards := db.optionCards.insert t.card.id ⟨i,i+1,trace⟩}
            for dst in t.destinations do
              let prev := (departures[dst]?.getD []).filter (·.1 != t.card.id)
              departures := departures.insert dst ((t.card.id,i,t.card.site.order)::prev)
          for t in stepHits do
            for (src,start,level) in departures[t.card.id]?.getD [] do
              if start < i || level < t.card.site.order || t.sectionId != (stepHits.find? (·.card.id == src)).get!.sectionId then
                db := {db with jumps := db.jumps.alter (src,t.card.id) (fun hs =>
                  some ((hs.getD #[]).push ⟨start,i+1,trace⟩))}
        let isMenu := a matches .choose _
        if isMenu || (a matches .answer _) || byPC.sites.contains pos then
          let visit : Hit := ⟨i,i+1,trace⟩
          let points := db.pool[pos]?.getD #[]
          let origins := originsAt cards mem
          let keyHash := mixHash s.stateHash (hash origins)
          let bucket := db.checkpoints[keyHash]?.getD #[]
          unless bucket.any (fun (st',orig') => orig' == origins && s.eqState st') do
            let st := state.get
            let point : Checkpoint := ⟨⟨st,current.moves⟩,mem,visit,origins⟩
            db := {db with
              checkpoints := db.checkpoints.insert keyHash (bucket.push (st,origins))
              pool := db.pool.insert pos (points.push point)
              newPoints := db.newPoints.push (pos,point)}
        if let .choose n := a then
          if let some source := lastMessage then
            let visit : PromptVisit := ⟨source,previousMessage,state.get.regs,⟨i,i+1,trace⟩⟩
            db := {db with promptVisits := db.promptVisits.alter pos fun vs => some ((vs.getD #[]).push visit)}
          db := {db with choiceHits := db.choiceHits.insertIfNew (pos,n) ⟨i,i+1,trace⟩}
        for groupHits in levelHits do
          let mut groups : Std.HashMap String (Array String) := {}
          for t in groupHits do
            let ids := groups[t.sectionId]?.getD #[]
            unless ids.contains t.card.id do groups := groups.insert t.sectionId (ids.push t.card.id)
          for (ch,ids) in groups do
            rows := rows.push (.cards ch ids i)
            if let some (sources,startIndex) := last[ch]? then
              if let #[src] := sources then
                if let #[dst] := ids then
                  let edges := db.edges[ch]?.getD {}
                  let edgeHits := (edges[(src,dst)]?.getD #[]).push ⟨startIndex,i+1,trace⟩
                  db := {db with edges := db.edges.insert ch (edges.insert (src,dst) edgeHits)}
            last := last.insert ch (ids,i)
      let ins := s.cursor.bind (p.fetch ·)
      if let some pos := s.cursor then
        if a == .advance && (ins.map Instr.op matches some (.nar (some _))) then
          previousMessage := lastMessage
          lastMessage := some pos
      let next : Option FastState := match s.cursor with
        | some pos => ins.bind fun op => s.execute p pos op.op a
        | none => match a with | .enter idx => s.enter p idx | _ => none
      let some nextState := next | return .error s!"illegal action at trace {trace} step {i}"
      if let some pend := menuPending then
        if a != .advance then
          -- A later choice/answer/interrupt is a different input. Discard this
          -- candidate before any boundary test can book it as the outcome.
          menuPending := none
        else if nextState.cursor.isNone then
          menuPending := none
        else
          let advanced := pend.advanced ||
            (match s.cursor with
             | some c => reachedPostMenu pend c ins
             | none => false)
          let steps := pend.steps+1
          let recent := pushRecent pend.recent
            (match s.cursor with
             | some c => (c.scene,(p.fetch c).map (·.line) |>.getD 0)
             | none => (0,0))
          if nextState.cursor == some pend.menu then
            db := addMenuOutcome db pend .retry steps recent trace
            menuPending := none
          else if ins.any (fun i => i.op == .ret) && nextState.stack.length < pend.depth then
            if nextState.cursor == pend.caller && nextState.stack == pend.tail then
              db := addMenuOutcome db pend (if advanced then .advance else .exit) steps recent trace
            menuPending := none
          else
            menuPending := some {pend with advanced, steps, recent}
      if let .choose n := a then
        if let some pos := s.cursor then
          menuPending := some
            ⟨pos,n,menuDispatchEnd? p pos,s.stack.length,s.stack.head?,s.stack.tail,
              false,0,⟨i,i+1,trace⟩,#[]⟩
      let t : FastPath := ⟨nextState,push current.moves a⟩
      if let some pos := s.cursor then
        let feature := ins.bind fun i => traceFeatureAt i.op s.regs.eval a
        if let some value := feature then features := features.insert (.branch pos value)
        if a == .advance then
          if schoolTransfer p pos true then rows := rows.push (.transfer true)
          if schoolTransfer p pos false then rows := rows.push (.transfer false)
        if let some (.set slot _) := ins.map Instr.op then
          if a == .advance && slot.bank == .g then
            rows := rows.push (.global slot.index (nextState.regs.read slot))
          if slot.bank == .g && s.regs.read slot != nextState.regs.read slot then
            dirty := true
            let hit : Hit := ⟨i,i+1,trace⟩
            unless db.writes.contains pos do db := {db with writes := db.writes.insert pos hit}
            if let some tag := stepHits[0]? then
              unless db.mappedWrites.contains pos do
                db := {db with mappedWrites := db.mappedWrites.insert pos (tag.card.id,hit)}
            else
              features := features.insert (.unmappedWrite pos slot (s.regs.read slot) (nextState.regs.read slot))
      let historyState : State :=
        if (a matches .choose _) && s.cursor.any byPC.historySites.contains then state.get
        else {cursor := s.cursor}
      mem := byPC.record p mem historyState a
      current := t
      i := i+1
      remaining := remaining-1
  let finalState := current.state.toState
  unless expected.all (· == finalState) do return .error "corpus endpoint disagrees with replay"
  if finalState.cursor.isNone then
    db := db.addTitle ⟨finalState,current.moves⟩
  return .ok {db with observations := db.observations.push rows, features := db.features.push features}

def Corpus.add (db : Corpus) (p : Program) (byPC : Tags) (path : Path) : R Corpus :=
  db.indexTrace p byPC (.ofPath path) (some path.state)

def extract (db : Corpus) (p : Program) (h : Hit) : R Certificate := do
  let some run := db.traces[h.trace]? | throw "unknown trace"
  let history := run.slice 0 h.start
  let actions := run.slice h.start h.stop
  let some target := replay p {names := run.names} (history ++ actions) | throw "invalid trace interval"
  return ⟨run.names,history,actions,target⟩

private def keepFirst {α β : Type} [BEq α] [Hashable α] (old incoming : Std.HashMap α β) :=
  incoming.fold (fun out k v => if out.contains k then out else out.insert k v) old

/-- Each local trace already uses its final trace number. Append observations in
file order, keeping the earliest checkpoint and witness for first-hit indexes. -/
def Corpus.mergeTrace (db part : Corpus) : Corpus := Id.run do
  let mut edges := db.edges
  for (ch,entries) in part.edges do
    let merged := entries.fold (fun m k hs => m.insert k ((m[k]?.getD #[]) ++ hs)) (edges[ch]?.getD {})
    edges := edges.insert ch merged
  let mut pool := db.pool
  let mut keys := db.checkpoints
  let mut points := db.newPoints
  for (pos,point) in part.newPoints do
    let key := (point.path.state,point.origins)
    let keyHash := mixHash point.path.state.stateHash (hash point.origins)
    let bucket := keys[keyHash]?.getD #[]
    unless bucket.contains key do
      keys := keys.insert keyHash (bucket.push key)
      pool := pool.insert pos ((pool[pos]?.getD #[]).push point)
      points := points.push (pos,point)
  let mut titles := db.titles
  let mut titleSet := db.titleSet
  for t in part.titles do
    unless titleSet.contains t.state do
      titleSet := titleSet.insert t.state
      titles := titles.push t
  return {
    formulaHits := part.formulaHits.fold (fun m k hs => m.insert k ((m[k]?.getD #[]) ++ hs)) db.formulaHits
    features := db.features ++ part.features
    traces := db.traces ++ part.traces
    observations := db.observations ++ part.observations
    newPoints := points
    checkpoints := keys
    pool, edges, titles, titleSet
    promptVisits := part.promptVisits.fold (fun m k vs => m.insert k ((m[k]?.getD #[]) ++ vs)) db.promptVisits
    choiceHits := keepFirst db.choiceHits part.choiceHits
    menuOutcomes := part.menuOutcomes.fold (fun m k hs =>
      m.insert k ((m[k]?.getD #[]) ++ hs)) db.menuOutcomes
    jumps := part.jumps.fold (fun m k hs => m.insert k ((m[k]?.getD #[]) ++ hs)) db.jumps
    optionCards := keepFirst db.optionCards part.optionCards
    writes := keepFirst db.writes part.writes
    mappedWrites := keepFirst db.mappedWrites part.mappedWrites }

def Corpus.indexTapes (p : Program) (idx : Tags) (tapes : Array Trace) (offset := 0) : IO Corpus := do
  let mut db : Corpus := {}
  -- Bound the number of live partial indexes while long tapes are replaying.
  for base in [:tapes.size:16] do
    let mut jobs := #[]
    for i in [base:min tapes.size (base+16)] do
      let tape := tapes[i]!
      jobs := jobs.push (← IO.asTask do
        let result ← IO.lazyPure fun _ => ({} : Corpus).indexTrace p idx tape none (offset+i)
        IO.ofExcept result)
    for job in jobs do db := db.mergeTrace (← IO.wait job >>= IO.ofExcept)
  return db

def Corpus.read (p : Program) (index : Tags) (file : System.FilePath) : IO Corpus := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let tapes ← IO.ofExcept (fromJson? (α := Array Trace) json)
  let tapes := tapes.map fun t =>
    let normalized := t.moves.foldl (fun ms (a,n) => push ms a n) []
    {t with moves := normalized.reverse.toArray}
  indexTapes p index tapes

def writeTapes (tapes : Array Trace) (file : System.FilePath) : IO Unit := do
  let tmp : System.FilePath := file.toString ++ s!".{← IO.Process.getPID}.{← IO.monoNanosNow}.tmp"
  try
    IO.FS.withFile tmp .writeNew fun out => out.putStrLn (toJson tapes).compress
    IO.FS.rename tmp file
  finally
    if ← tmp.pathExists then IO.FS.removeFile tmp

abbrev Proved := Std.HashMap (String × String) Hit

inductive Domain where
  | graph | history | persistent | menus | jumps | badges
  deriving DecidableEq, Inhabited

structure VerifyOptions where
  /-- Replay a raw `Array Trace` cache without writing anything. -/
  corpus : Option System.FilePath := none
  /-- Write the final in-memory traces as raw `Array Trace` JSON. -/
  saveCorpus : Option System.FilePath := none
  sectionId : Option String := none
  only : Option Domain := none
  strict : Bool := false
  output : Option String := none
  deriving Inhabited

def VerifyOptions.includes (opts : VerifyOptions) (domain : Domain) := opts.only.all (· == domain)

def VerifyOptions.sectionMatches (opts : VerifyOptions) (sectionId : String) : Bool :=
  opts.sectionId.all (· == sectionId)

/-- The Nagisa light outcomes share one restricted section scope. -/
def VerifyOptions.lights (opts : VerifyOptions) (book : Array Guide.Section) : Bool :=
  opts.includes .persistent && (opts.sectionId.isNone || book.any fun ch => opts.sectionMatches ch.sectionId && !(ch.lightOutcomes.getD #[]).isEmpty)

def VerifyOptions.checkCorpusModes (opts : VerifyOptions) : Except String Unit := do
  if opts.corpus.isSome && opts.saveCorpus.isSome then
    throw "--corpus and --save-corpus are mutually exclusive"

def parseOptions (args : List String) : Except String VerifyOptions := do
  let rec parse (opts : VerifyOptions) : List String → Except String VerifyOptions
    | [] => do
      opts.checkCorpusModes
      return opts
    | "--section" :: id :: rest => parse {opts with sectionId := some id} rest
    | "--only" :: value :: rest => do
      let domain ← match value with
        | "graph" => pure Domain.graph
        | "history" => pure Domain.history
        | "persistent" => pure Domain.persistent
        | "menus" => pure Domain.menus
        | "badges" => pure Domain.badges
        | "jumps" => pure Domain.jumps
        | _ => throw s!"unknown verification domain {value}"
      parse {opts with only := some domain} rest
    | "--strict-gaps" :: rest => parse {opts with strict := true} rest
    | "--json" :: file :: rest | "export-json" :: file :: rest =>
      parse {opts with output := some file} rest
    | "--corpus" :: file :: rest => do
      if opts.corpus.isSome then throw "choose one corpus file"
      parse {opts with corpus := some file} rest
    | "--save-corpus" :: file :: rest => do
      if opts.saveCorpus.isSome then throw "choose one corpus output file"
      parse {opts with saveCorpus := some file} rest
    | flag :: _ => throw s!"unknown or incomplete option {flag}"
  parse {} args

end Clannad.Verify
