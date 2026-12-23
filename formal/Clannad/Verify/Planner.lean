import Clannad.Verify.Corpus

namespace Clannad.Verify.Planner
open Lean

structure Requirement where
  kind : String
  minimum : Option Int
  maximum : Option Int
  exact : Option Int
  deriving FromJson, Inhabited

structure Gate where
  kind : String
  key : Option String
  accepts : Option (Array (Option String))
  school : Option Bool
  flag : Option Nat
  «matches» : Option Bool
  requirement : Option Requirement
  deriving FromJson, Inhabited

structure Edge where
  to : String
  gates : Option (Array Gate)
  unresolved : Option Bool
  deriving FromJson, Inhabited

structure Award where
  flag : Nat
  orbs : Int
  deriving FromJson, Inhabited

structure Node where
  id : String
  gates : Option (Array Gate)
  edges : Array Edge
  pick : Option (String × String)
  seen : Option Bool
  award : Option Award
  deriving FromJson, Inhabited

structure Answer where
  flags : Array Nat
  value : String
  deriving FromJson, Inhabited

structure Record where
  question : String
  answers : Array Answer
  fallback : Option String
  deriving FromJson, Inhabited

structure School where
  requires : Nat
  records : Array Record
  deriving FromJson, Inhabited

structure Transfers where
  keys : Array String
  runs : Array (Array Gate)
  deriving FromJson, Inhabited

structure Resume where
  start : String
  current : Array (String × Option String)
  school : Array (String × Option String)
  orbs : Int
  clears : Array Nat
  accepted : Bool
  deriving FromJson, Inhabited

structure Binding where
  scriptMenuId : String
  parentId : String
  choiceNodes : Array (Option String)
  scope : Option Guide.ScriptGuard
  additionalScope : Option (Array Guide.ScriptGuard)
  dateWrites : Option (Array Guide.SourceLine)
  round : Option Guide.Round
  deriving FromJson, Inhabited

structure Alternative where
  choice : String
  targets : Array String
  deriving FromJson, Inhabited

structure Export where
  hints : Array (Array String)
  clears : RBMap String String compare
  menus : Array Binding
  forks : RBMap String (RBMap String (Array Alternative) compare) compare
  nodes : Array Node
  school : School
  transfers : Transfers
  endings : Array (String × Nat)
  resumes : Array Resume
  deriving FromJson, Inhabited

def load (file : System.FilePath := "planner-graph.json") : IO Export := do
  unless ← file.pathExists do
    throw (IO.userError s!"missing {file}, run node ../scripts/planner/export-planner-graph.ts {file}")
  IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

abbrev History := Std.HashMap String String
abbrev Nodes := Std.HashMap String Node

structure Frame where
  current : History := {}
  school : History := {}
  regs : Store := []
  deriving Inhabited

def Frame.g (s : Frame) (i : Nat) := s.regs.read ⟨.g,i⟩

def permits (s : Frame) (gate : Gate) : Bool := Id.run do
  match gate.kind with
  | "history" =>
    let h := if gate.school == some true then s.school else s.current
    return gate.accepts.any (·.contains h[gate.key.getD ""]?)
  | "clear" => return gate.flag.any fun i => some (s.g i != 0) == gate.matches
  | "progress" =>
    let some r := gate.requirement | return false
    let n := s.g 0
    return r.kind == "orbs" && some (r.minimum.all (· ≤ n) && r.maximum.all (n ≤ ·) &&
      r.exact.all (· == n)) == gate.matches
  | _ => return false

def enabled (nodes : Nodes) (s : Frame) (id : String) : List String := Id.run do
  let some n := nodes[id]? | return []
  return (n.edges.toList.filterMap fun e => do
    guard (e.unresolved != some true && (e.gates.getD #[]).all (permits s))
    let child ← nodes[e.to]?
    guard ((child.gates.getD #[]).all (permits s))
    return e.to).eraseDups

abbrev Results := Std.HashMap String Finding

def record (out : Results) (id : String) (ok : Bool) (msg : String) : Results :=
  if out[id]?.any (fun f => (ok && f.status == "PASS") || f.status == "ERROR") then out else
  out.insert id (finding "planner" id (if ok then "PASS" else "ERROR") msg none)

def expect (out : Results) (id : String) : Results :=
  out.insertIfNew id (finding "planner" id "EVIDENCE_GAP" "no checked VM occurrence" none)

def transfer (g : Export) (s : Frame) (out : Results) : Results := Id.run do
  let mut out := out
  let mut decoded : History := {}
  for r in g.school.records do
    let a := r.answers.find? fun a => a.flags.any fun i => s.g i != 0
    let value := (a.map (·.value)).orElse fun _ => r.fallback
    if let some v := value then decoded := decoded.insert r.question v
    -- A zero bit can represent both absence and the fallback option.
    -- They must agree on every consuming school gate.
    let agrees := fun (gate : Gate) => gate.school != some true || gate.key != some r.question ||
      permits s gate == permits {s with school := decoded} gate
    out := record out ("school/" ++ r.question) (g.school.requires == 1 && s.g 1 == 1 &&
      g.transfers.keys.contains r.question &&
      (value == s.school[r.question]? || (s.school[r.question]?.isNone && value == r.fallback &&
        g.nodes.all fun n => (n.gates.getD #[]).all agrees &&
          n.edges.all fun e => (e.gates.getD #[]).all agrees)))
      s!"archive {value} vs School Life {s.school[r.question]?}"
  return record out "school/runs" ([s.school,decoded].all fun h => g.transfers.runs.any fun run =>
    run.all (permits {s with current := h})) "joint School Life answers at VM load"

def resumeId (r : Resume) : String :=
  let fields := fun (h : Array (String × Option String)) =>
    String.intercalate "," ((h.qsort (·.1 < ·.1)).toList.map fun (k,v) => k ++ "=" ++ v.getD "-")
  s!"resume/{r.start}/{fields r.current}" ++
    (if r.school.isEmpty then "" else "/school/" ++ fields r.school) ++
    s!"/orbs/{r.orbs}/clears/" ++
    (if r.clears.isEmpty then "-" else String.intercalate "," ((r.clears.qsort (· < ·)).toList.map toString))

abbrev Picks := Std.HashMap String (String × String)

private def observe (nodes : Nodes) (picks : Picks) (s : Frame) (id : String) : Frame := Id.run do
  let mut h := s.current
  if let some (key,value) := picks[id]? then h := h.insert key value
  if nodes[id]?.any (·.seen == some true) then h := h.insert id id
  return {s with current := h}

private def mergeFinding (prev next : Finding) : Finding :=
  if prev.status == "ERROR" then prev
  else if next.status == "ERROR" then next
  else if prev.status == "PASS" then prev
  else if next.status == "PASS" then next
  else prev

private def mergeResults (left right : Results) : Results :=
  right.fold (fun acc id f =>
    match acc[id]? with
    | some prev => acc.insert id (mergeFinding prev f)
    | none => acc.insert id f) left

private inductive FrameEvent where
  | enter
  | card (id : String)
  | transfer
  deriving Inhabited

/-- Replay a path on the VM once without consulting candidate `nodes`, recording
only the corpus-level frame events needed to rebuild `Frame` for any candidate. -/
private def traceFrameEvents (p : Program) (idx : Tags) (names : NameMode)
    (history : List Action) : Option (State × Array FrameEvent) := Id.run do
  let mut s : State := {names}
  let mut events : Array FrameEvent := #[]
  let mut mem : Choices := {}
  for a in history do
    if a matches .enter _ then events := events.push .enter
    if let some pos := s.cursor then
      for tag in idx.ordered[pos]?.getD #[] do
        if tag.card.matches s a mem then events := events.push (.card tag.card.id)
      if a == .advance && schoolTransfer p pos true then events := events.push .transfer
    mem := idx.record p mem s a
    let some t := transition p s a | return none
    s := t
  return some (s, events)

private def replayFrame (nodes : Nodes) (picks : Picks) (regs : Store)
    (events : Array FrameEvent) : Frame := Id.run do
  let mut frame : Frame := {}
  for ev in events do
    match ev with
    | .enter => frame := {school := frame.school}
    | .card id => frame := observe nodes picks frame id
    | .transfer => frame := {frame with school := frame.current}
  return {frame with regs}

/-- Repeat a witnessed run from a reachable title. Timing can change after
a clear, so consume inputs only when the VM actually asks for them. -/
private def revisit (p : Program) (title : Solver.Path) (inputs : List Action) (gate : Cursor)
    (fuel : Nat) : Option Solver.Path := Id.run do
  let mut s := title
  let mut pending := inputs
  let mut left := fuel
  while left > 0 do
    if s.state.cursor == some gate then return some s
    if let some pos := s.state.cursor then
      let n := p.narrationRoom pos
      if n > 0 then
        s := s.afterNarrations pos n
        left := left-n
        continue
    if let some next := s.step p .advance then s := next
    else
      let a :: rest := pending | return none
      let some next := s.step p a | return none
      s := next
      pending := rest
    left := left-1
  return none

private def repeatState (p : Program) (db : Corpus) (gate : Cursor) (flag : Nat)
    (history : List Action) : Option Solver.Path := Id.run do
  let cleared := fun (s : State) => s.regs.read ⟨.g,flag⟩ == 1
  for pt in db.pool[gate]?.getD #[] do
    if cleared pt.path.state then return some pt.path
  let mut inputs := []
  for a in history do
    if a matches .enter _ then inputs := []
    if a != .advance then inputs := a :: inputs
  for path in db.titles do
    if !cleared path.state then continue
    if let some s := revisit p path inputs.reverse gate (history.length*2) then
      if cleared s.state then return some s
  return none

private structure RepeatAwardWitness where
  repeatRegs : Store
  repeatEvents : Array FrameEvent
  repeatDelta : Int
  nextMatchesExit : Bool
  bypass : Option String
  deriving Inhabited

private structure FirstAwardWitness where
  priorFrom : String
  explicit : Bool
  origin : String
  repeatCheck : Option RepeatAwardWitness
  deriving Inhabited

private structure AwardWitness where
  startRegs : Store
  postRegs : Store
  firstEvents : Array FrameEvent
  firstDelta : Int
  firstCheck : Option FirstAwardWitness
  deriving Inhabited

private structure PreparedAward where
  ch : Guide.Section
  award : Guide.ClearAward
  cost : Bool
  witness : Option AwardWitness
  deriving Inhabited

private def prepareAward (p : Program) (c : Catalog) (idx : Tags) (db : Corpus)
    (ch : Guide.Section) (a : Guide.ClearAward) : PreparedAward := Id.run do
  let cost := (ch.lightOutcomes.getD #[]).any (·.cardId == a.cardId)
  let .ok (w,bs) := clearAwardBindings p c ch a | return ⟨ch,a,cost,none⟩
  let some hit := db.writes[w]? | return ⟨ch,a,cost,none⟩
  let tape := db.traces[hit.trace]!
  let history := tape.slice 0 (hit.start-1)
  let some (start,firstEvents) := traceFrameEvents p idx tape.names history | return ⟨ch,a,cost,none⟩
  let gate := Cursor.mk w.scene (w.pc-1)
  if start.cursor != some gate then return ⟨ch,a,cost,none⟩
  let some post := replay p start (List.replicate bs[0]!.span .advance) | return ⟨ch,a,cost,none⟩
  let delta := fun (s t : State) => t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩
  let witness : AwardWitness := ⟨start.regs,post.regs,firstEvents,delta start post,none⟩
  let firstOnly : PreparedAward := ⟨ch,a,cost,some witness⟩
  if cost then return firstOnly
  let some prior := ch.edges.find? (·.to == a.cardId) | return firstOnly
  let some fork := ch.edges.find? (·.to == prior.fromId) | return firstOnly
  let explicit := (c.goals[fork.fromId]?.getD #[]).any (·.cursor == gate) ||
    c.nodes[fork.fromId]?.any fun n => (n.scriptPoints.getD #[]).any fun pt =>
      pt.predicate.any fun guard => (sceneId guard.scene).toOption == some gate.scene &&
        (p.fetch gate).any (·.line == guard.line)
  let origin := fork.fromId
  let repeatCheck : Option RepeatAwardWitness := do
    let path ← repeatState p db gate a.flag history
    let (repeated,repeatEvents) ← traceFrameEvents p idx path.state.names (Solver.expand path.moves)
    let next ← transition p repeated .advance
    let some ⟨_,.test _ exitPC⟩ := p.fetch gate | none
    let bypass := (ch.edges.find? fun e => e.fromId == origin && e.to != prior.fromId).map (·.to)
    return ⟨repeated.regs,repeatEvents,delta repeated next,
      next.cursor == some ⟨gate.scene,exitPC⟩,bypass⟩
  let firstCheck := some (FirstAwardWitness.mk prior.fromId explicit origin repeatCheck)
  return ⟨ch,a,cost,some {witness with firstCheck}⟩

private def evalAward (nodes : Nodes) (picks : Picks) (pa : PreparedAward) (out : Results) : Results := Id.run do
  let a := pa.award
  let first := "award/" ++ a.cardId
  let again := "repeat/" ++ a.cardId
  let out := expect out first
  let out := if pa.cost then out else expect out again
  let some aw := pa.witness | return out
  let op := nodes[a.cardId]?.bind (·.award)
  let valid := op.any fun effect => effect.flag == a.flag && effect.orbs == aw.firstDelta &&
    aw.postRegs.read ⟨.g,effect.flag⟩ == 1 && aw.startRegs.read ⟨.g,effect.flag⟩ == 0
  let out := record out first valid s!"VM G[{a.flag}] set, orb delta {aw.firstDelta}"
  if pa.cost then return out
  let some fc := aw.firstCheck | return out
  let firstFrame := replayFrame nodes picks aw.startRegs aw.firstEvents
  let steps := enabled nodes firstFrame fc.origin
  let out := record out first (fc.explicit && enabled nodes firstFrame fc.priorFrom == [a.cardId] &&
    steps == [fc.priorFrom]) s!"first award blocked at {fc.origin}: {steps}"
  let some rc := fc.repeatCheck | return out
  let frame := replayFrame nodes picks rc.repeatRegs rc.repeatEvents
  let enabledAgain := enabled nodes frame fc.origin
  -- Entering a bypass card still runs its compiled first-clear update.
  let compiledDelta := match enabledAgain with
    | [id] => match nodes[id]?.bind (·.award) with
      | some effect => if frame.g effect.flag == 0 then effect.orbs else 0
      | none => 0
    | _ => 0
  let ok := fc.explicit && compiledDelta == rc.repeatDelta && rc.nextMatchesExit && rc.repeatDelta == 0 &&
    enabledAgain == rc.bypass.toList && rc.bypass.any fun arm =>
      (pa.ch.edges.find? (·.fromId == arm)).any fun edge =>
        enabled nodes frame arm == [edge.to]
  return record out again ok s!"VM G[{a.flag}] bypass at {fc.origin}, delta {rc.repeatDelta}, compiled delta {compiledDelta}, enabled {enabledAgain}"

/-- Resolve a physical answer independently of the compiled pick update.
A chapter alias may share the answer only within the same occurrence. -/
private def answers (table : Guide.Menus) : Std.HashMap String (String × String) := Id.run do
  let live := (table.bindings.filter (·.role == "live-choice")).qsort (·.parentId < ·.parentId)
  let mut picks := {}
  for m in live do
    let some first := live.find? (fun k => k.scriptMenuId == m.scriptMenuId &&
      k.scope == m.scope && k.additionalScope == m.additionalScope &&
      k.dateWrites == m.dateWrites && k.round == m.round) | continue
    for opt in m.choices do
      let some id := opt.nodeId | continue
      if opt.extra == some true then continue
      let value := (first.choices[opt.index]?.bind (·.nodeId)).getD id
      picks := picks.insert id (first.parentId,value)
  return picks

structure Fork where
  menu : String
  choice : String
  goal : String
  other : String
  target : String
  deriving Inhabited

def Fork.id (f : Fork) := s!"fork/{f.menu}/{f.choice}/{f.goal}/{f.other}/{f.target}"

private def associations (g : Export) : Array Fork := Id.run do
  let mut result := #[]
  for (choice,goals) in g.forks.toList do
    let menu := (g.menus.find? (·.choiceNodes.contains (some choice))).map (·.parentId)
    for (goal,alts) in goals.toList do
      for alt in alts do
        for target in alt.targets do
          result := result.push ⟨menu.getD "?",choice,goal,alt.choice,target⟩
  return result

structure BaseSuggestions where
  nextSeq : Std.HashMap (Nat × Cursor × Action) Nat := {}
  nextId : Nat := 1
  byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  deriving Inhabited

private structure SuggestionChunk where
  nodes : Array (Nat × Cursor × Action) := #[(0, ⟨0,0⟩, .advance)]
  byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  deriving Inhabited

private def prepareSuggestionChunk (db : Corpus) (start stop : Nat) : SuggestionChunk := Id.run do
  let mut nodes : Array (Nat × Cursor × Action) := #[(0, ⟨0,0⟩, .advance)]
  let mut nextSeq : Std.HashMap (Nat × Cursor × Action) Nat := {}
  let mut seen : Std.HashMap String (Std.HashSet Nat) := {}
  let mut byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  for traceIdx in [start:stop] do
    let rows := db.observations[traceIdx]!
    let mut tape : InputTape := {}
    let mut seqId : Nat := 0
    for row in rows do
      match row with
      | .enter _ => tape := {}; seqId := 0
      | .input pos a =>
        tape := tape.alter pos fun arr => some ((arr.getD #[]).push a)
        let key := (seqId, pos, a)
        match nextSeq[key]? with
        | some nid => seqId := nid
        | none =>
          let nid := nodes.size
          nodes := nodes.push key
          nextSeq := nextSeq.insert key nid
          seqId := nid
      | .cards _ ids _ =>
        for id in ids do
          if (seen[id]?).any (·.contains seqId) then continue
          seen := seen.alter id fun s => some ((s.getD {}).insert seqId)
          byCard := byCard.alter id fun arr => some ((arr.getD #[]).push (seqId, tape))
      | _ => pure ()
  return ⟨nodes, byCard⟩

private def mergeSuggestionChunks (chunks : Array SuggestionChunk) : BaseSuggestions := Id.run do
  let mut nextSeq : Std.HashMap (Nat × Cursor × Action) Nat := {}
  let mut nextId : Nat := 1
  let mut seen : Std.HashMap String (Std.HashSet Nat) := {}
  let mut byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  for chunk in chunks do
    let mut remap : Array Nat := Array.mkArray chunk.nodes.size 0
    for i in [1:chunk.nodes.size] do
      let (parent, pos, a) := chunk.nodes[i]!
      let gp := remap[parent]!
      let key := (gp, pos, a)
      match nextSeq[key]? with
      | some gid => remap := remap.set! i gid
      | none =>
        let gid := nextId
        nextId := nextId + 1
        nextSeq := nextSeq.insert key gid
        remap := remap.set! i gid
    for (id, entries) in chunk.byCard do
      for (localSeqId, tape) in entries do
        let gid := remap[localSeqId]!
        if (seen[id]?).any (·.contains gid) then continue
        seen := seen.alter id fun s => some ((s.getD {}).insert gid)
        byCard := byCard.alter id fun arr => some ((arr.getD #[]).push (gid, tape))
  return ⟨nextSeq, nextId, byCard⟩

/-- Precompute deduplicated corpus input tapes once per card ID. Reuse inputs
only by physical position, never the donor's registers, history or reachability. -/
private def prepareSuggestions (db : Corpus) : BaseSuggestions :=
  mergeSuggestionChunks #[prepareSuggestionChunk db 0 db.observations.size]

private def launchPrepareSuggestions (db : Corpus) :
    IO (Array (_root_.Task (Except IO.Error SuggestionChunk))) := do
  let n := db.observations.size
  if n == 0 then return #[]
  if n <= 64 then
    return #[← IO.asTask (IO.lazyPure fun _ => prepareSuggestionChunk db 0 n)]
  let chunkSize := max 1 ((n + 7) / 8)
  let mut jobs := #[]
  let mut pos := 0
  while pos < n do
    let start := pos
    let stop := min n (pos + chunkSize)
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ => prepareSuggestionChunk db start stop))
    pos := stop
  return jobs

private def joinPrepareSuggestions (jobs : Array (_root_.Task (Except IO.Error SuggestionChunk))) :
    IO BaseSuggestions := do
  let mut chunks := Array.mkEmpty jobs.size
  for job in jobs do
    chunks := chunks.push (← IO.wait job >>= IO.ofExcept)
  return mergeSuggestionChunks chunks

/-- Merge candidate guided observations ahead of precomputed corpus suggestions,
preserving the exact ordering and deduplication of `extra.observations ++ db.observations`. -/
private def mergeSuggestions (extra : Corpus) (base : BaseSuggestions) (goals : Std.HashSet String) :
    Std.HashMap String (Array InputTape) := Id.run do
  let mut result : Std.HashMap String (Array InputTape) := {}
  let mut seen : Std.HashMap String (Std.HashSet Nat) := {}
  let mut nextSeq := base.nextSeq
  let mut nextId := base.nextId
  for rows in extra.observations do
    let mut tape : InputTape := {}
    let mut seqId : Nat := 0
    for row in rows do
      match row with
      | .enter _ => tape := {}; seqId := 0
      | .input pos a =>
        tape := tape.alter pos fun arr => some ((arr.getD #[]).push a)
        let key := (seqId, pos, a)
        match nextSeq[key]? with
        | some nid => seqId := nid
        | none =>
          let nid := nextId
          nextId := nextId + 1
          nextSeq := nextSeq.insert key nid
          seqId := nid
      | .cards _ ids _ =>
        for id in ids do
          if !goals.contains id || (seen[id]?).any (·.contains seqId) then continue
          seen := seen.alter id fun s => some ((s.getD {}).insert seqId)
          result := result.alter id fun arr => some ((arr.getD #[]).push tape)
      | _ => pure ()
  for id in goals do
    for (seqId, tape) in base.byCard[id]?.getD #[] do
      if (seen[id]?).any (·.contains seqId) then continue
      seen := seen.alter id fun s => some ((s.getD {}).insert seqId)
      result := result.alter id fun arr => some ((arr.getD #[]).push tape)
  return result

private inductive Reached where
  | hit (detail : String)
  | excluded (detail : String)
  | unknown
  deriving Inhabited

private def fastTransition (p : Program) (s : Solver.FastState) (a : Action) : Option Solver.FastState :=
  match s.cursor with
  | some pos => (p.fetch pos).bind fun ins => s.execute p pos ins.op a
  | none => match a with | .enter i => s.enter p i | _ => none

private structure PreparedCardSites where
  sites : Array CardSite := #[]
  byCursor : Std.HashMap Cursor (Array CardSite) := {}
  historyCursors : Std.HashSet Cursor := {}
  hasHistory : Bool := false
  deriving Inhabited

private def prepareCardSites (sites : Array CardSite) : PreparedCardSites := Id.run do
  let mut byCursor : Std.HashMap Cursor (Array CardSite) := {}
  let mut historyCursors : Std.HashSet Cursor := {}
  for site in sites do
    byCursor := byCursor.alter site.site.cursor fun arr => some ((arr.getD #[]).push site)
    for opts in site.excludedChoices do
      for o in opts do historyCursors := historyCursors.insert o.cursor
    if let some opts := site.prior then
      for o in opts do historyCursors := historyCursors.insert o.cursor
  return ⟨sites, byCursor, historyCursors, !historyCursors.isEmpty⟩

private def recordChoiceFast (p : Program) (historyCursors : Std.HashSet Cursor) (mem : Choices)
    (s : Solver.FastState) (a : Action) : Choices :=
  match a, s.cursor with
  | .enter _, _ => {saved := mem.saved}
  | .choose i, some pos =>
    if historyCursors.contains pos then
      {mem with current := (s.toState, i) :: mem.current}
    else mem
  | .advance, some pos =>
    if schoolTransfer p pos true then {mem with saved := some mem.current}
    else if schoolTransfer p pos false then {mem with loaded := mem.saved}
    else mem
  | _, _ => mem

private def runArm (p : Program) (pt : Checkpoint) (a : Action) (targetSites : PreparedCardSites)
    (award : Option Guide.ClearAward) (tape : InputTape) (fixedOnly := false) : Reached := Id.run do
  if targetSites.sites.isEmpty then return .unknown
  let start := pt.path.state
  let startFast := Solver.FastState.ofState start p.sceneTable.slotTable
  let some chosen := fastTransition p startFast a | return .unknown
  let mut s := chosen
  let mut mem := if targetSites.hasHistory then recordChoice p pt.memory start a else pt.memory
  let mut counts : VisitCounts := {}
  let mut fixed := true
  for _ in [:100000] do
    let some pos := s.cursor | return if fixed then .excluded "returned to title without target" else .unknown
    let room := p.narrationRoom pos
    if room > 0 then
      let n := targetSites.sites.foldl (fun n site =>
        let q := site.site.cursor
        if q.scene == pos.scene && q.pc ≥ pos.pc then min n (q.pc-pos.pc) else n) room
      if n > 0 then
        s := {s with cursor := some ⟨pos.scene, pos.pc + n⟩}
        continue
    let some (action,next) := inputAt p tape counts pos | return .unknown
    if action != .advance then
      if fixedOnly then return .unknown
      fixed := false
    let some t := fastTransition p s action | return .unknown
    if let some atPos := targetSites.byCursor[pos]? then
      if atPos.any (·.matchesFast s action mem) then
        let delta := t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩
        if award.any (fun op => startFast.regs.read ⟨.g,op.flag⟩ != 0 ||
            t.regs.read ⟨.g,op.flag⟩ != 1 || delta != 1) then return .unknown
        return .hit s!"{reprStr a} → {scriptKey pos.scene (p.fetch pos).get!.line}, orb delta {delta}"
    if targetSites.hasHistory then
      mem := recordChoiceFast p targetSites.historyCursors mem s action
    counts := next
    s := t
  return .unknown

/-- Generate legal School Life prefixes from suggested choices. A hint
cannot inject state. Only the VM determines which menus actually appear. -/
private def guided (p : Program) (c : Catalog) (choices : Array String) : Solver.Path := Id.run do
  let mut options : Std.HashMap Cursor (Array Observation) := {}
  for id in choices do
    for o in c.goals[id]?.getD #[] do
      if o.action.isSome then options := options.insert o.cursor ((options[o.cursor]?.getD #[]).push o)
  let some startState := (Solver.FastState.empty p.sceneTable.slotTable).enter p 0 | return {}
  let mut path : Solver.FastPath := ⟨startState, Solver.push [] (.enter 0)⟩
  let mut counts : VisitCounts := {}
  for _ in [:30000] do
    let some pos := path.state.cursor | break
    let n := p.narrationRoom pos
    if n > 0 then
      path := ⟨{path.state with cursor := some ⟨pos.scene, pos.pc + n⟩}, Solver.push path.moves .advance n⟩
      continue
    let some (fallback,next) := inputAt p {} counts pos | break
    let opts := (options[pos]?.getD #[]).filter fun o => path.state.matches o o.action.get!
    let i := counts[pos]?.getD 0
    let a := (opts[i]?.bind (·.action)).getD fallback
    let some nextState := fastTransition p path.state a | break
    path := ⟨nextState, Solver.push path.moves a⟩
    counts := next
  return path.toPath

/-- Evaluate all live-choice bindings that share one `parentId` sequentially so
any shared menu claims preserve exact sequential precedence. -/
private def evalForkGroup (p : Program) (c : Catalog) (g : Export) (awards : Array Guide.ClearAward)
    (extra db : Corpus) (tapes : Std.HashMap String (Array InputTape))
    (entries : Array (Guide.Menu × Array Fork)) : Results := Id.run do
  let mut out : Results := {}
  let mut sitesByCard : Std.HashMap String PreparedCardSites := {}
  let mut awardByCard : Std.HashMap String Guide.ClearAward := {}
  for a in awards do
    unless awardByCard.contains a.cardId do awardByCard := awardByCard.insert a.cardId a
  let cacheSites := fun (m : Std.HashMap String PreparedCardSites) (id : String) =>
    if m.contains id then m else m.insert id (prepareCardSites (sitesFor c id))
  for (_,claims) in entries do
    for f in claims do
      out := expect out f.id
      sitesByCard := cacheSites (cacheSites (cacheSites (cacheSites sitesByCard f.choice) f.other) f.goal) f.target
  for (m,initPending) in entries do
    let mut pending := initPending
    let binding := g.menus.find? (fun b => b.parentId == m.parentId && b.scriptMenuId == m.scriptMenuId)
    unless binding.any (fun b => b.scriptMenuId == m.scriptMenuId && b.scope == m.scope &&
        b.additionalScope == m.additionalScope && b.dateWrites == m.dateWrites && b.round == m.round &&
        b.choiceNodes == m.choices.map (·.nodeId)) do
      for f in pending do out := record out f.id false s!"{m.scriptMenuId} scoped binding differs from source"
      continue
    let .ok pos := sceneId m.scene >>= (atLine p · m.menuLine) | continue
    let index := fun id => (m.choices.find? (·.nodeId == some id)).map (·.index)
    let guidedPoints := extra.pool[pos]?.getD #[]
    let points := guidedPoints ++ (db.pool[pos]?.getD #[])
    for pt in points, n in [:points.size] do
      let s := pt.path.state
      let visible := fun id i =>
        ((sitesByCard[id]?.map (·.sites)).getD #[]).any (·.matches s (.choose i) pt.memory) &&
        (transition p s (.choose i)).isSome
      let mut cache : Std.HashMap (String × String) Reached := {}
      for f in pending do
        let some i := index f.choice | continue
        let some j := index f.other | continue
        if i == j || !visible f.choice i || !visible f.other j then continue
        -- After a witness, only a deterministic exclusion can change the
        -- verdict. Check that arm first and stop at the next player input.
        if out[f.id]!.status == "PASS" then
          let key := (f.other,f.target)
          if !cache.contains key then
            let result := runArm p pt (.choose j) (sitesByCard[f.target]?.getD {})
              awardByCard[f.target]? {} true
            unless result matches .excluded _ do continue
            cache := cache.insert key result
          unless cache[key]! matches .excluded _ do continue
        let source := if n < guidedPoints.size then "guided" else "corpus"
        let origin := s!"{m.scriptMenuId} {source} trace {pt.hit.trace} step {pt.hit.start}, orbs {s.regs.read ⟨.g,0⟩}"
        for (opt,id,k) in [(f.choice,f.goal,i),(f.other,f.target,j)] do
          if !cache.contains (opt,id) then
            let sites := sitesByCard[id]?.getD {}
            let award := awardByCard[id]?
            let mut result := Reached.unknown
            for tape in tapes[id]?.getD #[{}] do
              result := runArm p pt (.choose k) sites award tape
              unless result matches .unknown do break
            cache := cache.insert (opt,id) result
          unless cache[(opt,id)]! matches .hit _ do break
        let .hit left := cache[(f.choice,f.goal)]! | continue
        match cache[(f.other,f.target)]! with
        | .hit right => out := record out f.id true s!"{origin}: {left}, {right}"
        | .excluded msg => out := record out f.id false s!"{origin}: {left}, option {j} {msg}"
        | .unknown => pure ()
      pending := pending.filter fun f => out[f.id]!.status != "ERROR"
      if pending.isEmpty then break
  return out

private def groupForkMenus (table : Guide.Menus) (claims : Array Fork) :
    Array (Array (Guide.Menu × Array Fork)) := Id.run do
  let mut order : Array String := #[]
  let mut grouped : Std.HashMap String (Array (Guide.Menu × Array Fork)) := {}
  for m in table.bindings do
    if m.role != "live-choice" then continue
    let pending := claims.filter fun f => f.menu == m.parentId &&
      [f.choice,f.other].all fun id => m.choices.any (·.nodeId == some id)
    if pending.isEmpty then continue
    unless grouped.contains m.parentId do order := order.push m.parentId
    grouped := grouped.insert m.parentId ((grouped[m.parentId]?.getD #[]).push (m,pending))
  return order.map fun parentId => grouped[parentId]!

/-- Immutable, corpus-only planner facts shared across candidate evaluations.
Contains no candidate-dependent verdicts (`nodes`, `edges`, `gates`, `resumes`,
`hints`, `forks`, or `awards` effects). -/
structure PreparedCorpus where
  program : Program
  catalog : Catalog
  book : Array Guide.Section
  table : Guide.Menus
  db : Corpus
  picks : Picks
  idx : Tags
  forks : Std.HashMap String (Array String)
  boundary : Std.HashSet String
  shared : Std.HashSet String
  exits : Std.HashSet String
  baseExpected : Results
  awards : Array PreparedAward
  clearAwards : Array Guide.ClearAward
  baseSuggestions : BaseSuggestions
  deriving Inhabited

private def prepareSkeleton (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (baseIdx : Option Tags := none) :
    Picks × Tags × Std.HashMap String (Array String) × Std.HashSet String × Std.HashSet String ×
      Std.HashSet String × Results × Array (Guide.Section × Guide.ClearAward) × Array Guide.ClearAward := Id.run do
  let picks := answers table
  let idx := baseIdx.getD (tags p book c)
  let mut forks : Std.HashMap String (Array String) := {}
  let mut boundary : Std.HashSet String := {}
  let mut shared : Std.HashSet String := {}
  let mut exits : Std.HashSet String := {}
  let mut baseExpected : Results := {}
  for m in table.bindings do
    if m.role == "live-choice" && m.choices.any (fun opt =>
        opt.nodeId.isNone && opt.outcome.any (·.kind == "exit")) then
      exits := exits.insert m.parentId
      baseExpected := expect baseExpected ("exit/" ++ m.parentId)
    if m.role != "live-choice" || !(table.bindings.any fun other =>
        other.scriptMenuId == m.scriptMenuId && other.additionalScope.isSome) then continue
    shared := shared.insert m.parentId
    for opt in m.choices do
      if let some id := opt.nodeId then shared := shared.insert id
  let mut awardPairs := #[]
  let mut clearAwards := #[]
  for ch in book do
    for a in ch.clearAwards.getD #[] do
      awardPairs := awardPairs.push (ch,a)
      clearAwards := clearAwards.push a
    for n in ch.nodes do
      if exits.contains n.id then
        forks := forks.insert n.id ((ch.edges.filter (·.fromId == n.id)).map (·.to))
        continue
      if n.kind != "condition" && !shared.contains n.id then continue
      let arms := (ch.edges.filter (·.fromId == n.id)).map (·.to)
      if arms.isEmpty then continue
      forks := forks.insert n.id arms
      if n.priorRun == some true || (n.conditionBasis == some .aggregate &&
          n.conditionFormula.isNone && n.stageRule.isNone && n.persistentGuard.isNone) then
        boundary := boundary.insert n.id
      for arm in arms do baseExpected := expect baseExpected (n.id ++ "/" ++ arm)
  return (picks,idx,forks,boundary,shared,exits,baseExpected,awardPairs,clearAwards)

def prepareWithSuggestions (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseSuggestions : BaseSuggestions) (baseIdx : Option Tags := none) : PreparedCorpus :=
  let (picks,idx,forks,boundary,shared,exits,baseExpected,awardPairs,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let awards := awardPairs.map fun (ch,a) => prepareAward p c idx db ch a
  ⟨p,c,book,table,db,picks,idx,forks,boundary,shared,exits,baseExpected,awards,clearAwards,baseSuggestions⟩

def preparePure (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) : PreparedCorpus :=
  prepareWithSuggestions p c book table db (prepareSuggestions db) baseIdx

def prepare (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) : IO PreparedCorpus := do
  let (picks,idx,forks,boundary,shared,exits,baseExpected,awardPairs,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let suggestionTasks ← launchPrepareSuggestions db
  let awardTasks ← awardPairs.mapM fun (ch,a) =>
    IO.asTask (IO.lazyPure fun _ => prepareAward p c idx db ch a)
  let mut awards := Array.mkEmpty awardTasks.size
  for task in awardTasks do
    awards := awards.push (← IO.wait task >>= IO.ofExcept)
  let baseSuggestions ← joinPrepareSuggestions suggestionTasks
  return ⟨p,c,book,table,db,picks,idx,forks,boundary,shared,exits,baseExpected,awards,clearAwards,baseSuggestions⟩

private def evalObservationRange (prep : PreparedCorpus) (g : Export) (nodes : Nodes)
    (flags : List Nat) (endings : Std.HashMap String Nat)
    (resumesByStart : Std.HashMap String (Array Resume)) (start stop : Nat) : Results := Id.run do
  let c := prep.catalog
  let picks := prep.picks
  let forks := prep.forks
  let boundary := prep.boundary
  let shared := prep.shared
  let exits := prep.exits
  let mut out : Results := {}
  for trace in [start:stop] do
    let rows := prep.db.observations[trace]!
    let mut s : Frame := {}
    let mut written : Std.HashSet Nat := {}
    let mut reached : Std.HashSet String := {}
    let mut forced : Std.HashMap String String := {}
    let mut last : Std.HashMap String (String × Frame) := {}
    for row in rows do
      match row with
      | .input .. => continue
      | .enter regs =>
        last := {}
        written := {}
        reached := {}
        forced := {}
        s := {regs, school := s.school}
      | .global i v =>
        s := {s with regs := s.regs.write ⟨.g,i⟩ v}
        if v == 1 then written := written.insert i
      | .transfer save =>
        if save then s := {s with school := s.current}
        else out := transfer g s out
      | .cards ch ids step =>
        if let some (src,before) := last[ch]? then
          last := last.erase ch
          let arms := forks[src]!
          let actual := ids.filter arms.contains
          if let #[dst] := actual then
            let choices := enabled nodes before src
            let abstracted := boundary.contains src
            let menu := exits.contains src || (shared.contains src && !picks.contains src)
            let ok := if menu || abstracted then choices.contains dst else choices == [dst]
            if let some ref := c.nodes[src]?.bind (·.conditionRef) then
              if let #[edge] := c.chapters[ch]!.edges.filter (·.fromId == dst) then
                forced := forced.insert edge.to ref.nodeId
            -- A direct continuation without a choice card retains the
            -- menu visit. A bypass would have no answer at all.
            if exits.contains src && !picks.contains dst then
              out := record out ("exit/" ++ src) (ok && s.current[src]? == some src)
                s!"VM trace {trace} step {step}, direct exit to {dst}"
            out := record out (src ++ "/" ++ dst) ok
              s!"VM trace {trace} step {step}, enabled {choices}, boundary={abstracted}"
        for id in ids do
          if forks.contains id then last := last.insert ch (id,s)
          if endings.contains id then reached := reached.insert id
          for r in resumesByStart[id]?.getD #[] do
            if !r.school.all (fun (k,v) => s.school[k]? == v) ||
                s.g 0 != r.orbs || flags.any (fun flag => r.clears.contains flag != (s.g flag != 0)) then continue
            let differences := r.current.filter fun (k,v) => s.current[k]? != v
            -- Require all other supplied facts and an executed forcing
            -- arm. A different answer alone never refutes a partial map.
            let contradiction := differences.any fun (question,choice) =>
              let observed := s.current[question]?
              let dst := if observed.isSome then question else id
              observed.isSome != choice.isSome && forced[dst]?.any fun key =>
                r.current.contains (key,s.current[key]?)
            if differences.isEmpty || (differences.size == 1 && contradiction) then
              out := record out (resumeId r) (r.accepted == differences.isEmpty)
                s!"VM trace {trace} step {step}, mismatches {reprStr differences}, accepted={r.accepted}"
          let compiled := nodes[id]?.bind (·.pick)
          if compiled != picks[id]? then
            out := record out ("pick/" ++ id) false s!"VM choice {picks[id]?}, compiled {compiled}"
          s := observe nodes picks s id
      -- The clear write can precede or follow its presentation card.
      for id in reached do
        let flag := endings[id]!
        if written.contains flag then
          let op := nodes[id]?.bind (·.award)
          out := record out ("clear/" ++ id) (op.any fun a => a.flag == flag && a.orbs == 0)
            s!"VM trace {trace} wrote G[{flag}] in the ending run"
  return out

inductive EvalScope where
  | all
  | award (cardId : String)
  | observation
  | fork (id : String)
  deriving BEq, Repr, Inhabited

private def buildNodes (g : Export) : Nodes :=
  Std.HashMap.ofList (g.nodes.toList.map fun n => (n.id,n))

private def observationContext (prep : PreparedCorpus) (g : Export) :
    Nodes × List Nat × Std.HashMap String Nat × Std.HashMap String (Array Resume) × Results := Id.run do
  let nodes := buildNodes g
  let flags := g.clears.toList.filterMap fun (key,_) => key.toNat?
  let endings := Std.HashMap.ofList g.endings.toList
  let mut resumesByStart : Std.HashMap String (Array Resume) := {}
  for r in g.resumes do
    resumesByStart := resumesByStart.insert r.start ((resumesByStart[r.start]?.getD #[]).push r)
  let mut out := prep.baseExpected
  for (id,_) in g.endings do out := expect out ("clear/" ++ id)
  for r in g.resumes do out := expect out (resumeId r)
  for key in g.transfers.keys do out := expect out ("school/" ++ key)
  out := expect out "school/runs"
  for r in g.school.records do out := expect out ("school/" ++ r.question)
  return (nodes,flags,endings,resumesByStart,out)

private def sortFindings (out : Results) : Array Finding :=
  out.toList.map Prod.snd |>.toArray.qsort (·.id < ·.id)

private def evalAwardsFiltered (prep : PreparedCorpus) (nodes : Nodes) (cardId : Option String) : Results := Id.run do
  let mut acc : Results := {}
  for pa in prep.awards do
    if cardId.all (pa.award.cardId == ·) then
      acc := evalAward nodes prep.picks pa acc
  return acc

private def evalForksPure (prep : PreparedCorpus) (g : Export) (claims : Array Fork) : Results := Id.run do
  let mut out : Results := {}
  for f in claims do out := expect out f.id
  if claims.isEmpty then return out
  let goals := Std.HashSet.ofList (claims.toList.flatMap fun f => [f.goal,f.target])
  let mut extra : Corpus := {}
  for choices in g.hints do
    if choices.isEmpty then continue
    if let .ok next := extra.add prep.program prep.idx (guided prep.program prep.catalog choices) then
      extra := next
  let tapes := mergeSuggestions extra prep.baseSuggestions goals
  for group in groupForkMenus prep.table claims do
    out := mergeResults out (evalForkGroup prep.program prep.catalog g prep.clearAwards extra prep.db tapes group)
  return out

private def evalForksIO (prep : PreparedCorpus) (g : Export) (claims : Array Fork) : IO Results := do
  let mut out : Results := {}
  for f in claims do out := expect out f.id
  if claims.isEmpty then return out
  let nonEmptyHints := g.hints.filter (!·.isEmpty)
  let hintTasks ← nonEmptyHints.mapM fun choices =>
    IO.asTask (IO.lazyPure fun _ => guided prep.program prep.catalog choices)
  let mut extra : Corpus := {}
  for task in hintTasks do
    let path ← IO.wait task >>= IO.ofExcept
    if let .ok next := extra.add prep.program prep.idx path then extra := next
  let goals := Std.HashSet.ofList (claims.toList.flatMap fun f => [f.goal,f.target])
  let tapes := mergeSuggestions extra prep.baseSuggestions goals
  let forkTasks ← (groupForkMenus prep.table claims).mapM fun group =>
    IO.asTask (IO.lazyPure fun _ =>
      evalForkGroup prep.program prep.catalog g prep.clearAwards extra prep.db tapes group)
  for task in forkTasks do
    out := mergeResults out (← IO.wait task >>= IO.ofExcept)
  return out

def evaluatePure (prep : PreparedCorpus) (g : Export) (scope : EvalScope := .all) : Array Finding := Id.run do
  match scope with
  | .award cardId =>
    return sortFindings (evalAwardsFiltered prep (buildNodes g) (some cardId))
  | .observation =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let out := mergeResults baseOut
      (evalObservationRange prep g nodes flags endings resumesByStart 0 prep.db.observations.size)
    return sortFindings out
  | .fork id =>
    let claims := (associations g).filter (·.id == id)
    return sortFindings (evalForksPure prep g claims)
  | .all =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let mut out := mergeResults baseOut (evalAwardsFiltered prep nodes none)
    out := mergeResults out
      (evalObservationRange prep g nodes flags endings resumesByStart 0 prep.db.observations.size)
    out := mergeResults out (evalForksPure prep g (associations g))
    return sortFindings out

def evaluate (prep : PreparedCorpus) (g : Export) (parallel := true)
    (scope : EvalScope := .all) : IO (Array Finding) := do
  unless parallel do return evaluatePure prep g scope
  match scope with
  | .award cardId =>
    return sortFindings (evalAwardsFiltered prep (buildNodes g) (some cardId))
  | .observation =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let n := prep.db.observations.size
    let chunkSize := max 1 ((n + 7) / 8)
    let mut obsTasks := #[]
    let mut pos := 0
    while pos < n do
      let start := pos
      let stop := min n (pos + chunkSize)
      obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ =>
        evalObservationRange prep g nodes flags endings resumesByStart start stop))
      pos := stop
    let mut out := baseOut
    for task in obsTasks do
      out := mergeResults out (← IO.wait task >>= IO.ofExcept)
    return sortFindings out
  | .fork id =>
    let claims := (associations g).filter (·.id == id)
    return sortFindings (← evalForksIO prep g claims)
  | .all =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let awardTask ← IO.asTask (IO.lazyPure fun _ => evalAwardsFiltered prep nodes none)
    let n := prep.db.observations.size
    let chunkSize := max 1 ((n + 7) / 8)
    let mut obsTasks := #[]
    let mut pos := 0
    while pos < n do
      let start := pos
      let stop := min n (pos + chunkSize)
      obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ =>
        evalObservationRange prep g nodes flags endings resumesByStart start stop))
      pos := stop
    let forkOut ← evalForksIO prep g (associations g)
    let mut out := mergeResults baseOut (← IO.wait awardTask >>= IO.ofExcept)
    for task in obsTasks do
      out := mergeResults out (← IO.wait task >>= IO.ofExcept)
    out := mergeResults out forkOut
    return sortFindings out

structure ComparePhase1 where
  program : Program
  catalog : Catalog
  exportData : Export
  book : Array Guide.Section
  table : Guide.Menus
  db : Corpus
  picks : Picks
  idx : Tags
  clearAwards : Array Guide.ClearAward
  nodes : Nodes
  baseOut : Results
  claims : Array Fork
  suggestionTasks : Array (_root_.Task (Except IO.Error SuggestionChunk))
  awardPrepTasks : Array (_root_.Task (Except IO.Error PreparedAward))
  hintTasks : Array (_root_.Task (Except IO.Error Solver.Path))
  obsTasks : Array (_root_.Task (Except IO.Error Results))

structure ComparePhase2 where
  baseOut : Results
  claims : Array Fork
  obsTasks : Array (_root_.Task (Except IO.Error Results))
  awardEvalTask : _root_.Task (Except IO.Error Results)
  forkTasks : Array (_root_.Task (Except IO.Error Results))

/-- Launch all Phase 1 planner leaf tasks (suggestion chunks, award prep, guided
hints, and observation chunks). All `IO.wait` calls stay on the main thread. -/
def launchComparePhase1 (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section)
    (table : Guide.Menus) (db : Corpus) (baseIdx : Option Tags := none) : IO ComparePhase1 := do
  let (picks,idx,forks,boundary,shared,exits,baseExpected,awardPairs,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let stubPrep : PreparedCorpus :=
    ⟨p,c,book,table,db,picks,idx,forks,boundary,shared,exits,baseExpected,#[],clearAwards,{}⟩
  let (nodes,flags,endings,resumesByStart,baseOut) := observationContext stubPrep g
  let claims := associations g
  let suggestionTasks ← if claims.isEmpty then pure #[] else launchPrepareSuggestions db
  let awardPrepTasks ← awardPairs.mapM fun (ch,a) =>
    IO.asTask (IO.lazyPure fun _ => prepareAward p c idx db ch a)
  let hintTasks ← if claims.isEmpty then pure #[] else
    (g.hints.filter (!·.isEmpty)).mapM fun choices =>
      IO.asTask (IO.lazyPure fun _ => guided p c choices)
  let n := db.observations.size
  let chunkSize := max 1 ((n + 7) / 8)
  let mut obsTasks := #[]
  let mut pos := 0
  while pos < n do
    let start := pos
    let stop := min n (pos + chunkSize)
    obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ =>
      evalObservationRange stubPrep g nodes flags endings resumesByStart start stop))
    pos := stop
  return ⟨p,c,g,book,table,db,picks,idx,clearAwards,nodes,baseOut,claims,
    suggestionTasks,awardPrepTasks,hintTasks,obsTasks⟩

/-- Join Phase 1 planner prep tasks on the main thread and launch Phase 2 leaf
tasks (`evalAwardsFiltered` and `evalForkGroup` workers). -/
def advanceComparePhase2 (ph1 : ComparePhase1) : IO ComparePhase2 := do
  let mut awards := Array.mkEmpty ph1.awardPrepTasks.size
  for task in ph1.awardPrepTasks do
    awards := awards.push (← IO.wait task >>= IO.ofExcept)
  let awardEvalTask ← IO.asTask (IO.lazyPure fun _ => Id.run do
    let mut acc : Results := {}
    for pa in awards do
      acc := evalAward ph1.nodes ph1.picks pa acc
    return acc)
  let forkTasks ← if ph1.claims.isEmpty then pure #[] else do
    let baseSuggestions ← joinPrepareSuggestions ph1.suggestionTasks
    let mut extra : Corpus := {}
    for task in ph1.hintTasks do
      let path ← IO.wait task >>= IO.ofExcept
      if let .ok next := extra.add ph1.program ph1.idx path then extra := next
    let goals := Std.HashSet.ofList (ph1.claims.toList.flatMap fun f => [f.goal,f.target])
    let tapes := mergeSuggestions extra baseSuggestions goals
    (groupForkMenus ph1.table ph1.claims).mapM fun group =>
      IO.asTask (IO.lazyPure fun _ =>
        evalForkGroup ph1.program ph1.catalog ph1.exportData ph1.clearAwards extra ph1.db tapes group)
  return ⟨ph1.baseOut, ph1.claims, ph1.obsTasks, awardEvalTask, forkTasks⟩

/-- Join all remaining planner leaf tasks on the main thread and assemble sorted findings. -/
def joinCompare (ph2 : ComparePhase2) : IO (Array Finding) := do
  let mut out := mergeResults ph2.baseOut (← IO.wait ph2.awardEvalTask >>= IO.ofExcept)
  for task in ph2.obsTasks do
    out := mergeResults out (← IO.wait task >>= IO.ofExcept)
  let mut forkOut : Results := {}
  for f in ph2.claims do forkOut := expect forkOut f.id
  for task in ph2.forkTasks do
    forkOut := mergeResults forkOut (← IO.wait task >>= IO.ofExcept)
  out := mergeResults out forkOut
  return sortFindings out

def compareIO (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) : IO (Array Finding) := do
  let ph1 ← launchComparePhase1 p c g book table db baseIdx
  let ph2 ← advanceComparePhase2 ph1
  joinCompare ph2

def compare (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) : Array Finding :=
  evaluatePure (preparePure p c book table db baseIdx) g

end Clannad.Verify.Planner
