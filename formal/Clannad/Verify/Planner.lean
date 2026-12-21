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

/-- Reconstruct both histories on the actual path to the award guard,
including any earlier School Life save on a repeat title path. -/
private def frameAt (p : Program) (idx : Tags) (nodes : Nodes) (picks : Picks)
    (names : NameMode) (history : List Action) : Option (State × Frame) := Id.run do
  let mut s : State := {names}
  let mut frame : Frame := {}
  let mut mem : Choices := {}
  for a in history do
    if a matches .enter _ then frame := {school := frame.school}
    if let some pos := s.cursor then
      for tag in idx.ordered[pos]?.getD #[] do
        if tag.card.matches s a mem then frame := observe nodes picks frame tag.card.id
      if a == .advance && schoolTransfer p pos true then frame := {frame with school := frame.current}
    mem := idx.record p mem s a
    let some t := transition p s a | return none
    s := t
  return some (s,{frame with regs := s.regs})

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

private def awardResults (p : Program) (c : Catalog) (nodes : Nodes) (idx : Tags) (picks : Picks)
    (ch : Guide.Section)
    (db : Corpus) (a : Guide.ClearAward) (out : Results) : Results := Id.run do
  let first := "award/" ++ a.cardId
  let again := "repeat/" ++ a.cardId
  let cost := (ch.lightOutcomes.getD #[]).any (·.cardId == a.cardId)
  let out := expect out first
  let out := if cost then out else expect out again
  let .ok (w,bs) := clearAwardBindings p c ch a | return out
  let some hit := db.writes[w]? | return out
  let tape := db.traces[hit.trace]!
  let history := tape.slice 0 (hit.start-1)
  let some (start,firstFrame) := frameAt p idx nodes picks tape.names history | return out
  let gate := Cursor.mk w.scene (w.pc-1)
  if start.cursor != some gate then return out
  let some post := replay p start (List.replicate bs[0]!.span .advance) | return out
  let delta := fun (s t : State) => t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩
  let op := nodes[a.cardId]?.bind (·.award)
  let valid := op.any fun effect => effect.flag == a.flag && effect.orbs == delta start post &&
    post.regs.read ⟨.g,effect.flag⟩ == 1 && start.regs.read ⟨.g,effect.flag⟩ == 0
  let out := record out first valid s!"VM G[{a.flag}] set, orb delta {delta start post}"
  if cost then return out
  let some prior := ch.edges.find? (·.to == a.cardId) | return out
  let some fork := ch.edges.find? (·.to == prior.fromId) | return out
  let some join := ch.edges.find? (·.fromId == a.cardId) | return out
  let explicit := (c.goals[fork.fromId]?.getD #[]).any (·.cursor == gate) ||
    c.nodes[fork.fromId]?.any fun n => (n.scriptPoints.getD #[]).any fun pt =>
      pt.predicate.any fun guard => (sceneId guard.scene).toOption == some gate.scene &&
        (p.fetch gate).any (·.line == guard.line)
  let origin := if explicit then fork.fromId else prior.fromId
  let steps := enabled nodes firstFrame origin
  let out := record out first (enabled nodes firstFrame prior.fromId == [a.cardId] &&
    (!explicit || steps == [prior.fromId])) s!"first award blocked at {origin}: {steps}"
  let some path := repeatState p db gate a.flag history | return out
  let some (repeated,frame) := frameAt p idx nodes picks path.state.names (Solver.expand path.moves) | return out
  let enabledAgain := enabled nodes frame origin
  let some next := transition p repeated .advance | return out
  let some ⟨_,.test _ exitPC⟩ := p.fetch gate | return out
  let bypass := if explicit then
      (ch.edges.find? fun e => e.fromId == origin && e.to != prior.fromId).map (·.to)
    else some join.to
  -- Entering a bypass card still runs its compiled first-clear update.
  let compiledDelta := match enabledAgain with
    | [id] => match nodes[id]?.bind (·.award) with
      | some effect => if frame.g effect.flag == 0 then effect.orbs else 0
      | none => 0
    | _ => 0
  let ok := compiledDelta == delta repeated next && next.cursor == some ⟨gate.scene,exitPC⟩ && delta repeated next == 0 &&
    enabledAgain == bypass.toList && (!explicit || bypass.any fun arm =>
      (ch.edges.find? (·.fromId == arm)).any fun edge =>
        enabled nodes frame arm == [edge.to])
  return record out again ok s!"VM G[{a.flag}] bypass at {origin}, delta {delta repeated next}, compiled delta {compiledDelta}, enabled {enabledAgain}"

deriving instance DecidableEq for Guide.ScriptGuard, Guide.SourceLine, Guide.Round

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

/-- A tape is only a search hint. Reuse inputs by physical position, never
the donor's registers, history, reachability or terminal state. -/
private def suggestions (db : Corpus) (goals : Std.HashSet String) :
    Std.HashMap String (Array InputTape) := Id.run do
  let mut result : Std.HashMap String (Array InputTape) := {}
  let mut seen : Std.HashSet (String × List (Cursor × Action)) := {}
  for rows in db.observations do
    let mut tape : InputTape := {}
    let mut inputs := []
    for row in rows do
      match row with
      | .enter _ => tape := {}; inputs := []
      | .input pos a =>
        tape := tape.insert pos ((tape[pos]?.getD #[]).push a)
        inputs := (pos,a)::inputs
      | .cards _ ids _ =>
        for id in ids do
          if !goals.contains id || seen.contains (id,inputs) then continue
          seen := seen.insert (id,inputs)
          result := result.insert id ((result[id]?.getD #[]).push tape)
      | _ => pure ()
  return result

private inductive Reached where
  | hit (detail : String)
  | excluded (detail : String)
  | unknown
  deriving Inhabited

private def runArm (p : Program) (pt : Checkpoint) (a : Action) (sites : Array CardSite)
    (award : Option Guide.ClearAward) (tape : InputTape) (fixedOnly := false) : Reached := Id.run do
  if sites.isEmpty then return .unknown
  let start := pt.path.state
  let some chosen := transition p start a | return .unknown
  let mut s := chosen
  let mut mem := recordChoice p pt.memory start a
  let mut counts : VisitCounts := {}
  let mut fixed := true
  for _ in [:100000] do
    let some pos := s.cursor | return if fixed then .excluded "returned to title without target" else .unknown
    let room := p.narrationRoom pos
    if room > 0 then
      let n := sites.foldl (fun n site =>
        let q := site.site.cursor
        if q.scene == pos.scene && q.pc ≥ pos.pc then min n (q.pc-pos.pc) else n) room
      if n > 0 then
        s := s.afterNarrations pos n
        continue
    let some (action,next) := inputAt p tape counts pos | return .unknown
    if action != .advance then
      if fixedOnly then return .unknown
      fixed := false
    let some t := transition p s action | return .unknown
    if sites.any (·.matches s action mem) then
      let delta := t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩
      if award.any (fun op => start.regs.read ⟨.g,op.flag⟩ != 0 ||
          t.regs.read ⟨.g,op.flag⟩ != 1 || delta != 1) then return .unknown
      return .hit s!"{reprStr a} → {scriptKey pos.scene (p.fetch pos).get!.line}, orb delta {delta}"
    mem := recordChoice p mem s action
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
  let some start := ({} : Solver.Path).step p (.enter 0) | return {}
  let mut path := start
  let mut counts : VisitCounts := {}
  for _ in [:30000] do
    let some pos := path.state.cursor | break
    let n := p.narrationRoom pos
    if n > 0 then
      path := path.afterNarrations pos n
      continue
    let some (fallback,next) := inputAt p {} counts pos | break
    let opts := (options[pos]?.getD #[]).filter fun o => o.matches path.state o.action.get!
    let i := counts[pos]?.getD 0
    let a := (opts[i]?.bind (·.action)).getD fallback
    let some t := path.step p a | break
    path := t
    counts := next
  return path

private def forkResults (p : Program) (idx : Tags) (c : Catalog) (g : Export) (book : Array Guide.Section)
    (table : Guide.Menus) (db : Corpus) (out : Results) : Results := Id.run do
  let claims := associations g
  let goals := Std.HashSet.ofList (claims.toList.flatMap fun f => [f.goal,f.target])
  let mut extra : Corpus := {}
  for choices in g.hints do
    if choices.isEmpty then continue
    if let .ok next := extra.add p idx (guided p c choices) then extra := next
  let tapes := suggestions {db with observations := extra.observations ++ db.observations} goals
  let awards := book.flatMap fun ch => ch.clearAwards.getD #[]
  let mut out := out
  for f in claims do out := expect out f.id
  for m in table.bindings do
    if m.role != "live-choice" then continue
    let mut pending := claims.filter fun f => f.menu == m.parentId &&
      [f.choice,f.other].all fun id => m.choices.any (·.nodeId == some id)
    if pending.isEmpty then continue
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
      let visible := fun id i => (sitesFor c id).any (·.matches s (.choose i) pt.memory) &&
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
            let result := runArm p pt (.choose j) (sitesFor c f.target)
              (awards.find? (·.cardId == f.target)) {} true
            unless result matches .excluded _ do continue
            cache := cache.insert key result
          unless cache[key]! matches .excluded _ do continue
        let source := if n < guidedPoints.size then "guided" else "corpus"
        let origin := s!"{m.scriptMenuId} {source} trace {pt.hit.trace} step {pt.hit.start}, orbs {s.regs.read ⟨.g,0⟩}"
        for (opt,id,k) in [(f.choice,f.goal,i),(f.other,f.target,j)] do
          if !cache.contains (opt,id) then
            let sites := sitesFor c id
            let award := awards.find? (·.cardId == id)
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

def compare (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) : Array Finding := Id.run do
  let nodes : Nodes := Std.HashMap.ofList (g.nodes.toList.map fun n => (n.id,n))
  let mut out : Results := {}
  let flags := g.clears.toList.filterMap fun (key,_) => key.toNat?
  let picks := answers table
  let idx := tags Generated.program book c
  let mut forks : Std.HashMap String (Array String) := {}
  let mut boundary : Std.HashSet String := {}
  let mut shared : Std.HashSet String := {}
  let mut exits : Std.HashSet String := {}
  for m in table.bindings do
    if m.role == "live-choice" && m.choices.any (fun opt =>
        opt.nodeId.isNone && opt.outcome.any (·.kind == "exit")) then
      exits := exits.insert m.parentId
      out := expect out ("exit/" ++ m.parentId)
    if m.role != "live-choice" || !(table.bindings.any fun other =>
        other.scriptMenuId == m.scriptMenuId && other.additionalScope.isSome) then continue
    shared := shared.insert m.parentId
    for opt in m.choices do
      if let some id := opt.nodeId then shared := shared.insert id
  for ch in book do
    for a in ch.clearAwards.getD #[] do out := awardResults Generated.program c nodes idx picks ch db a out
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
      for arm in arms do out := expect out (n.id ++ "/" ++ arm)
  let endings := Std.HashMap.ofList g.endings.toList
  for (id,_) in g.endings do out := expect out ("clear/" ++ id)
  for r in g.resumes do out := expect out (resumeId r)
  for key in g.transfers.keys do out := expect out ("school/" ++ key)
  out := expect out "school/runs"
  for r in g.school.records do out := expect out ("school/" ++ r.question)
  for rows in db.observations, trace in [:db.observations.size] do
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
          for r in g.resumes do
            if r.start != id then continue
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
  out := forkResults Generated.program idx c g book table db out
  return out.toList.map Prod.snd |>.toArray.qsort (·.id < ·.id)

end Clannad.Verify.Planner
