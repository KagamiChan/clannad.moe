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
  accepted : Bool
  deriving FromJson, Inhabited

structure Export where
  nodes : Array Node
  school : School
  transfers : Transfers
  endings : Array (String × Nat)
  resumes : Array Resume
  deriving FromJson, Inhabited

def load (file : System.FilePath := "planner-graph.json") : IO Export := do
  unless ← file.pathExists do
    throw (IO.userError s!"missing {file}, run node ../scripts/export-planner-graph.ts {file}")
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

def resumeId (r : Resume) := s!"resume/{r.start}/{reprStr r.current}"

/-- Repeat a witnessed run from a reachable title. Timing can change after
a clear, so consume inputs only when the VM actually asks for them. -/
private def revisit (p : Program) (title : State) (inputs : List Action) (gate : Cursor)
    (fuel : Nat) : Option State := Id.run do
  let mut s := title
  let mut pending := inputs
  let mut left := fuel
  while left > 0 do
    if s.cursor == some gate then return some s
    if let some pos := s.cursor then
      let n := p.narrationRoom pos
      if n > 0 then
        s := s.afterNarrations pos n
        left := left-n
        continue
    if let some next := transition p s .advance then s := next
    else
      let a :: rest := pending | return none
      let some next := transition p s a | return none
      s := next
      pending := rest
    left := left-1
  return none

private def repeatState (p : Program) (db : Corpus) (gate : Cursor) (flag : Nat)
    (history : List Action) : Option State := Id.run do
  let cleared := fun (s : State) => s.regs.read ⟨.g,flag⟩ == 1
  for pt in db.pool[gate]?.getD #[] do
    if cleared pt.path.state then return some pt.path.state
  let mut inputs := []
  for a in history do
    if a matches .enter _ then inputs := []
    if a != .advance then inputs := a :: inputs
  for path in db.titles do
    if !cleared path.state then continue
    if let some s := revisit p path.state inputs.reverse gate (history.length*2) then
      if cleared s then return some s
  return none

private def awardResults (p : Program) (c : Catalog) (nodes : Nodes) (ch : Guide.Section)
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
  let some start := replay p {names := tape.names} history | return out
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
  let steps := fun (s : State) => enabled nodes {regs := s.regs} origin
  let path := fun (s : State) => enabled nodes {regs := s.regs} prior.fromId
  let out := record out first (path start == [a.cardId] && (!explicit || steps start == [prior.fromId]))
    s!"first award blocked at {origin}: {steps start}"
  let some repeated := repeatState p db gate a.flag history | return out
  let some next := transition p repeated .advance | return out
  let some ⟨_,.test _ exitPC⟩ := p.fetch gate | return out
  let bypass := if explicit then
      (ch.edges.find? fun e => e.fromId == origin && e.to != prior.fromId).map (·.to)
    else some join.to
  let ok := next.cursor == some ⟨gate.scene,exitPC⟩ && delta repeated next == 0 &&
    steps repeated == bypass.toList && (!explicit || bypass.any fun arm =>
      (ch.edges.find? (·.fromId == arm)).any fun edge =>
        enabled nodes {regs := repeated.regs} arm == [edge.to])
  return record out again ok s!"VM G[{a.flag}] bypass at {origin}, delta {delta repeated next}, enabled {steps repeated}"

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

def compare (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) : Array Finding := Id.run do
  let nodes : Nodes := Std.HashMap.ofList (g.nodes.toList.map fun n => (n.id,n))
  let mut out : Results := {}
  let picks := answers table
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
    for a in ch.clearAwards.getD #[] do out := awardResults Generated.program c nodes ch db a out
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
            let #[(key,answer),(question,choice)] := r.current | continue
            if s.current[key]? != answer then continue
            let observed := s.current[question]?
            -- The executed arm goes directly to the menu or directly to
            -- the join. A different option is not a negative witness.
            let contradiction := if observed.isSome then
                choice.isNone && forced[question]? == some key
              else choice.isSome && forced[id]? == some key
            if observed == choice || contradiction then
              out := record out (resumeId r) (r.accepted == (observed == choice))
                s!"VM trace {trace} at join, {question}={observed}, accepted={r.accepted}"
          let compiled := nodes[id]?.bind (·.pick)
          if compiled != picks[id]? then
            out := record out ("pick/" ++ id) false s!"VM choice {picks[id]?}, compiled {compiled}"
          if let some (key,value) := picks[id]? then s := {s with current := s.current.insert key value}
          if nodes[id]?.any (·.seen == some true) then s := {s with current := s.current.insert id id}
      -- The clear write can precede or follow its presentation card.
      for id in reached do
        let flag := endings[id]!
        if written.contains flag then
          let op := nodes[id]?.bind (·.award)
          out := record out ("clear/" ++ id) (op.any fun a => a.flag == flag && a.orbs == 0)
            s!"VM trace {trace} wrote G[{flag}] in the ending run"
  return out.toList.map Prod.snd |>.toArray.qsort (·.id < ·.id)

end Clannad.Verify.Planner
