import Clannad.Verify.Corpus

namespace Clannad.Verify.Planner

inductive Reached where
  | hit (detail : String)
  | excluded (detail : String)
  | unknown
  deriving Inhabited

def fastTransition (p : Program) (s : Solver.FastState) (a : Action) : Option Solver.FastState :=
  match s.cursor with
  | some pos => (p.fetch pos).bind fun ins => s.execute p pos ins.op a
  | none => match a with | .enter i => s.enter p i | _ => none

structure PreparedCardSites where
  sites : Array CardSite := #[]
  byCursor : Std.HashMap Cursor (Array CardSite) := {}
  historyCursors : Std.HashSet Cursor := {}
  hasHistory : Bool := false
  vmCfg : Option (Solver.Graph × Array Nat) := none
  deriving Inhabited

/-- Sound forward reachability check in `Program`'s static CFG (`Solver.Graph`) from concrete
VM state `s`. Iteratively refines the reachable vertex set `R` by resolving `.test` guards
whose read slots are never written anywhere in `R` against `s.regs`. Independent of the
compiled planner graph: if no vertex in `targetVerts` remains reachable, no future choice
sequence from `s` can reach any target cursor before returning to title. -/
def vmTargetUnreachableAt (cfg : Solver.Graph) (targetVerts : Array Nat) (s : Solver.FastState) : Bool := Id.run do
  let sink := cfg.nodes.size
  let mut seeds : Array Nat := #[]
  if let some pos := s.cursor then
    let v := cfg.vertex pos
    if v < sink then seeds := seeds.push v
  for f in s.stack do
    let v := cfg.vertex f
    if v < sink && !seeds.contains v then seeds := seeds.push v
  if seeds.isEmpty || targetVerts.isEmpty then return true
  let mut written : Option (Std.HashSet Slot) := none
  let mut reachedCount := sink + 1
  for _ in [:4] do
    let mut seen := Array.mkArray sink false
    let mut queue : Array Nat := #[]
    for v in seeds do
      if !seen[v]! then
        seen := seen.set! v true
        queue := queue.push v
    let mut nextWritten : Std.HashSet Slot := {}
    let mut head := 0
    while head < queue.size do
      let u := queue[head]!
      head := head + 1
      let n := cfg.nodes[u]!
      if let some dst := n.ins.op.destination then
        nextWritten := nextWritten.insert dst
      let succs : List Nat := match n.ins.op with
        | .test cond _ =>
          match written with
          | some w =>
            if (Solver.readSlots cond).all (!w.contains ·) then
              if s.regs.eval cond != 0 then [n.next] else [n.dest]
            else [n.next, n.dest]
          | none => [n.next, n.dest]
        | .call .. => [n.next, n.dest]
        | .go _ | .jump .. => [n.dest]
        | .ret | .returnmenu => []
        | _ => [n.next]
      for v in succs do
        if v < sink && !seen[v]! then
          seen := seen.set! v true
          queue := queue.push v
    if targetVerts.all (fun tv => tv ≥ sink || !seen[tv]!) then
      return true
    if queue.size == reachedCount then
      return false
    reachedCount := queue.size
    written := some nextWritten
  return false

def prepareCardSites (sites : Array CardSite) : PreparedCardSites := Id.run do
  let mut byCursor : Std.HashMap Cursor (Array CardSite) := {}
  let mut historyCursors : Std.HashSet Cursor := {}
  for site in sites do
    byCursor := byCursor.alter site.site.cursor fun arr => some ((arr.getD #[]).push site)
    for opts in site.excludedChoices do
      for o in opts do historyCursors := historyCursors.insert o.cursor
    if let some opts := site.prior then
      for o in opts do historyCursors := historyCursors.insert o.cursor
  return ⟨sites, byCursor, historyCursors, !historyCursors.isEmpty, none⟩

def prepareTargetCardSites (g : Solver.Graph) (sites : Array CardSite) : PreparedCardSites :=
  let targetVerts := sites.foldl (fun acc site =>
    let v := g.vertex site.site.cursor
    if v < g.nodes.size && !acc.contains v then acc.push v else acc) #[]
  { prepareCardSites sites with vmCfg := some (g, targetVerts) }

def recordChoiceFast (p : Program) (historyCursors : Std.HashSet Cursor) (mem : Choices)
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

def runArm (p : Program) (pt : Checkpoint) (a : Action) (targetSites : PreparedCardSites)
    (award : Option Guide.ClearAward) (tape : InputTape) (fixedOnly := false) : Reached := Id.run do
  if targetSites.sites.isEmpty then return .unknown
  let start := pt.path.state
  let startFast := Solver.FastState.ofState start p.sceneTable.slotTable
  let some chosen := fastTransition p startFast a | return .unknown
  let mut s := chosen
  let mut mem := if targetSites.hasHistory then recordChoice p pt.memory start a else pt.memory
  let mut counts : VisitCounts := {}
  let mut fixed := true
  let mut progress := RunProgress.start s.cursor s.stack
  repeat
    let some pos := s.cursor | return if fixed then .excluded "returned to title without target" else .unknown
    let room := p.narrationRoom pos
    if room > 0 then
      let n := targetSites.sites.foldl (fun n site => PackedReplay.before pos site.site.cursor n) room
      if n > 0 then
        progress := progress.skip n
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
    let some more := progress.input pos s.stack action t.cursor tape counts | return .unknown
    progress := more
    counts := next
    s := t
  return .unknown

private def guidedOptions (c : Catalog) (choices : Array String) :
    Std.HashMap Cursor (Array Observation) := Id.run do
  let mut options : Std.HashMap Cursor (Array Observation) := {}
  for id in choices do
    for o in c.goals[id]?.getD #[] do
      if o.action.isSome then
        options := options.alter o.cursor fun old => some ((old.getD #[]).push o)
  return options

/-- Select the nth matching suggestion without allocating a filtered array.
Most instructions have no suggestions and need no visit-count lookup. -/
private def suggestion (options : Std.HashMap Cursor (Array Observation)) (pos : Cursor)
    (s : Solver.FastState) (counts : VisitCounts) : Option Action := do
  let candidates ← options[pos]?
  let mut i := counts[pos]?.getD 0
  for o in candidates do
    if s.matches o o.action.get! then
      if i == 0 then return o.action.get!
      i := i - 1
  none

/-- Generate legal School Life prefixes from suggested choices. A hint
cannot inject state. Only the VM determines which menus actually appear. -/
def guided (p : Program) (c : Catalog) (choices : Array String) : Solver.Path := Id.run do
  let options := guidedOptions c choices
  let some startState := (Solver.FastState.empty p.sceneTable.slotTable).enter p 0 | return {}
  let mut path : Solver.FastPath := ⟨startState, Solver.push [] (.enter 0)⟩
  let mut counts : VisitCounts := {}
  let mut progress := RunProgress.start startState.cursor startState.stack
  repeat
    let some pos := path.state.cursor | break
    let n := p.narrationRoom pos
    if n > 0 then
      progress := progress.skip n
      path := ⟨{path.state with cursor := some ⟨pos.scene, pos.pc + n⟩}, Solver.push path.moves .advance n⟩
      continue
    let some (fallback,next) := inputAt p {} counts pos | break
    let choice := suggestion options pos path.state counts
    let a := choice.getD fallback
    let stack := path.state.stack
    let some nextState := fastTransition p path.state a | break
    let some more := progress.step pos stack a nextState.cursor choice.isSome | return {}
    progress := more
    path := ⟨nextState, Solver.push path.moves a⟩
    counts := next
  return path.toPath

inductive ReplayStop where
  | unlocked
  | returnedToTitle
  | vmDeadEnd
  | stepLimit
  | controlCycle
  | inputFailed
  | transitionFailed
  | enterFailed
  deriving BEq, Repr, Inhabited

structure TargetReplay where
  reachedCard : Bool
  wroteFlag : Bool
  stop : ReplayStop
  fallbackChoices : Nat
  firstFallbackTaken : Option Nat
  firstFallbackPos : Option Cursor
  leftTargetSceneNoFallback : Bool
  taken : Array String
  detail : String
  deriving Inhabited

/-- Execute a planner-guided choice sequence from a reachable title state on the
Siglus VM, recording the actual cards observed/chosen before reaching the target,
and check whether the target card is reached and its persistent unlock register
(when present) is written to nonzero. -/
def guidedTarget (p : Program) (c : Catalog) (idx : Tags) (start : State) (choices : Array String)
    (targetSites : PreparedCardSites) (flag : Option Nat) (maxSteps : Option Nat := none) : TargetReplay := Id.run do
  let options := guidedOptions c choices
  let base := Solver.FastState.ofState start p.sceneTable.slotTable
  let some init := (match base.cursor with | some _ => some base | none => base.enter p 0)
    | return ⟨false, false, .enterFailed, 0, none, none, false, #[], "failed to enter title"⟩
  let mut s := init
  let mut mem : Choices := {}
  let mut counts : VisitCounts := {}
  let mut reachedCard := false
  let mut wroteFlag := false
  let mut progress := RunProgress.start init.cursor init.stack
  let mut remaining := maxSteps
  let mut hitDetail := ""
  let mut taken : Array String := #[]
  let mut stop : ReplayStop := .stepLimit
  let mut fallbackChoices : Nat := 0
  let mut firstFallbackTaken : Option Nat := none
  let mut firstFallbackPos : Option Cursor := none
  let mut targetScene : Option Nat := none
  let mut leftTargetSceneNoFallback := false
  let hasHistory := targetSites.hasHistory || !idx.historySites.isEmpty
  let historyCursors :=
    if targetSites.hasHistory then
      targetSites.historyCursors.fold (fun acc pos => acc.insert pos) idx.historySites
    else idx.historySites
  repeat
    if let some limit := remaining then
      if limit == 0 then break
      remaining := some (limit-1)
    let some pos := s.cursor |
      stop := .returnedToTitle
      if reachedCard && !wroteFlag && fallbackChoices == 0 then
        leftTargetSceneNoFallback := true
      break
    if reachedCard then
      if let some ts := targetScene then
        if pos.scene != ts && !wroteFlag && fallbackChoices == 0 then
          leftTargetSceneNoFallback := true
    let room := p.narrationRoom pos
    if room > 0 then
      let n0 := if !reachedCard then idx.freeRoom pos room else room
      let n := targetSites.sites.foldl (fun n site => PackedReplay.before pos site.site.cursor n) n0
      if n > 0 then
        progress := progress.skip n
        s := {s with cursor := some ⟨pos.scene, pos.pc + n⟩}
        continue
    let some (fallback, next) := inputAt p {} counts pos |
      stop := .inputFailed
      break
    let chosenOpt := suggestion options pos s counts
    let a := chosenOpt.getD fallback
    if chosenOpt.isNone && fallback != .advance then
      if !reachedCard && fallbackChoices == 0 then
        if let some (cfg, targetVerts) := targetSites.vmCfg then
          if vmTargetUnreachableAt cfg targetVerts s then
            stop := .vmDeadEnd
            break
      if firstFallbackTaken.isNone then
        firstFallbackTaken := some taken.size
        firstFallbackPos := some pos
      fallbackChoices := fallbackChoices + 1
    let some t := fastTransition p s a |
      stop := .transitionFailed
      break
    if !reachedCard then
      if let some tagsAt := idx.ordered[pos]? then
        for tag in tagsAt do
          if tag.card.matchesFast s a mem then
            taken := taken.push tag.card.id
      if let some atPos := targetSites.byCursor[pos]? then
        if atPos.any (·.matchesFast s a mem) then
          reachedCard := true
          targetScene := some pos.scene
          let line := (p.fetch pos).map (·.line) |>.getD 0
          hitDetail := s!"{scriptKey pos.scene line}"
    if let some f := flag then
      if t.regs.read ⟨.g, f⟩ != 0 then
        wroteFlag := true
        if reachedCard then
          return ⟨true, true, .unlocked, fallbackChoices, firstFallbackTaken, firstFallbackPos, false, taken, s!"{hitDetail}, G[{f}]=1"⟩
    else if reachedCard then
      return ⟨true, true, .unlocked, fallbackChoices, firstFallbackTaken, firstFallbackPos, false, taken, hitDetail⟩
    let some more := progress.step pos s.stack a t.cursor chosenOpt.isSome |
      stop := .controlCycle
      break
    progress := more
    if hasHistory then
      mem := recordChoiceFast p historyCursors mem s a
    counts := next
    s := t
  let flagMsg := match flag with
    | some f => s!", G[{f}]={if wroteFlag then 1 else 0}"
    | none => ""
  let fbMsg := match firstFallbackPos with
    | some q => s!", fb={scriptKey q.scene (((p.fetch q).map Instr.line).getD 0)}"
    | none => ""
  return ⟨reachedCard, if flag.isNone then reachedCard else wroteFlag, stop, fallbackChoices,
    firstFallbackTaken, firstFallbackPos, leftTargetSceneNoFallback, taken,
    s!"reachedCard={reachedCard}{flagMsg}, stop={reprStr stop}, fallbacks={fallbackChoices}{fbMsg}"⟩

open Lean (FromJson)

structure Requirement where
  kind : String
  key : Option String := none
  minimum : Option Int := none
  maximum : Option Int := none
  exact : Option Int := none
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
  basis : Option Guide.ConditionBasis := none
  modeled : Option Bool := none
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
  «section» : Nat
  menu : Option Bool := none
  date : Option Bool := none
  sideTarget : Option Bool := none
  returnsToReducedMenu : Option Bool := none
  routeEffects : Option String := none
  deriving FromJson, Inhabited

abbrev History := Std.HashMap String String
abbrev Nodes := Std.HashMap String Node
abbrev EventFlags := Std.HashMap String Nat

structure Frame where
  current : History := {}
  school : History := {}
  regs : Store := []
  deriving Inhabited

def Frame.g (s : Frame) (i : Nat) := s.regs.read ⟨.g,i⟩

def permits (s : Frame) (gate : Gate) (events : EventFlags := {}) : Bool := Id.run do
  match gate.kind with
  | "history" =>
    let h := if gate.school == some true then s.school else s.current
    return gate.accepts.any (·.contains h[gate.key.getD ""]?)
  | "clear" => return gate.flag.any fun i => some (s.g i != 0) == gate.matches
  | "progress" =>
    let some r := gate.requirement | return false
    match r.kind with
    | "orbs" =>
      let n := s.g 0
      return some (r.minimum.all (· ≤ n) && r.maximum.all (n ≤ ·) &&
        r.exact.all (· == n)) == gate.matches
    | "event" =>
      let some k := r.key | return false
      let some flag := events[k]? | return false
      return some (s.g flag != 0) == gate.matches
    | _ => return false
  | _ => return false

def routeHistoryMap (route : Array Gate) : Std.HashMap String (Array (Option String)) := Id.run do
  let mut m : Std.HashMap String (Array (Option String)) := {}
  for gate in route do
    if gate.kind == "history" && gate.school != some true then
      if let (some k, some acc) := (gate.key, gate.accepts) then
        match m[k]? with
        | some prev => m := m.insert k (prev.filter acc.contains)
        | none => m := m.insert k acc
  return m

/-- Reverse search data shared by all target checks for one export. -/
structure TargetIndex where
  root : String
  nodes : Nodes
  rev : Std.HashMap String (Array (String × Edge))
  keyDesc : Std.HashMap String (Std.HashSet String)
  fromRoot : Std.HashSet String
  events : EventFlags

private structure Demand where
  key : String
  values : Array (Option String)
  descendants : Std.HashSet String
  digest : UInt64

-- The descendant set and hash are determined by the same index and row.
-- Hash collisions still require equality of both the key and ordered values.
private def demand (idx : TargetIndex) (k : String) (vs : Array (Option String)) : Demand :=
  ⟨k, vs, idx.keyDesc[k]?.getD {}, hash (k, vs)⟩

private instance : BEq Demand := ⟨fun a b => a.key == b.key && a.values == b.values⟩
private instance : Hashable Demand := ⟨Demand.digest⟩

/-- Sorted by key, retaining accepted value order for exact visited-state equality. -/
private abbrev Requirements := List Demand

private def restrictKey (idx : TargetIndex) (key : String) (accepted : Array (Option String)) :
    Requirements → Option Requirements
  | [] => some [demand idx key accepted]
  | row :: rest => do
    if key == row.key then
      let values := row.values.filter accepted.contains
      guard (!values.isEmpty)
      return demand idx key values :: rest
    if key < row.key then return demand idx key accepted :: row :: rest
    return row :: (← restrictKey idx key accepted rest)

private def crossGates (frame : Frame) (idx : TargetIndex) (req : Requirements)
    (gates : Option (Array Gate)) :
    Option Requirements := do
  let some gates := gates | return req
  let mut next := req
  for gate in gates do
    if gate.kind == "history" && gate.school != some true then
      if let (some k, some acc) := (gate.key, gate.accepts) then
        guard (!acc.isEmpty)
        next ← restrictKey idx k acc next
    else guard (permits frame gate idx.events)
  return next

private def pruneDeadReqs (u : String) (req : Requirements) :
    Option Requirements :=
  req.filterM fun row =>
    if row.descendants.contains u then some true
    else if row.values.contains none then some false
    else none

private def consumeValue (k v : String) : Requirements → Option Requirements
  | [] => some []
  | row :: rest => do
    if k == row.key then
      guard (row.values.contains (some v))
      return rest
    if k < row.key then return row :: rest
    return row :: (← consumeValue k v rest)

private def crossNode (idx : TargetIndex) (frame : Frame) (u : String)
    (req : Requirements) (picks : List String) : Option (Requirements × List String) := do
  let node ← idx.nodes[u]?
  let mut req := req
  let mut picks := picks
  if let some (k, v) := node.pick then
    req ← consumeValue k v req
    picks := u :: picks
  if node.seen == some true then req ← consumeValue u u req
  return (← crossGates frame idx req node.gates, picks)

/-- Search backwards to the school root. The stack order and step budget
determine which witness is tried first on the VM. -/
def findPlannedChoices (idx : TargetIndex) (initRegs : Store) (goal : String) (route : Array Gate)
    (forcePick : Option (String × String) := none) (maxSteps : Nat := 15000) : Option (Array String) := do
  let frame : Frame := {regs := initRegs}
  let mut init := routeHistoryMap route
  if let some (k, v) := forcePick then
    if let some acc := init[k]? then guard (acc.contains (some v))
    init := init.insert k #[some v]
  let rows := (init.toList.mergeSort (·.1 ≤ ·.1)).map fun (k, vs) => demand idx k vs
  let (req, picks) ← crossNode idx frame goal rows []
  let req ← pruneDeadReqs goal req
  -- Reverse DFS prepends choices, sharing continuations across siblings.
  let mut stack := [(goal, req, picks)]
  let mut visited : Std.HashSet (String × Requirements) := ({} : Std.HashSet _).insert (goal, req)
  let mut budget := maxSteps
  while budget > 0 do
    let (u, req, picks) :: rest := stack | break
    stack := rest
    budget := budget - 1
    if u == idx.root then
      if req.all (·.values.contains none) then return picks.toArray
      continue
    for (p, edge) in idx.rev[u]?.getD #[] do
      if !idx.fromRoot.contains p then continue
      let some req := crossGates frame idx req edge.gates | continue
      let some req := pruneDeadReqs p req | continue
      let some (req, nextPicks) := crossNode idx frame p req picks | continue
      let (seen, updated) := visited.containsThenInsert (p, req)
      visited := updated
      unless seen do stack := (p, req, nextPicks) :: stack
  none

end Clannad.Verify.Planner
