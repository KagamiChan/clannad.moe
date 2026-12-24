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
def guided (p : Program) (c : Catalog) (choices : Array String) : Solver.Path := Id.run do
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

inductive ReplayStop where
  | unlocked
  | returnedToTitle
  | vmDeadEnd
  | stepLimit
  | postCardStepLimit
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
    (targetSites : PreparedCardSites) (flag : Option Nat) (maxSteps : Nat := 40000) : TargetReplay := Id.run do
  let mut options : Std.HashMap Cursor (Array Observation) := {}
  for id in choices do
    for o in c.goals[id]?.getD #[] do
      if o.action.isSome then
        options := options.insert o.cursor ((options[o.cursor]?.getD #[]).push o)
  let base := Solver.FastState.ofState start p.sceneTable.slotTable
  let some init := (match base.cursor with | some _ => some base | none => base.enter p 0)
    | return ⟨false, false, .enterFailed, 0, none, none, false, #[], "failed to enter title"⟩
  let mut s := init
  let mut mem : Choices := {}
  let mut counts : VisitCounts := {}
  let mut reachedCard := false
  let mut wroteFlag := false
  let mut postSteps := 0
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
  for _ in [:maxSteps] do
    let some pos := s.cursor |
      stop := .returnedToTitle
      if reachedCard && !wroteFlag && fallbackChoices == 0 then
        leftTargetSceneNoFallback := true
      break
    if reachedCard then
      if let some ts := targetScene then
        if pos.scene != ts && !wroteFlag && fallbackChoices == 0 then
          leftTargetSceneNoFallback := true
      postSteps := postSteps + 1
      if postSteps > 4000 then
        stop := .postCardStepLimit
        break
    let room := p.narrationRoom pos
    if room > 0 then
      let n0 := if !reachedCard then idx.freeRoom pos room else room
      let n := targetSites.sites.foldl (fun n site =>
        let q := site.site.cursor
        if q.scene == pos.scene && q.pc ≥ pos.pc then min n (q.pc - pos.pc) else n) n0
      if n > 0 then
        s := {s with cursor := some ⟨pos.scene, pos.pc + n⟩}
        continue
    let some (fallback, next) := inputAt p {} counts pos |
      stop := .inputFailed
      break
    let opts := (options[pos]?.getD #[]).filter fun o => s.matches o o.action.get!
    let i := counts[pos]?.getD 0
    let chosenOpt := opts[i]?.bind (·.action)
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

end Clannad.Verify.Planner
