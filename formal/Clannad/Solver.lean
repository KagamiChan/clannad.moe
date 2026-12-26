import Clannad.SearchState
import Std

namespace Clannad.Solver
open Clannad

structure Node where
  pos : Cursor
  ins : Instr
  next : Nat
  dest : Nat
  deriving Inhabited

/-- The extra vertex is the end of the source stream, never an implicit return. -/
structure Graph where
  nodes : Array Node
  pcs : Std.HashMap Nat (Array Nat)
  pred : Array (List Nat)
  returns : Array Nat
  slots : SlotTable := default
  deriving Inhabited

def Graph.vertex (g : Graph) (c : Cursor) := ((g.pcs[c.scene]?).bind (·[c.pc]?)).getD g.nodes.size

private def pureCue : Op → Bool
  | .event _ | .nar _ => true
  | _ => false

private def graphRows (scene : Nat) (keep : Std.HashSet Nat) (nodes : Array Node)
    (ids : Array (Option Nat)) : Code → Array Node × Array (Option Nat)
  | .branch _ left right =>
    let (nodes,ids) := graphRows scene keep nodes ids left
    graphRows scene keep nodes ids right
  | .flat rows => Id.run do
    let mut nodes := nodes
    let mut ids := ids
    for ins in rows do
      let pc := ids.size
      if pureCue ins.op && !keep.contains pc then ids := ids.push none
      else
        ids := ids.push (some nodes.size)
        nodes := nodes.push ⟨⟨scene,pc⟩,ins,0,0⟩
    return (nodes,ids)
  | block@(.narration count ..) => Id.run do
    let mut nodes := nodes
    let mut ids := ids
    for i in [:count] do
      let pc := ids.size
      if keep.contains pc then
        ids := ids.push (some nodes.size)
        nodes := nodes.push ⟨⟨scene,pc⟩,(block.fetch i).get!,0,0⟩
      else ids := ids.push none
    return (nodes,ids)

def buildGraph (p : Program) (anchors : Array Observation) : Graph := Id.run do
  let mut keep : Std.HashMap Nat (Std.HashSet Nat) := {}
  for o in anchors do
    keep := keep.alter o.cursor.scene fun pcs => some ((pcs.getD {}).insert o.cursor.pc)
  let mut pcs : Std.HashMap Nat (Array Nat) := {}
  let mut nodes : Array Node := #[]
  for sc in p.sceneList do
    let (next,ids) := graphRows sc.id (keep[sc.id]?.getD {}) nodes #[] sc.stream
    nodes := next
    let mut point := none
    let mut map := Array.mkArray ids.size 0
    for j in [:ids.size] do
      let pc := ids.size-1-j
      point := ids[pc]!.orElse (fun _ => point)
      -- Zero encodes EOF until all scenes have been numbered.
      map := map.set! pc (point.map (·+1) |>.getD 0)
    pcs := pcs.insert sc.id map
  let sink := nodes.size
  pcs := pcs.map (fun _ rows => rows.map (fun n => if n == 0 then sink else n-1))
  let vertex := fun id pc => ((pcs[id]?).bind (·[pc]?)).getD sink
  let mut pred := Array.mkArray (sink+1) []
  let mut returns := #[]
  for i in [:nodes.size] do
    let n := nodes[i]!
    let next := vertex n.pos.scene (n.pos.pc+1)
    let dest := match n.ins.op with
      | .call id pc | .jump id pc => vertex id pc
      | .go pc | .test _ pc => vertex n.pos.scene pc
      | _ => sink
    let edges := match n.ins.op with
      | .call .. | .test .. => [next,dest]
      | .go _ | .jump .. => [dest]
      | .ret | .returnmenu => []
      | _ => [next]
    for e in edges do
      if e < sink then pred := pred.modify e (i :: ·)
    if n.ins.op == .ret then returns := returns.push i
    nodes := nodes.set! i {n with next,dest}
  return ⟨nodes,pcs,pred,returns,p.sceneTable.slotTable⟩

private def distances (g : Graph) (seeds : Array Nat) : Array Nat := Id.run do
  let inf := g.nodes.size+1
  let mut dist := Array.mkArray inf inf
  let mut q := #[]
  for i in seeds do
    if i < g.nodes.size then dist := dist.set! i 0; q := q.push i
  let mut head := 0
  while head < q.size do
    let i := q[head]!
    head := head+1
    for prev in g.pred[i]! do
      if dist[prev]! == inf then
        dist := dist.set! prev (dist[i]!+1)
        q := q.push prev
  return dist

def bit (r : Slot) : Nat := 1 <<< slotCode r

def reads : Expr → Nat
  | .lit _ => 0
  | .read r => bit r
  | .bin _ x y => reads x ||| reads y

@[inline] def bitMask (table : SlotTable) (r : Slot) : RegMask :=
  RegMask.empty.setBit (table.bitIndex r)

def readsMask (table : SlotTable) : Expr → RegMask
  | .lit _ => RegMask.empty
  | .read r => bitMask table r
  | .bin _ x y => (readsMask table x).or (readsMask table y)

/-- The registers a predicate reads, in source order and with duplicates. -/
def readSlots : Expr → List Slot
  | .lit _ => []
  | .read r => [r]
  | .bin _ x y => readSlots x ++ readSlots y

structure Slice where
  distance : Array Nat
  live : Array RegMask
  considers : Array Bool
  deriving Inhabited

/-- Backwards liveness and control dependence. Transparent instructions inherit their
successor's representative. Branches with identical continuations need no guard.
Returns propagate the liveness of callers, including nested calls. -/
def slice (g : Graph) (ret : Array Nat) (target : Nat) (after : RegMask := RegMask.empty) : Slice := Id.run do
  let table := g.slots
  let size := g.nodes.size
  let inf := size+1
  let dist := distances g #[target]
  let mut reps := Array.mkArray (size+2) size
  let mut live := Array.mkArray (size+2) RegMask.empty
  let mut relevant := Array.mkArray size false
  let mut callerMask := RegMask.empty
  -- Outside both reverse cones every successor is dead too. Give those
  -- vertices the sink representative without scheduling their transfers.
  let mut queue := #[]
  let mut queued := Array.mkArray size false
  for k in [:size] do
    let i := size - 1 - k
    if dist[i]! != inf || ret[i]! != inf then
      reps := reps.set! i i
      queue := queue.push i
      queued := queued.set! i true
  let mut head := 0
  while head < queue.size do
    let i := queue[head]!
    head := head+1
    queued := queued.set! i false
    let n := g.nodes[i]!
    let a := min n.next size
    let b := min n.dest size
    let mut rep := reps[a]!
    let mut mask := live[a]!
    if i == target then
      rep := i
      mask := after
    else
      match n.ins.op with
      | .ret => rep := inf; mask := callerMask
      | .returnmenu => rep := size; mask := RegMask.empty
      | .jump .. | .go _ => rep := reps[b]!; mask := live[b]!
      | .test e _ =>
        if reps[a]! != reps[b]! then
          rep := i
          mask := (mask.or live[b]!).or (readsMask table e)
      | .call .. =>
        let nextCaller := callerMask.or mask
        if rep != size && nextCaller != callerMask then
          callerMask := nextCaller
          for k in g.returns do
            unless queued[k]! do
              queued := queued.set! k true
              queue := queue.push k
        if reps[b]! != inf then
          rep := i
          mask := mask.or live[b]!
      | .set r e =>
        let idx := table.bitIndex r
        if mask.testBit idx then
          rep := i
          mask := (mask.clearBit idx).or (readsMask table e)
      | .menu r _ | .nameCheck r .. | .dialog r =>
        let idx := table.bitIndex r
        if mask.testBit idx then
          rep := i
          mask := mask.clearBit idx
      | _ => pure ()
    if rep != reps[i]! || mask != live[i]! then
      reps := reps.set! i rep
      live := live.set! i mask
      for prev in g.pred[i]! do
        unless queued[prev]! do
          queued := queued.set! prev true
          queue := queue.push prev
    relevant := relevant.set! i (rep == i)
  return ⟨dist,live,relevant⟩

/-- Run lengths are storage only. The checker replays the original actions. -/
abbrev Moves := List (Action × Nat)

def push (moves : Moves) (a : Action) (n := 1) : Moves :=
  if n == 0 then moves else match moves with
  | (last,k) :: tail => if last == a then (a,k+n)::tail else (a,n)::moves
  | [] => [(a,n)]

def expand (moves : Moves) : List Action :=
  moves.foldl (fun acc (a,n) => List.replicate n a ++ acc) []

/-- Append run-length encoded suffix moves onto a prefix move list. -/
def graftMoves (prefixMoves suffixMoves : Moves) : Moves :=
  suffixMoves.reverse.foldl (fun ms (a, n) => push ms a n) prefixMoves

/-- Dense guard bits are meaningful only with the slot table that indexed them. -/
structure TitleGuardMask where
  table : SlotTable
  bits : RegMask

def titleGuardMask (p : Program) : TitleGuardMask :=
  let table := p.sceneTable.slotTable
  ⟨table, p.entries.foldl (fun m e => m.or (readsMask table e.guard)) RegMask.empty⟩

/-- Canonical title-entry key for a machine state using a precomputed
`titleGuardMask`. When `s.cursor = none`, `enterTitle` reads only `s.names`,
registers tested by entry guards, and `.g` registers (retaining their list
order), while resetting `stack` and `syscomEnabled`. Two title states with the
same canonical key therefore produce bit-for-bit identical forward VM
transitions from every title entry. Non-title (`cursor = some _`) states are
returned unchanged. -/
def titleKeyStateWithMask (guardMask : TitleGuardMask) (s : State) : State :=
  if s.cursor.isNone then
    { s with
      stack := []
      syscomEnabled := true
      regs := s.regs.filter fun (r, _) => r.bank == .g || guardMask.bits.testBit (guardMask.table.bitIndex r) }
  else s

/-- Canonical title-entry key for a machine state. Thin wrapper over
`titleKeyStateWithMask`. -/
def titleKeyState (p : Program) (s : State) : State :=
  titleKeyStateWithMask (titleGuardMask p) s

structure Path where
  state : State := {}
  moves : Moves := []
  deriving Inhabited

def Path.step (p : Program) (path : Path) (a : Action) : Option Path := do
  return ⟨← transition p path.state a, push path.moves a⟩

def Path.afterNarrations (path : Path) (pos : Cursor) (n : Nat) : Path :=
  ⟨path.state.afterNarrations pos n,push path.moves .advance n⟩

private def nextCue (g : Graph) (pos : Cursor) : Option (Cursor × Nat × Nat) := do
  let id := g.vertex pos
  let n ← g.nodes[id]?
  guard (n.pos.scene == pos.scene && n.pos.pc ≥ pos.pc)
  return (n.pos,n.pos.pc-pos.pc,id)

structure FastPath where
  state : FastState
  moves : Moves
  deriving Inhabited

def FastPath.ofPath (path : Path) (table : SlotTable := default) : FastPath :=
  ⟨FastState.ofState path.state table,path.moves⟩

def FastPath.toPath (path : FastPath) : Path := ⟨path.state.toState,path.moves⟩

def FastPath.skipCues (path : FastPath) (g : Graph) : Option (FastPath × Nat) := do
  let (pos,count,id) ← nextCue g (← path.state.cursor)
  return (⟨{path.state with cursor := some pos},push path.moves .advance count⟩,id)

private structure Key where
  pos : Nat
  stack : List Cursor
  values : List (Nat × Int)
  stage : Nat
  root : Nat
  visits : List (Cursor × Nat)
  deriving BEq, Hashable, Inhabited

private def project (table : SlotTable) (regs : Store) (mask : RegMask) : List (Nat × Int) :=
  (regs.filterMap fun (r,v) =>
    if mask.testBit (table.bitIndex r) then some (slotCode r,v) else none).mergeSort (·.1 ≤ ·.1)

private def closer (g : Graph) (sl : Slice) (ret : Array Nat) (id : Nat) (stack : List Cursor) : Nat := Id.run do
  let inf := g.nodes.size+1
  let mut best := sl.distance[id]!
  let mut back := ret[id]!
  for frame in stack do
    if back ≥ inf then break
    let i := min (g.vertex frame) g.nodes.size
    best := min best (back + sl.distance[i]!)
    back := back + ret[i]!
  return best

inductive Result where
  | found (path : Path) (historyLength : Nat)
  | exhausted
  | limit (expanded stage : Nat)
  deriving Inhabited

/-- Outcome of one bounded search over ordered initial roots. Roots are explored
depth-first in order, so before a limit every root below the active one has been
fully explored. `budgetRoot` is the root that consumed the complete budget. -/
structure SearchReport where
  result : Result
  /-- Number of initial ordered roots fully explored before a limit. -/
  exhausted : Nat
  /-- Per-root flag: this root reached a checker that rejected its candidate. -/
  rejected : Array Bool
  /-- The root active when the complete budget was reached, for a `limit`. -/
  budgetRoot : Option Nat := none
  /-- The expansion budget (`expanded > budget`) stopped this search. -/
  hitExpandedLimit : Bool := false
  /-- The hidden pop budget (`popped > (budget+1)*64`) stopped this search. -/
  hitPoppedLimit : Bool := false
  /-- No slice could be prepared because a goal cursor is absent from the graph. -/
  missingGoal : Bool := false
  /-- Number of goal cursors in this plan, the denominator for `furthest`. -/
  goalCount : Nat := 0
  /-- Deepest goal stage reached by any popped candidate. -/
  furthest : Nat := 0
  /-- Number of expanded search states. -/
  expanded : Nat := 0
  /-- Checker calls that actually returned false (a root can call it repeatedly). -/
  checkerRejections : Nat := 0
  deriving Inhabited

/-- One forward completion reached from a canonical title root (`moves = []`) at
`stage == goals.size`. -/
structure SuffixCompletion where
  moves : Moves
  cut : Nat
  endState : State
  written : RegMask
  deriving Inhabited

/-- Outcome of one state-only bounded forward suffix search from a single
canonical title state. VM transitions from a title root depend only on the
starting machine state, never on prior `Moves`, so one collection can be cached
and grafted onto every prefix sharing that title state. -/
structure SuffixSearchReport where
  /-- Title slots touched on any explored branch, including rejected paths. -/
  footprint : RegMask := {}
  popped : Nat := 0
  completions : Array SuffixCompletion := #[]
  exhausted : Bool := false
  hitExpandedLimit : Bool := false
  hitPoppedLimit : Bool := false
  missingGoal : Bool := false
  goalCount : Nat := 0
  furthest : Nat := 0
  expanded : Nat := 0
  deriving Inhabited

/-- Observed failure boundary for one report row. Fields are pure diagnostics;
they never feed the solver's admission decision. `maxStage` is
`(deepest goal stage, that plan's goal count)`. `sampleRejection` is only the
real checker text when a checker returns one; a Bool-only checker contributes
its name and the count of actual rejection calls instead. -/
structure SearchDiag where
  hitExpandedLimit : Bool := false
  hitPoppedLimit : Bool := false
  missingGoal : Bool := false
  missingGoalReason : Option String := none
  rootsTried : Nat := 0
  maxStage : Nat × Nat := (0,0)
  expandedStates : Nat := 0
  indexedHitsTried : Nat := 0
  checkerRejections : Nat := 0
  sampleRejection : Option String := none
  /-- Where `sampleRejection` came from: `replay/extract` or a checker. -/
  sampleSource : Option String := none
  /-- The task checker kind that rejected the sample candidates. -/
  checker : Option String := none
  /-- The title frontier itself hit its replay budget before this task retried. -/
  titleFrontierLimited : Bool := false
  deriving Inhabited

def SearchDiag.ofReport (report : SearchReport) (roots indexed : Nat)
    (sampleRejection : Option String := none) (checker : Option String := none) : SearchDiag :=
  let tried := match report.result with
    | .exhausted => report.exhausted
    | .found .. | .limit .. => min roots (report.exhausted+1)
  { hitExpandedLimit := report.hitExpandedLimit
    hitPoppedLimit := report.hitPoppedLimit
    missingGoal := report.missingGoal
    rootsTried := if report.missingGoal then 0 else tried
    maxStage := (report.furthest,report.goalCount)
    expandedStates := report.expanded
    indexedHitsTried := indexed
    checkerRejections := report.checkerRejections
    sampleRejection, checker }

def SearchDiag.ofSuffixReport (report : SuffixSearchReport) (rootsTried : Nat)
    (checker : Option String := none) : SearchDiag :=
  { hitExpandedLimit := report.hitExpandedLimit
    hitPoppedLimit := report.hitPoppedLimit
    missingGoal := report.missingGoal
    rootsTried := if report.missingGoal then 0 else rootsTried
    maxStage := (report.furthest, report.goalCount)
    expandedStates := report.expanded
    checker }

def SearchDiag.merge (a b : SearchDiag) : SearchDiag :=
  -- Keep the denominator and depth from one observed plan, never mix them.
  let maxStage :=
    if a.maxStage.1 > b.maxStage.1 then a.maxStage
    else if b.maxStage.1 > a.maxStage.1 then b.maxStage
    else if a.maxStage.2 >= b.maxStage.2 then a.maxStage
    else b.maxStage
  -- A sample, its source and the checker that produced it always travel together.
  let (sampleRejection,sampleSource,checker) :=
    if a.sampleRejection.isSome then (a.sampleRejection,a.sampleSource,a.checker)
    else if b.sampleRejection.isSome then (b.sampleRejection,b.sampleSource,b.checker)
    else if a.checker.isSome then (none,none,a.checker)
    else (none,none,b.checker)
  { hitExpandedLimit := a.hitExpandedLimit || b.hitExpandedLimit
    hitPoppedLimit := a.hitPoppedLimit || b.hitPoppedLimit
    missingGoal := a.missingGoal || b.missingGoal
    missingGoalReason := match a.missingGoalReason with | some _ => a.missingGoalReason | none => b.missingGoalReason
    rootsTried := a.rootsTried+b.rootsTried
    maxStage
    expandedStates := a.expandedStates+b.expandedStates
    indexedHitsTried := a.indexedHitsTried+b.indexedHitsTried
    checkerRejections := a.checkerRejections+b.checkerRejections
    sampleRejection, sampleSource, checker
    titleFrontierLimited := a.titleFrontierLimited || b.titleFrontierLimited }

def Graph.returnDistances (g : Graph) := distances g g.returns

/-- Shared backward-slice cache keyed by `(targetNode, liveMask)`. -/
abbrev SliceCache := Std.HashMap (Nat × RegMask) Slice

/-- The live inputs of each later goal flow backwards into the preceding slice.
Prepare once for all legal prefixes considered for the same obligation. A goal
cursor outside the graph is reported explicitly instead of looking exhausted. -/
def prepareCheckedCached (g : Graph) (ret : Array Nat) (cache : SliceCache)
    (goals : Array Observation) : Array Slice × Option String × SliceCache := Id.run do
  let table := g.slots
  let mut cache := cache
  let mut slices := #[]
  let mut after := RegMask.empty
  for k in [:goals.size] do
    let goal := goals[goals.size-1-k]!
    let i := g.vertex goal.cursor
    if i ≥ g.nodes.size then
      return (#[], some s!"missing goal cursor {goal.cursor.scene}:{goal.cursor.pc}", cache)
    let needed := ((goal.branch.map (fun (e,_) => readsMask table e)).getD RegMask.empty).or
      ((goal.scope.map (fun (e,_) => readsMask table e)).getD RegMask.empty)
    let mask := after.or needed
    let key := (i, mask)
    let sl ← match cache[key]? with
      | some cached => pure cached
      | none =>
        let computed := slice g ret i mask
        cache := cache.insert key computed
        pure computed
    if k+1 < goals.size then
      let prev := g.vertex goals[goals.size-2-k]!.cursor
      after := sl.live[prev]!
    slices := slices.push sl
  return (slices.reverse, none, cache)

def prepareChecked (g : Graph) (ret : Array Nat) (goals : Array Observation) :
    Array Slice × Option String :=
  let (slices, reason, _) := prepareCheckedCached g ret {} goals
  (slices, reason)

/-- Populate a shared `SliceCache` across all goal plans in parallel by backward
stage, so each unique `(targetNode, liveMask)` fixpoint is computed at most once. -/
def populateSliceCache (g : Graph) (ret : Array Nat) (cache : SliceCache)
    (goalArrays : Array (Array Observation)) : IO SliceCache := do
  let table := g.slots
  let mut cache := cache
  let mut active : Array (Array Observation × RegMask) := #[]
  for goals in goalArrays do
    unless goals.isEmpty do
      active := active.push (goals, RegMask.empty)
  let mut stage := 0
  while !active.isEmpty do
    let mut missing : Std.HashSet (Nat × RegMask) := {}
    for (goals, after) in active do
      let goal := goals[goals.size - 1 - stage]!
      let i := g.vertex goal.cursor
      if i < g.nodes.size then
        let needed := ((goal.branch.map (fun (e,_) => readsMask table e)).getD RegMask.empty).or
          ((goal.scope.map (fun (e,_) => readsMask table e)).getD RegMask.empty)
        let key := (i, after.or needed)
        unless cache.contains key do
          missing := missing.insert key
    if !missing.isEmpty then
      let jobs ← missing.toArray.mapM fun key => do
        let job ← IO.asTask (IO.lazyPure fun _ => slice g ret key.1 key.2)
        return (key, job)
      for (key, job) in jobs do
        let sl ← IO.wait job >>= IO.ofExcept
        cache := cache.insert key sl
    let mut nextActive : Array (Array Observation × RegMask) := #[]
    for (goals, after) in active do
      if stage + 1 < goals.size then
        let goal := goals[goals.size - 1 - stage]!
        let i := g.vertex goal.cursor
        if i < g.nodes.size then
          let needed := ((goal.branch.map (fun (e,_) => readsMask table e)).getD RegMask.empty).or
            ((goal.scope.map (fun (e,_) => readsMask table e)).getD RegMask.empty)
          let sl := cache[(i, after.or needed)]!
          let prev := g.vertex goals[goals.size - 2 - stage]!.cursor
          nextActive := nextActive.push (goals, sl.live[prev]!)
    active := nextActive
    stage := stage + 1
  return cache

def prepare (g : Graph) (ret : Array Nat) (goals : Array Observation) : Array Slice :=
  (prepareChecked g ret goals).1
private abbrev SearchNode := FastPath × Nat × Nat × Bool × Nat × List (Cursor × Nat)
private abbrev SuffixNode := FastPath × Nat × Nat × Bool × List (Cursor × Nat) × RegMask

@[noinline] private def pushSearchEntries (p : Program) (g : Graph) (sl : Slice)
    (path : FastPath) (stage cut root : Nat) (visits : List (Cursor × Nat))
    (pending : List SearchNode) : List SearchNode := Id.run do
  let mut acc := pending
  for i in [:p.entries.size] do
    let id := g.vertex ⟨p.entries[i]!.scene,0⟩
    if sl.distance[id]! > g.nodes.size then continue
    if let some state := path.state.enter p i then
      let next : FastPath := ⟨state,push path.moves (.enter i)⟩
      acc := (next,stage,cut,false,root,visits)::acc
  return acc

@[inline] private def stepSearchChild (p : Program) (g : Graph) (ret : Array Nat)
    (sl : Slice) (n : Node) (goal : Observation) (historySites : Std.HashSet Cursor)
    (stage cut root : Nat) (visits : List (Cursor × Nat))
    (path : FastPath) (a : Action) : Option (Nat × SearchNode) := do
  let hit := path.state.matches goal a
  let state ← path.state.execute p n.pos n.ins.op a
  let next : FastPath := ⟨state,push path.moves a⟩
  let rank := if hit then 0 else ((state.cursor.map (fun c =>
    closer g sl ret (min (g.vertex c) g.nodes.size) state.stack)).getD (g.nodes.size+1))+1
  let cut' := if hit && stage == 0 then path.moves.foldl (fun n x => n+x.2) 0 else cut
  let visits' := match a with
    | .choose i => if historySites.contains n.pos then
        (n.pos,i) :: visits.filter (·.1 != n.pos) else visits
    | _ => visits
  return (rank,(next,(if hit then stage+1 else stage),cut',false,root,visits'))

@[noinline] private def expandSearchBranch (p : Program) (g : Graph) (ret : Array Nat)
    (sl : Slice) (n : Node) (goal : Observation) (historySites : Std.HashSet Cursor)
    (stage cut root : Nat) (visits : List (Cursor × Nat))
    (path : FastPath) (actions : List Action) (pending : List SearchNode) : List SearchNode :=
  let children := actions.filterMap (stepSearchChild p g ret sl n goal historySites stage cut root visits path)
  (children.mergeSort (·.1 ≤ ·.1)).map (·.2) ++ pending

/-- Search prioritizes reachable prefixes closest to the first goal. A rejected
candidate does not finish the search. Only the caller's checker admits evidence.
All initial roots share one budget; roots are consumed in order. -/
def searchSlices (p : Program) (g : Graph) (ret : Array Nat) (goals : Array Observation)
    (slices : Array Slice) (starts : Array Path) (budget : Nat)
    (accept : Path → Path → Nat → Bool := fun _ _ _ => true)
    (historySites : Std.HashSet Cursor := {}) (forbiddenMenus : List Cursor := []) : SearchReport := Id.run do
  -- A rejection can depend on the full witness prefix, even at identical states.
  let mut rejected := Array.mkArray starts.size false
  if slices.size != goals.size then
    return { result := .exhausted, exhausted := 0, rejected, missingGoal := true, goalCount := goals.size }
  let mut pending : List SearchNode := []
  let mut nextRoot := 0
  let mut seen : Std.HashSet Key := {}
  let mut expanded := 0
  let mut popped := 0
  let mut rejections := 0
  let mut furthest := 0
  -- DFS drains one root before the next. Materialize only roots we visit.
  while !pending.isEmpty || nextRoot < starts.size do
    if pending.isEmpty then
      pending := [(FastPath.ofPath starts[nextRoot]! g.slots,0,0,true,nextRoot,[])]
      nextRoot := nextRoot + 1
    let (path,stage,cut,initial,root,visits) := pending.head!
    popped := popped + 1
    if popped > (budget+1)*64 then
      return { result := .limit expanded furthest, exhausted := root, rejected, budgetRoot := some root, hitPoppedLimit := true, goalCount := goals.size, furthest := furthest, expanded := expanded, checkerRejections := rejections }
    pending := pending.tail!
    furthest := max furthest stage
    if stage == goals.size then
      let path := path.toPath
      if accept starts[root]! path cut then
        return { result := .found path cut, exhausted := root, rejected, goalCount := goals.size, furthest := furthest, expanded := expanded, checkerRejections := rejections }
      rejections := rejections+1
      rejected := rejected.set! root true
      continue
    if path.state.cursor.isNone then
      if initial then
        pending := pushSearchEntries p g slices[stage]! path stage cut root visits pending
      continue
    let some (path,id) := path.skipCues g | continue
    let sl := slices[stage]!
    if closer g sl ret id path.state.stack ≥ g.nodes.size+1 then continue
    let n := g.nodes[id]!
    let goal := goals[stage]!
    let atGoal := n.pos == goal.cursor
    -- A search only enters at its root. After choosing here the visit
    -- persists until the end of this run, regardless of the answer.
    if n.ins.op matches .menu .. then
      if forbiddenMenus.contains n.pos then continue
    let actions := match n.ins.op with
      | .menu _ choices =>
        if sl.considers[id]! || atGoal || historySites.contains n.pos then (List.range choices.size).map Action.choose else [.choose 0]
      | .dialog _ => if sl.considers[id]! then [.answer false,.answer true] else [.answer false]
      | _ => [.advance]
    if actions.length > 1 || n.ins.op matches .go _ then
      let key := Key.mk id path.state.stack (path.state.regs.projectMask sl.live[id]!) stage root visits
      if seen.contains key then continue
      seen := seen.insert key
      expanded := expanded+1
      if expanded > budget then
        return { result := .limit expanded furthest, exhausted := root, rejected, budgetRoot := some root, hitExpandedLimit := true, goalCount := goals.size, furthest := furthest, expanded := expanded, checkerRejections := rejections }
    match actions with
    | [a] =>
      -- A straight-line step can consume the register table. A closure over
      -- the parent path would retain it and force a copy on each write.
      if let some (_,next) := stepSearchChild p g ret sl n goal historySites stage cut root visits path a then
        pending := next::pending
    | _ =>
      pending := expandSearchBranch p g ret sl n goal historySites stage cut root visits path actions pending
  return { result := .exhausted, exhausted := starts.size, rejected, goalCount := goals.size, furthest := furthest, expanded := expanded, checkerRejections := rejections }

@[noinline] private def pushSuffixEntries (p : Program) (g : Graph) (sl : Slice)
    (path : FastPath) (stage cut : Nat) (visits : List (Cursor × Nat))
    (pending : List SuffixNode) : List SuffixNode × RegMask := Id.run do
  let mut acc := pending
  let mut guards := RegMask.empty
  for i in [:p.entries.size] do
    let id := g.vertex ⟨p.entries[i]!.scene, 0⟩
    if sl.distance[id]! > g.nodes.size then continue
    -- Include failed guards too, but only for entries that can reach the goal.
    guards := guards.or (readsMask g.slots p.entries[i]!.guard)
    if let some state := path.state.enter p i then
      let next : FastPath := ⟨state, push path.moves (.enter i)⟩
      acc := (next, stage, cut, false, visits, RegMask.empty) :: acc
  return (acc, guards)

@[inline] private def stepSuffixChild (p : Program) (g : Graph) (ret : Array Nat)
    (sl : Slice) (n : Node) (goal : Observation) (historySites : Std.HashSet Cursor)
    (stage cut : Nat) (visits : List (Cursor × Nat))
    (written : RegMask) (path : FastPath) (a : Action) : Option (Nat × SuffixNode) := do
  let hit := path.state.matches goal a
  let state ← path.state.execute p n.pos n.ins.op a
  let next : FastPath := ⟨state, push path.moves a⟩
  let rank := if hit then 0 else ((state.cursor.map (fun c =>
    closer g sl ret (min (g.vertex c) g.nodes.size) state.stack)).getD (g.nodes.size + 1)) + 1
  let cut' := if hit && stage == 0 then path.moves.foldl (fun n x => n + x.2) 0 else cut
  let visits' := match a with
    | .choose i => if historySites.contains n.pos then
        (n.pos, i) :: visits.filter (·.1 != n.pos) else visits
    | _ => visits
  return (rank, (next, (if hit then stage + 1 else stage), cut', false, visits', written))

@[noinline] private def expandSuffixBranch (p : Program) (g : Graph) (ret : Array Nat)
    (sl : Slice) (n : Node) (goal : Observation) (historySites : Std.HashSet Cursor)
    (stage cut : Nat) (visits : List (Cursor × Nat))
    (written : RegMask) (path : FastPath) (actions : List Action) (pending : List SuffixNode) : List SuffixNode :=
  let children := actions.filterMap (stepSuffixChild p g ret sl n goal historySites stage cut visits written path)
  (children.mergeSort (·.1 ≤ ·.1)).map (·.2) ++ pending

/-- State-only forward suffix collector for a single canonical title root
`{state := titleState, moves := []}`. Collects every completion reaching
`stage == goals.size` within `budget` without invoking a prefix-dependent
checker, so callers can cache and graft completions across all prefixes sharing
`titleState`. -/
def collectTitleSuffixes (p : Program) (g : Graph) (ret : Array Nat) (goals : Array Observation)
    (slices : Array Slice) (titleState : State) (budget : Nat)
    (historySites : Std.HashSet Cursor := {}) (forbiddenMenus : List Cursor := []) : SuffixSearchReport := Id.run do
  if slices.size != goals.size then
    return { missingGoal := true, goalCount := goals.size }
  let mut pending : List SuffixNode := [(FastPath.ofPath {state := titleState} g.slots, 0, 0, true, ([] : List (Cursor × Nat)), RegMask.empty)]
  let mut seen : Std.HashSet Key := {}
  let mut completions : Array SuffixCompletion := #[]
  let mut footprint := RegMask.empty
  for goal in goals do
    for (e,_) in goal.branch.toList ++ goal.scope.toList do
      footprint := footprint.or (readsMask g.slots e)
  let mut expanded := 0
  let mut popped := 0
  let mut furthest := 0
  while !pending.isEmpty do
    let (path, stage, cut, initial, visits, written) := pending.head!
    popped := popped + 1
    if popped > (budget + 1) * 64 then
      return {
        footprint, completions, popped
        exhausted := false
        hitPoppedLimit := true
        goalCount := goals.size
        furthest
        expanded
      }
    pending := pending.tail!
    furthest := max furthest stage
    if stage == goals.size then
      completions := completions.push ⟨path.moves, cut, path.state.toState, written⟩
      continue
    if path.state.cursor.isNone then
      if initial then
        let (next, guards) := pushSuffixEntries p g slices[stage]! path stage cut visits pending
        pending := next
        footprint := footprint.or guards
      continue
    let some (path, id) := path.skipCues g | continue
    let sl := slices[stage]!
    if closer g sl ret id path.state.stack ≥ g.nodes.size + 1 then continue
    let n := g.nodes[id]!
    let goal := goals[stage]!
    let atGoal := n.pos == goal.cursor
    -- A search only enters at its root. After choosing here the visit
    -- persists until the end of this run, regardless of the answer.
    if n.ins.op matches .menu .. then
      if forbiddenMenus.contains n.pos then continue
    let actions := match n.ins.op with
      | .menu _ choices =>
        if sl.considers[id]! || atGoal || historySites.contains n.pos then
          (List.range choices.size).map Action.choose
        else [.choose 0]
      | .dialog _ => if sl.considers[id]! then [.answer false, .answer true] else [.answer false]
      | _ => [.advance]
    if actions.length > 1 || n.ins.op matches .go _ then
      let key := Key.mk id path.state.stack (path.state.regs.projectMask sl.live[id]!) stage 0 visits
      if seen.contains key then continue
      seen := seen.insert key
      expanded := expanded + 1
      if expanded > budget then
        return {
          footprint, completions, popped
          exhausted := false
          hitExpandedLimit := true
          goalCount := goals.size
          furthest
          expanded
        }
    -- Every untouched global is constant across the entire search tree, so
    -- it cannot distinguish two visited keys at the same node and stage.
    -- Count writes too, including clears that leave no row in the result.
    match n.ins.op with
    | .test e _ | .set _ e => footprint := footprint.or (readsMask g.slots e)
    | _ => pure ()
    let mut written := written
    if let some dst := n.ins.op.destination then
      if dst.bank == .g then
        let bit := g.slots.bitIndex dst
        written := written.setBit bit
        footprint := footprint.setBit bit
    match actions with
    | [a] =>
      if let some (_, next) := stepSuffixChild p g ret sl n goal historySites stage cut visits written path a then
        pending := next :: pending
    | _ =>
      pending := expandSuffixBranch p g ret sl n goal historySites stage cut visits written path actions pending
  return {
    footprint, completions, popped
    exhausted := true
    goalCount := goals.size
    furthest
    expanded
  }

/-- Explore reachable titles, retaining a legal action sequence for each.
The bound counts popped queue entries. A nonempty tail records a budget cut. -/
def titlePrefixes (p : Program) (starts : Array Path) (budget : Nat) : Array Path × Bool := Id.run do
  let mut roots : Std.HashSet (NameMode × Moves) := {}
  let mut queue : Array (Nat × FastPath) := #[]
  for path in starts do
    let key := (path.state.names,path.moves)
    if roots.contains key then continue
    roots := roots.insert key
    queue := queue.push (queue.size, FastPath.ofPath path p.sceneTable.slotTable)
  let initial := queue.size
  let mut seen : Std.HashMap UInt64 (Array (Nat × Thunk State)) := {}
  let mut titles := #[]
  let mut head := 0
  while head < queue.size && head < budget do
    let (root,path) := queue[head]!
    head := head+1
    let s := path.state
    let h := mixHash (hash root) s.stateHash
    let bucket := seen[h]?.getD #[]
    if bucket.any (fun (r, st) => r == root && s.eqState st.get) then continue
    let st := Thunk.mk fun _ => s.toState
    seen := seen.insert h (bucket.push (root, st))
    if s.cursor.isNone && head > initial then titles := titles.push ⟨st.get, path.moves⟩
    match s.cursor with
    | none =>
      for i in [:p.entries.size] do
        if let some next := s.enter p i then
          queue := queue.push (root, ⟨next, push path.moves (.enter i)⟩)
    | some pos =>
      let room := p.narrationRoom pos
      if room > 0 then
        if s.syscomEnabled then
          if let some back := s.execute p pos (.nar none) .interrupt then
            queue := queue.push (root, ⟨back, push path.moves .interrupt⟩)
        queue := queue.push (root, ⟨{s with cursor := some {pos with pc := pos.pc + room}}, push path.moves .advance room⟩)
        continue
      let some ins := p.fetch pos | continue
      let actions : List Action := match ins.op with
        | .menu _ opts => .interrupt :: (List.range opts.size).map Action.choose
        | .nar _ => [.interrupt, .advance]
        | .dialog _ => [.answer false, .answer true]
        | _ => [.advance]
      for a in actions do
        if let some next := s.execute p pos ins.op a then
          queue := queue.push (root, ⟨next, push path.moves a⟩)
  return (titles, head < queue.size)

def findPrepared (p : Program) (g : Graph) (ret : Array Nat) (goals : Array Observation)
    (slices : Array Slice) (starts : Array Path) (budget : Nat)
    (accept : Path → Nat → Bool := fun _ _ => true) (historySites : Std.HashSet Cursor := {})
    (evolveTitles := true) : Result := Id.run do
  let result := (searchSlices p g ret goals slices starts budget (fun _ => accept) historySites).result
  if !evolveTitles || (result matches .found ..) then return result
  let (evolved,cut) := titlePrefixes p starts budget
  let unfinished := match result with
    | .exhausted => if cut then Result.limit budget 0 else result
    | _ => result
  if evolved.isEmpty then return unfinished
  match (searchSlices p g ret goals slices evolved budget (fun _ => accept) historySites).result with
  | .exhausted => return unfinished
  | other => return other

def findPath (p : Program) (g : Graph) (start : Path) (goals : Array Observation)
    (budget : Nat := 500000) : Result :=
  let ret := g.returnDistances
  (searchSlices p g ret goals (prepare g ret goals) #[start] budget).result

/-- A guard reached with the wrong registers needs a predecessor checkpoint.
Prefer nearby input sites that control the target slice. Distinct concrete
prefixes survive ranking even when their registers have converged. -/
def predecessorSeeds {α : Type} (g : Graph) (ret : Array Nat) (sl : Slice) (goal : Observation)
    (pool : Std.HashMap Cursor (Array α)) (titles : Array Path) (pathOf : α → Path)
    (eligible : α → Bool := fun _ => true) : Array Path := Id.run do
  let mut ranked := #[]
  let mut later := #[]
  let mut exact := #[]
  for point in pool[goal.cursor]?.getD #[] do
    unless eligible point do continue
    let path := pathOf point
    if goal.matches path.state (goal.action.getD .advance) then exact := exact.push path
    else later := later.push path
  for (pos,points) in pool do
    let i := g.vertex pos
    if pos == goal.cursor || i ≥ g.nodes.size || !sl.considers[i]! then continue
    unless g.nodes[i]!.ins.op matches .menu .. | .dialog _ do continue
    -- Stack and live values distinguish ways this input can affect the guard.
    -- Revisit converged prefixes afterwards, since the checker can inspect history.
    let mut variants : Std.HashSet (List Cursor × List (Nat × Int)) := {}
    for point in points do
      unless eligible point do continue
      let path := pathOf point
      let distance := closer g sl ret i path.state.stack
      if distance > g.nodes.size then continue
      let key := (path.state.stack,project g.slots path.state.regs sl.live[i]!)
      if variants.contains key then later := later.push path
      else
        variants := variants.insert key
        ranked := ranked.push (distance,i,path)
  let sorted := ranked.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2.1 < b.2.1)
  return exact ++ sorted.map (·.2.2) ++ later ++ titles

/-- Beyond the certified automatic segment (fixtures and edited scripts),
detect a control cycle or an unmatched recursive call. Different pending
continuations can legitimately invoke the same helper. -/
abbrev PendingCalls := Std.HashMap Cursor (List (List Cursor))

def rememberControl (seen : PendingCalls) (pos : Cursor) (stack : List Cursor) :
    Option PendingCalls :=
  let prior := seen[pos]?.getD []
  if prior.any (·.isSuffixOf stack) then none else some (seen.insert pos (stack :: prior))

/-- Follow default inputs, optionally taking the first legal interrupt.
The automatic rank prepays calls and their continuations. After that rank,
only foreign programs can still be advancing, so detect repeated control
there without building a visited set on every Steam instruction. An explicit
limit requests a prefix of the run, including external inputs. -/
def continueFork (p : Program) (start : Path) (limit : Option Nat := none)
    (interrupt := false) (autoRank : State → Nat := fun _ => 0) : Path := Id.run do
  let mut path := start
  let mut menus : Std.HashMap Cursor (List State) := {}
  let mut extra : PendingCalls := {}
  let mut left := limit.getD (autoRank start.state)
  repeat
    if limit.isSome && left == 0 then break
    let some pos := path.state.cursor | break
    if interrupt then
      if let some title := path.step p .interrupt then return title
    let n := p.narrationRoom pos
    if n > 0 then
      let count := if limit.isSome then min left n else n
      path := path.afterNarrations pos count
      left := left-count
      continue
    let some ins := p.fetch pos | break
    let action := match ins.op with
      | .menu .. => Action.choose 0
      | .dialog _ => .answer true
      | _ => .advance
    if action != .advance then
      let seen := menus[pos]?.getD []
      if (limit.isNone || action matches .choose _) && (seen.contains path.state || seen.length >= 128) then break
      menus := menus.insert pos (path.state :: seen)
      extra := {}
    else if left == 0 then
      let some fresh := rememberControl extra pos path.state.stack | break
      extra := fresh
    let some next := execute p path.state pos ins.op action | break
    path := ⟨next,push path.moves action⟩
    left := if limit.isSome || action == .advance then left-1 else autoRank next
  return path

end Clannad.Solver
