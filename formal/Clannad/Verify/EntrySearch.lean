import Clannad.Solver

namespace Clannad.Solver

/-- Intern a repeated return port at its earlier activation. The analysis
stack is a simple path of graph vertices. The VM keeps the concrete stack. -/
private def pushPort (port : Nat) (stack : List Nat) :
    {next : List Nat // stack.Nodup → next.Nodup} :=
  if h : port ∈ stack then
    ⟨stack.dropWhile (· != port), List.Nodup.sublist (List.dropWhile_sublist _)⟩
  else
    ⟨port :: stack, fun simple => List.nodup_cons.mpr ⟨h,simple⟩⟩

private def ports (g : Graph) (stack : List Cursor) : {s : List Nat // s.Nodup} :=
  stack.foldr (fun c acc =>
    let next := pushPort (g.vertex c) acc.val
    ⟨next.val, next.property acc.property⟩) ⟨[],List.nodup_nil⟩

/-- Return edges include every caller of a folded activation. -/
structure CallGraph where
  keys : Array (Nat × List Nat)
  succ : Array (List Nat)
  ids : Std.HashMap (Nat × List Nat) Nat
  postorder : Array Nat
  entries : Array Nat
  deriving Inhabited

def callGraph (p : Program) (g : Graph) : CallGraph := Id.run do
  let starts := p.entries.map fun e => (g.vertex ⟨e.scene,0⟩, ([] : List Nat))
  let mut keys := starts
  let mut ids := Std.HashMap.ofList (starts.toList.enum.map fun (i,k) => (k,i))
  let mut succ := #[]
  let mut callers : Std.HashMap (List Nat) (List Nat) := {}
  let mut returns := #[]
  let mut i := 0
  while i < keys.size do
    let (id,stack) := keys[i]!
    let mut edges := []
    if let some n := g.nodes[id]? then
      let next := match n.ins.op with
        | .test .. => [(n.next,stack),(n.dest,stack)]
        | .go .. | .jump .. => [(n.dest,stack)]
        | .call .. =>
          let callee := (pushPort n.next stack).val
          if callee == n.next :: stack then [(n.dest,callee)]
          else [(n.dest,callee),(n.next,stack)]
        | .ret => stack.head?.toList.map (·,stack.tail)
        | .returnmenu => []
        | _ => [(n.next,stack)]
      for key in next do
        if let some j := ids[key]? then edges := j::edges
        else
          edges := keys.size::edges
          ids := ids.insert key keys.size
          keys := keys.push key
      -- A repeated port has an additional continuation. Intern it now
      -- and wire it to every matching return after all callers are known.
      if let .call .. := n.ins.op then
        if let [continuation,callee] := edges then
          let context := keys[callee]!.2
          callers := callers.alter context fun old => some (continuation :: old.getD [])
          edges := [callee]
      if let .ret := n.ins.op then returns := returns.push i
    succ := succ.push edges.reverse
    i := i+1
  for k in returns do
    if let some extra := callers[keys[k]!.2]? then
      succ := succ.modify k (· ++ extra)
  let entries := Array.range starts.size
  let mut todo := entries.toList.map (·,false)
  let mut seen := Array.mkArray keys.size false
  let mut order := #[]
  while !todo.isEmpty do
    let (k,done_) := todo.head!
    todo := todo.tail!
    if done_ then order := order.push k
    else if !seen[k]! then
      seen := seen.set! k true
      todo := (succ[k]!.map (·,false)) ++ (k,true)::todo
  return ⟨keys,succ,ids,order,entries⟩

structure Phase where
  reprs : Array Nat
  live : Array RegMask
  distance : Array Nat
  deriving Inhabited

structure PhaseKey where
  goals : List (Cursor × RegMask)
  history : List Cursor
  deriving BEq, Hashable

structure PhaseCache where
  entries : Std.HashMap PhaseKey Phase := {}
  deriving Inhabited

private def phaseGoal (table : SlotTable) (goal : Observation) : Cursor × RegMask :=
  (goal.cursor, goalReads table goal)

def historyKey (history : Std.HashSet Cursor) : List Cursor :=
  if history.isEmpty then []
  else history.toList.mergeSort fun a b =>
    a.scene < b.scene || (a.scene == b.scene && a.pc ≤ b.pc)

/-- Backward data and control dependence for one required observation.
A nonzero representative denotes a forward continuation to a goal. -/
private def phase (g : Graph) (cg : CallGraph) (goal : Observation) (later : Option Phase)
    (history : Std.HashSet Cursor) : Phase := Id.run do
  let table := g.slots
  let needed := goalReads table goal
  let mut reps := Array.mkArray cg.keys.size 0
  let mut live := Array.mkArray cg.keys.size RegMask.empty
  let mut distance := Array.mkArray cg.keys.size cg.keys.size
  -- The second backward sweep admits a continuation across a retry edge.
  for _ in [:2] do
    for i in cg.postorder do
      let some n := g.nodes[cg.keys[i]!.1]? | continue
      let edges := cg.succ[i]!
      let first := edges.head?.map (reps[·]!) |>.getD 0
      let mut label := first
      let mut mask := edges.foldl (fun bits j => bits.or live[j]!) RegMask.empty
      let hit := n.pos == goal.cursor && later.all (fun next => edges.any (next.reprs[·]! != 0))
      if hit then
        label := i+1
        if let some next := later then
          mask := edges.foldl (fun bits j => bits.or next.live[j]!) mask
      if let .test e _ := n.ins.op then
        if edges.any (fun j => reps[j]! != first) then
          label := i+1
          mask := mask.or (readsMask table e)
      if n.ins.op == .ret && edges.any (fun j => reps[j]! != first) then
        label := i+1
      if label == 0 then continue
      if let some slot := n.ins.op.destination then
        let idx := table.bitIndex slot
        if mask.testBit idx then
          label := i+1
          mask := mask.clearBit idx
          if let .set _ e := n.ins.op then mask := mask.or (readsMask table e)
      if hit then mask := mask.or needed
      if history.contains n.pos then label := i+1
      let d := edges.foldl (fun d j => min d (distance[j]!+1)) cg.keys.size
      distance := distance.set! i (if hit then 0 else d)
      reps := reps.set! i label
      live := live.set! i mask
  return ⟨reps,live,distance⟩

/-- Precompute and memoize all backward phase layers for a goal list and history set. -/
def PhaseCache.addGoals (cache : PhaseCache) (g : Graph) (cg : CallGraph)
    (goals : List Observation) (history : Std.HashSet Cursor) : PhaseCache := Id.run do
  if goals.isEmpty then return cache
  let table := g.slots
  let hkey := historyKey history
  let mut entries := cache.entries
  let mut suffix : List (Cursor × RegMask) := []
  let mut later : Option Phase := none
  for goal in goals.reverse do
    suffix := phaseGoal table goal :: suffix
    let key : PhaseKey := ⟨suffix, hkey⟩
    match entries[key]? with
    | some cached => later := some cached
    | none =>
      let layer := phase g cg goal later history
      entries := entries.insert key layer
      later := some layer
  return ⟨entries⟩

/-- Precompute and memoize missing backward phase layers across multiple plans
in parallel waves ordered by suffix length. -/
def PhaseCache.precomputeIO (cache : PhaseCache) (g : Graph) (cg : CallGraph)
    (requests : Array (List Observation × Std.HashSet Cursor)) : IO PhaseCache := do
  let table := g.slots
  let mut maxLen := 0
  let mut prepared : Array (Array (Observation × (Cursor × RegMask)) × List Cursor × Std.HashSet Cursor) := #[]
  for (goals, history) in requests do
    if goals.isEmpty then continue
    maxLen := max maxLen goals.length
    let rev := goals.reverse.toArray.map fun goal => (goal, phaseGoal table goal)
    prepared := prepared.push (rev, historyKey history, history)
  let mut entries := cache.entries
  for len in [1:maxLen+1] do
    let mut wave : Array (PhaseKey × Observation × Option Phase × Std.HashSet Cursor) := #[]
    let mut queued : Std.HashSet PhaseKey := {}
    for (rev, hkey, history) in prepared do
      if rev.size < len then continue
      let mut suffix : List (Cursor × RegMask) := []
      for idx in [:len] do
        suffix := rev[idx]!.2 :: suffix
      let key : PhaseKey := ⟨suffix, hkey⟩
      if entries.contains key || queued.contains key then continue
      queued := queued.insert key
      let later := match suffix with
        | _ :: tail =>
          if tail.isEmpty then none
          else
            let tailKey : PhaseKey := ⟨tail, hkey⟩
            entries[tailKey]?
        | [] => none
      wave := wave.push (key, rev[len - 1]!.1, later, history)
    if wave.isEmpty then continue
    if h1 : wave.size = 1 then
      let (key, goal, later, history) := wave[0]
      entries := entries.insert key (phase g cg goal later history)
    else
      let jobs ← wave.mapM fun (key, goal, later, history) =>
        IO.asTask (IO.lazyPure fun _ => (key, phase g cg goal later history))
      for job in jobs do
        let (key, layer) ← IO.wait job >>= IO.ofExcept
        entries := entries.insert key layer
  return ⟨entries⟩

private def resolvePhases (g : Graph) (cg : CallGraph) (goals : List Observation)
    (history : Std.HashSet Cursor) (cache : PhaseCache) : Array Phase := Id.run do
  let table := g.slots
  let hkey := historyKey history
  let mut layers := []
  let mut suffix : List (Cursor × RegMask) := []
  for goal in goals.reverse do
    suffix := phaseGoal table goal :: suffix
    let key : PhaseKey := ⟨suffix, hkey⟩
    let layer := match cache.entries[key]? with
      | some cached => cached
      | none => phase g cg goal layers.head? history
    layers := layer :: layers
  return layers.toArray

/-- Reuse the digest across tests with the same live values and during
hash table growth. Equality always checks the entire projection. -/
private structure Projection where
  digest : UInt64
  values : List (Nat × Int)
  deriving BEq

private def projectKey (xs : List (Nat × Int)) : Projection := ⟨hash xs, xs⟩

private instance : Inhabited Projection := ⟨projectKey []⟩
private instance : Hashable Projection := ⟨Projection.digest⟩

private structure SearchItem where
  remaining : Nat
  dist : Nat
  order : Nat
  node : Nat
  path : FastPath
  stage : Nat
  cut : Nat
  visits : List (Cursor × Nat)
  projValid : Bool
  projMask : RegMask
  proj : Projection
  deriving Inhabited

private def regsChangedForMask (table : SlotTable) (op : Op) (emptyStack : Bool) (mask : RegMask) : Bool :=
  match op with
  | .set slot _ | .menu slot _ | .dialog slot | .nameCheck slot _ _ =>
    mask.testBit (table.bitIndex slot)
  | .ret => emptyStack
  | .returnmenu => true
  | _ => false

private def SearchItem.lt (a b : SearchItem) : Bool :=
  if a.remaining != b.remaining then a.remaining < b.remaining
  else if a.dist != b.dist then a.dist < b.dist
  else a.order < b.order

private def siftUp (h : Array SearchItem) (item : SearchItem) (idx : Nat) : Array SearchItem :=
  if hidx : idx > 0 then
    let parent := (idx - 1) / 2
    let p := h[parent]!
    if item.lt p then
      siftUp (h.set! idx p) item parent
    else
      h.set! idx item
  else
    h.set! idx item
termination_by idx
decreasing_by omega

private def heapPush (heap : Array SearchItem) (item : SearchItem) : Array SearchItem :=
  let h := heap.push item
  siftUp h item (h.size - 1)

private def siftDown (h : Array SearchItem) (last : SearchItem) (idx : Nat) : Array SearchItem :=
  let size := h.size
  let left := 2 * idx + 1
  if hleft : left < size then
    let right := left + 1
    let child :=
      if hright : right < size then
        if h[right].lt h[left] then right else left
      else left
    let c := h[child]!
    if c.lt last then
      siftDown (h.set! idx c) last child
    else
      h.set! idx last
  else
    h.set! idx last
termination_by h.size - idx
decreasing_by
  simp_wf
  split <;> (try split) <;> omega

private def heapPop? (heap : Array SearchItem) : Option (SearchItem × Array SearchItem) :=
  if hne : 0 < heap.size then
    let top := heap[0]
    let last := heap[heap.size - 1]
    let h := heap.pop
    if h.isEmpty then some (top, h)
    else some (top, siftDown h last 0)
  else
    none

-- Fold only the analysis stack. Recursive activations with different
-- concrete continuations must not merge during witness construction.
private structure EntryKey where
  stage : Nat
  projection : Projection
  stack : List Cursor
  visits : List (Cursor × Nat)
  deriving BEq, Hashable

private abbrev Visits := Array (Std.HashSet EntryKey)

/-- Partition visits by call-graph port. Take the bucket out before mutating
it so that neither the outer array nor the hash table needs copying. -/
@[inline] def visitPort {α : Type} [BEq α] [Hashable α]
    (seen : Array (Std.HashSet α)) (node : Nat) (key : α) : Bool × Array (Std.HashSet α) :=
  let (bucket, seen) := seen.swapAt! node {}
  let (old, next) := bucket.containsThenInsert key
  (old, seen.set! node next)

theorem visitPort_exact {α : Type} [BEq α] [Hashable α]
    (seen : Array (Std.HashSet α)) (node : Nat) (key : α) (h : node < seen.size) :
    visitPort seen node key = (seen[node].contains key, seen.set node (seen[node].insert key)) := by
  simp [visitPort, Array.swapAt!_def _ _ _ h, Array.set!_eq_setIfInBounds, Array.setIfInBounds,
    h, Array.set_set, Std.HashSet.containsThenInsert_fst, Std.HashSet.containsThenInsert_snd]

private structure EntryFrontier where
  pending : Array SearchItem
  nextOrder : Nat
  seen : Visits
  -- A single successor can bypass the heap, even on the last unit of fuel.
  current : Option SearchItem := none

private inductive ChunkResult
  | found (path : Path)
  | exhausted
  | paused (frontier : EntryFrontier) (fuel : Nat)
  deriving Inhabited

/-- A deterministic child always has a newer insertion index. A tie at
the frontier therefore loses. None denotes an unrestricted distance. -/
def distanceBound (remaining topRemaining topDistance : Nat) : Option Nat :=
  if remaining < topRemaining then none
  else some (if remaining == topRemaining then topDistance else 0)

theorem distanceBound_exact (r t limit d : Nat) :
    (distanceBound r t limit).all (d < ·) =
      (r < t || (r == t && d < limit)) := by
  by_cases h : r < t <;> by_cases e : r = t <;> simp [distanceBound, h, e]

/-- A non-goal test has exactly one child. Equal outgoing PCs select
the first edge regardless of the guard, as in the generic dispatcher. -/
@[inline] def testEdge (s : FastState) (pos : Cursor) (e : Expr) (alt : Nat) : FastState × Nat :=
  let pc := if s.regs.eval e != 0 then pos.pc+1 else alt
  ({s with cursor := some {pos with pc}}, if pc == pos.pc+1 then 0 else 1)

theorem testEdge_exact (p : Program) (s : FastState) (pos : Cursor) (e : Expr) (alt : Nat) :
    let (next,edge) := testEdge s pos e alt
    s.execute p pos (.test e alt) .advance = some next ∧
    edge = (if next.cursor == some {pos with pc := pos.pc+1} then 0 else 1) := by
  simp [testEdge, FastState.execute]

-- Bundle the read-only graph views once per chunk. Only the heap
-- cutoff, current goal and carried projection vary between blocks.
private structure Gate where
  graph : Graph
  calls : CallGraph
  history : Std.HashSet Cursor
  skip : Bool

@[noinline] private def Gate.step (ctx : Gate) (goal : Cursor) (mask : RegMask)
    (sl : Phase) (bound : Option Nat) (acc : Nat × Bool) (id : Nat) : Option (Nat × Bool) := do
  let node := ctx.graph.nodes[id]!
  guard (node.pos != goal && !(ctx.skip && ctx.history.contains node.pos))
  let [j] ← some ctx.calls.succ[acc.1]! | none
  guard (sl.reprs[j]! != 0)
  -- Every new order is later than the entire pending heap.
  guard (bound.all (sl.distance[j]! < ·))
  return (j, acc.2 && !regsChangedForMask ctx.graph.slots node.ins.op false mask)

private theorem push_advances (ms : Moves) (a b : Nat) :
    push (push ms .advance a) .advance b = push ms .advance (a+b) := by
  by_cases ha : a = 0
  · simp [ha,push]
  by_cases hb : b = 0
  · simp [hb,push]
  have pos : a+b ≠ 0 := by omega
  cases ms with
  | nil => simp [push,ha,hb,pos]
  | cons h t =>
    obtain ⟨act,k⟩ := h
    cases act <;> simp [push,ha,hb,pos,Nat.add_assoc]

/-- Accumulating a narration gap and one test in the pending run produces
the same state and exact certificate as flushing before dispatch. -/
theorem testRun_step (p : Program) (s : FastState) (pos : Cursor) (e : Expr) (alt : Nat)
    (ms : Moves) (steps gap : Nat) :
    ({s with cursor := some pos} : FastState).execute p pos (.test e alt) .advance =
      some (testEdge s pos e alt).1 ∧
    push (push (push ms .advance steps) .advance gap) .advance =
      push ms .advance (steps + gap + 1) := by
  refine ⟨?_, by rw [push_advances, push_advances, Nat.add_assoc]⟩
  exact (testEdge_exact p {s with cursor := some pos} pos e alt).1

@[noinline] private def projectLive (table : SlotTable) (regs : FastStore) (mask : RegMask)
    (valid : Bool) (prior : RegMask) (proj : Projection) : Projection :=
  if mask.isZero then default
  else if valid && prior == mask then proj
  else if valid && (mask.and prior) == mask then
    projectKey <| proj.values.filter fun (code, _) => mask.testBit (table.bitIndexOfCode code)
  else projectKey (regs.projectMask mask)

/-- Only fuse an ordinary test dispatch. A goal, a history barrier or a
compiled block must still go through the outer dispatcher. -/
@[inline] private def Gate.nextTest {p : Program} (ctx : Gate) (blocks : BigStep.Table p)
    (goal : Cursor) (j : Nat) (cursor : Option Cursor) : Option (Cursor × Expr × Nat × Nat) := do
  let id := ctx.calls.keys[j]!.1
  let n ← ctx.graph.nodes[id]?
  let .test e pc := n.ins.op | none
  let cur ← cursor
  guard (cur.scene == n.pos.scene && cur.pc ≤ n.pos.pc && n.pos != goal &&
    blocks[id]?.join.isNone && !(ctx.skip && ctx.history.contains n.pos))
  return (n.pos, e, pc, n.pos.pc - cur.pc)

private structure TestRun where
  seen : Visits
  pops : Nat
  orders : Nat
  child : Option SearchItem

/-- A chain of test winners never changes the store, stack, stage or
history. Charge each visited port and each successful enqueue separately.
The first test has already passed the visited check. -/
@[noinline] private def testRun (p : Program) (blocks : BigStep.Table p) (ctx : Gate)
    (sl : Phase) (goal : Cursor) (bound : Option Nat) (fuel : Nat)
    (path : FastPath) (remaining stage cut order : Nat) (visits : List (Cursor × Nat))
    (seen : Visits) (i : Nat) (pos : Cursor) (expr : Expr) (alt : Nat)
    (mask : RegMask) (proj : Projection) : TestRun := Id.run do
  let mut seen := seen
  let mut mask := mask
  let mut proj := proj
  let mut count := 1
  let mut steps := 1
  let mut i := i
  let mut (state,edge) := testEdge path.state pos expr alt
  let mut child? := none
  repeat
    let some j := ctx.calls.succ[i]![edge]? | return ⟨seen,count,count-1,none⟩
    if sl.reprs[j]! == 0 then return ⟨seen,count,count-1,none⟩
    let dist := sl.distance[j]!
    if count ≤ fuel && bound.all (dist < ·) then
      if let some (atTest,e,pc,gap) := ctx.nextTest blocks goal j state.cursor then
        let live := sl.live[j]!
        proj := projectLive ctx.graph.slots state.regs live true mask proj
        mask := live
        let (old,next) := visitPort seen j ⟨stage,proj,state.stack,visits⟩
        seen := next
        if old then return ⟨seen,count+1,count,none⟩
        (state,edge) := testEdge state atTest e pc
        i := j
        steps := steps + gap + 1
        count := count+1
        continue
    let child : SearchItem := ⟨remaining,dist,order+count-1,j,
      ⟨state,push path.moves .advance steps⟩,stage,cut,visits,true,mask,proj⟩
    child? := some child
    break
  return ⟨seen,count,count,child?⟩

private def searchChunk (p : Program) (blocks : BigStep.Table p) (g : Graph) (cg : CallGraph)
    (phases : Array Phase) (goals : Array Observation)
    (history : Std.HashSet Cursor) (skip : Bool) (accept : Path → Nat → Bool)
    (pending : Array SearchItem) (nextOrder : Nat)
    (seen : Visits)
    (fuel : Nat) (current : Option SearchItem) (chunkLimit : Nat) : ChunkResult := Id.run do
  let ctx : Gate := ⟨g,cg,history,skip⟩
  let mut pending := pending
  let mut nextOrder := nextOrder
  let mut seen := seen
  let mut fuel := fuel
  let mut current := current
  let mut popped := 0
  while fuel > 0 && popped < chunkLimit do
    let item ← match current with
      | some it =>
        current := none
        pure it
      | none =>
        let cur := pending
        pending := #[]
        let some (it, rest) := heapPop? cur | return .exhausted
        pending := rest
        pure it
    popped := popped + 1
    let ⟨remaining,_,_,i,path,stage,cut,visits,validProj,projMask,projection⟩ := item
    let sl := phases[stage]!
    if sl.reprs[i]! == 0 then continue
    let expectedId := cg.keys[i]!.1
    let some pos := path.state.cursor | continue
    let some n := g.nodes[expectedId]? | continue
    if n.pos.scene != pos.scene || n.pos.pc < pos.pc then continue
    let count := n.pos.pc - pos.pc
    let mut path : FastPath := if count == 0 then path else
      ⟨{path.state with cursor := some n.pos}, push path.moves .advance count⟩
    let goal := goals[stage]!
    -- Fuse only uninterrupted runs of heap winners. Tests are ports
    -- because they insert a projected key even on a deterministic arm.
    if let some ⟨_, block⟩ := blocks[expectedId]?.join then
      -- The heap root and goal stay fixed until the next dispatch.
      let bound := pending[0]?.bind fun top => distanceBound remaining top.remaining top.dist
      let mask := projMask
      let gate := ctx.step goal.cursor mask sl bound
      let left := min fuel (chunkLimit + 1 - popped)
      let ⟨⟨_,stack,regs,on,names⟩,moves⟩ := path
      let out := BigStep.runWith gate (fun acc _ _ _ => acc) block regs (i,validProj) 0 left on
      let state : FastState := ⟨some out.pos, out.frames ++ stack, out.regs, out.enabled, names⟩
      path := ⟨state, push moves .advance out.steps⟩
      if out.steps != 0 then
        let used := left - out.left
        let (j,valid) := out.log
        nextOrder := nextOrder + used
        fuel := fuel - used
        popped := popped + used - 1
        current := some ⟨remaining, sl.distance[j]!, nextOrder-1, j,
          path, stage, cut, visits, valid,
          if valid then mask else RegMask.empty, if valid then projection else default⟩
        continue
    fuel := fuel-1
    let relevant := sl.reprs[i]! == i+1
    let track := history.contains n.pos
    if skip && track then continue
    let actions := match n.ins.op with
      | .menu _ opts => if relevant then (List.range opts.size).map Action.choose else [.choose 0]
      | .dialog _ => if relevant then [.answer false,.answer true] else [.answer false]
      | _ => [.advance]
    let mut curProjValid := validProj
    let mut curProjMask := projMask
    let mut curProj := projection
    let table := g.slots
    if actions.length > 1 || (n.ins.op matches .test ..) then
      let mask := sl.live[i]!
      let proj := projectLive table path.state.regs mask curProjValid curProjMask curProj
      curProjValid := true
      curProjMask := mask
      curProj := proj
      let key : EntryKey := ⟨stage, proj, path.state.stack, visits⟩
      let (visited, nextSeen) := visitPort seen i key
      seen := nextSeen
      if visited then continue
    let edges := cg.succ[i]!
    -- Keep the projected visit above, but bypass action enumeration
    -- and certificate construction when this test cannot hit the goal.
    if let .test expr alt := n.ins.op then
      if n.pos != goal.cursor then
        let bound := pending[0]?.bind fun top => distanceBound remaining top.remaining top.dist
        let out := testRun p blocks ctx sl goal.cursor bound (min fuel (chunkLimit-popped))
          path remaining stage cut nextOrder visits seen i n.pos expr alt curProjMask curProj
        seen := out.seen
        nextOrder := nextOrder + out.orders
        popped := popped + (out.pops-1)
        fuel := fuel - (out.pops-1)
        let some child := out.child | continue
        if pending.isEmpty || child.lt pending[0]! then current := some child
        else pending := heapPush pending child
        continue
    let singleAction := actions.length == 1
    let keepProj := curProjValid && !regsChangedForMask table n.ins.op path.state.stack.isEmpty curProjMask
    let childProjMask := if keepProj then curProjMask else RegMask.empty
    let childProj := if keepProj then curProj else default
    -- A deterministic transition owns its input. Release the loop's reference
    -- before executing a write so the register page can update in place.
    let mut parent := path
    for a in actions do
      let ⟨before,moves⟩ := parent
      if singleAction then parent := default
      let hit := before.matches goal a
      let some state := before.execute p n.pos n.ins.op a | continue
      let next : FastPath := ⟨state,push moves a⟩
      let cut := if hit && stage == 0 then actionCount moves else cut
      if hit && stage+1 == goals.size then
        if accept next.toPath cut then return .found next.toPath
        continue
      -- A test falls through on success. Equal destinations have identical
      -- graph edges, so no second evaluation of the guard is necessary.
      let branch := match n.ins.op with
        | .test .. => if state.cursor == some {n.pos with pc := n.pos.pc+1} then 0 else 1
        | _ => 0
      let nextNode := if n.ins.op == .ret && edges.length > 1 then do
          let pos ← state.cursor
          cg.ids[(g.vertex pos, (ports g state.stack).val)]?
        else edges[branch]?
      let some j := nextNode | continue
      let nextStage := if hit then stage+1 else stage
      let nextSl := phases[nextStage]!
      if nextSl.reprs[j]! == 0 then continue
      let visits := match a with
        | .choose k => if track then (n.pos,k)::visits.filter (·.1 != n.pos) else visits
        | _ => visits
      let child : SearchItem := ⟨goals.size - nextStage, nextSl.distance[j]!, nextOrder, j, next, nextStage, cut, visits, keepProj, childProjMask, childProj⟩
      nextOrder := nextOrder + 1
      if singleAction && (pending.isEmpty || child.lt pending[0]!) then
        current := some child
      else
        pending := heapPush pending child
  if current.isNone && pending.isEmpty then return .exhausted
  return .paused ⟨pending, nextOrder, seen, current⟩ fuel

/-- Only an earlier successful sibling can eliminate this plan. -/
structure PlanPriority where
  earlierWon : Array (IO.Ref Bool)
  ownWon : IO.Ref Bool

def PlanPriority.cancelled (priority : PlanPriority) : IO Bool := do
  priority.earlierWon.anyM fun flag => flag.get

-- Consume the heap and visited set at each chunk boundary. Holding a
-- reference to the old frontier here would force a copy every 1024 pops.
private partial def searchEntryLoop (p : Program) (blocks : BigStep.Table p) (g : Graph) (cg : CallGraph)
    (phases : Array Phase) (goals : Array Observation)
    (history : Std.HashSet Cursor) (skip : Bool) (accept : Path → Nat → Bool)
    (cancel : Option PlanPriority) (chunkLimit : Nat)
    (frontier : EntryFrontier) (fuel : Nat) : IO ChunkResult := do
  if fuel == 0 then return .paused frontier 0
  if let some priority := cancel then
    if ← priority.cancelled then return .exhausted
  match searchChunk p blocks g cg phases goals history skip accept frontier.pending frontier.nextOrder
      frontier.seen fuel frontier.current chunkLimit with
  | .paused next remaining =>
    searchEntryLoop p blocks g cg phases goals history skip accept cancel chunkLimit next remaining
  | result => return result

/-- Resolve each checkpoint's return ports once per corpus snapshot, before
any phase-specific projection. Only force the dense store if at least one
plan uses this port. Preserve input order and the concrete stack. -/
def CallGraph.checkpointPort (cg : CallGraph) (g : Graph) (start : Path) : Option (Nat × Thunk FastPath) := do
  let pos ← start.state.cursor
  let i ← cg.ids[(g.vertex pos, (ports g start.state.stack).val)]?
  return (i, Thunk.mk fun _ => FastPath.ofPath start g.slots)

/-- Evaluate all entry guards once per snapshot with one persistent store.
The search can share a start only after matching its full entry image. -/
def entryImages (p : Program) (s : State) : Array (Option State) :=
  let regs := s.regs.filter (·.1.bank == .g)
  p.entries.map fun e =>
    if e.guard.eval s.regs != 0 then some {names := s.names, cursor := some ⟨e.scene,0⟩, regs}
    else none

theorem entryImages_sound (p : Program) (s : State) (h : s.cursor = none) (i : Nat) :
    (entryImages p s)[i]?.join = transition p s (.enter i) := by
  simp [entryImages, transition, h, enterTitle]
  cases p.entries[i]? <;> simp [guard]
  split <;> rfl

/-- Equal post-entry states have equal projections in every phase.
Keep the first legal prefix in title/entry order, before plan fan-out. -/
def entryOrigins (p : Program) (g : Graph) (cg : CallGraph) (titles : Array Path) :
    Array (Nat × FastPath) := Id.run do
  let mut seen : Std.HashSet (Nat × State) := {}
  let mut starts := #[]
  for title in titles do
    if title.state.cursor.isSome then continue
    let images := entryImages p title.state
    for j in [:cg.entries.size] do
      let some state := images[j]?.join | continue
      let i := cg.entries[j]!
      let (prior, next) := seen.containsThenInsert (i,state)
      seen := next
      if prior then continue
      let path := FastPath.ofPath ⟨state,push title.moves (.enter j)⟩ g.slots
      starts := starts.push (i,path)
  return starts

private def seedEntry (goalsArr : Array Observation)
    (phases : Array Phase) (origins : Array (Nat × FastPath)) (checkpoints : Array (Nat × Thunk FastPath)) : EntryFrontier := Id.run do
  let mut pending : Array SearchItem := #[]
  let mut nextOrder := 0
  let mut distinct : Std.HashSet (Nat × List Cursor × List (Nat × Int)) := {}
  for (i, start) in checkpoints do
    if phases[0]!.reprs[i]! != i+1 then continue
    let path := start.get
    let mask := phases[0]!.live[i]!
    let proj := if mask.isZero then [] else path.state.regs.projectMask mask
    let key := (i,path.state.stack,proj)
    let (prior, next) := distinct.containsThenInsert key
    distinct := next
    if prior then continue
    pending := heapPush pending ⟨goalsArr.size, phases[0]!.distance[i]!, nextOrder, i, path, 0, 0, [], true, mask, projectKey proj⟩
    nextOrder := nextOrder + 1
  let mut initial : Std.HashSet (Nat × List (Nat × Int)) := {}
  for (i,path) in origins do
    if phases[0]!.reprs[i]! == 0 then continue
    let mask := phases[0]!.live[i]!
    let proj := if mask.isZero then [] else path.state.regs.projectMask mask
    let key := (i,proj)
    let (prior, next) := initial.containsThenInsert key
    initial := next
    if prior then continue
    pending := heapPush pending ⟨goalsArr.size, phases[0]!.distance[i]!, nextOrder, i, path, 0, 0, [], true, mask, projectKey proj⟩
    nextOrder := nextOrder + 1
  return { pending, nextOrder, seen := Array.mkArray phases[0]!.reprs.size {} }

private inductive EntryProgress
  | fresh
  | paused (phases : Array Phase) (frontier : EntryFrontier) (spent : Nat)
  | done

/-- Build one plan's search. Each call raises its cumulative fuel limit.
Only one worker owns the plan at a time, with a join between tiers. -/
def newEntrySearch (p : Program) (g : Graph) (cg : CallGraph) (goals : List Observation)
    (titles : Array Path) (checkpoints : Array (Nat × Thunk FastPath)) (history : Std.HashSet Cursor) (skip : Bool)
    (accept : Path → Nat → Bool) (phaseCache : PhaseCache := {})
    (cancel : Option PlanPriority := none) (blocks : BigStep.Table p := #[])
    (origins : Array (Nat × FastPath) := entryOrigins p g cg titles) : IO (Nat → IO (Option Path)) := do
  let progress ← IO.mkRef EntryProgress.fresh
  let goalsArr := goals.toArray
  return fun budget => do
    if goals.isEmpty || budget == 0 then return none
    if let some priority := cancel then
      if ← priority.cancelled then return none
    -- Seed lazily in the worker. Move the frontier out before updating its
    -- heap and visited set so that the ref does not retain a second copy.
    let (phases, initial, spent) ← match ← progress.swap .done with
      | .fresh =>
        let phases := resolvePhases g cg goals history phaseCache
        pure (phases, seedEntry goalsArr phases origins checkpoints, 0)
      | .paused phases frontier spent => pure (phases, frontier, spent)
      | .done => return none
    let chunkLimit := if cancel.isSome then 1024 else budget
    match ← searchEntryLoop p blocks g cg phases goalsArr history skip accept cancel chunkLimit initial
        (budget - spent) with
    | .found path =>
      if let some priority := cancel then priority.ownWon.set true
      return some path
    | .exhausted => return none
    | .paused frontier _ =>
      progress.set (.paused phases frontier (max spent budget))
      return none

end Clannad.Solver
