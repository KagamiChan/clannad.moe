import Clannad.Solver

namespace Clannad.Solver

/-- Contexts pair an instruction vertex with its actual return addresses.
The depth bound limits discovery when the script contains recursive calls. -/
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
  let mut i := 0
  while i < keys.size do
    let (id,stack) := keys[i]!
    let mut edges := []
    if let some n := g.nodes[id]? then
      let next := match n.ins.op with
        | .test .. => [(n.next,stack),(n.dest,stack)]
        | .go .. | .jump .. => [(n.dest,stack)]
        | .call .. => if stack.length < 32 then [(n.dest,n.next::stack)] else []
        | .ret => stack.head?.toList.map (·,stack.tail)
        | .returnmenu => []
        | _ => [(n.next,stack)]
      for key in next do
        if let some j := ids[key]? then edges := j::edges
        else
          edges := keys.size::edges
          ids := ids.insert key keys.size
          keys := keys.push key
    succ := succ.push edges.reverse
    i := i+1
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
  live : Array Nat
  distance : Array Nat
  deriving Inhabited

structure PhaseKey where
  goals : List (Cursor × Nat)
  history : List Cursor
  deriving BEq, Hashable

structure PhaseCache where
  entries : Std.HashMap PhaseKey Phase := {}
  deriving Inhabited

private def phaseGoal (goal : Observation) : Cursor × Nat :=
  let mask := (goal.scope.toList ++ goal.branch.toList).foldl (fun bits (e,_) => bits ||| reads e) 0
  (goal.cursor, mask)

private def historyKey (history : Std.HashSet Cursor) : List Cursor :=
  if history.isEmpty then []
  else history.toList.mergeSort fun a b =>
    a.scene < b.scene || (a.scene == b.scene && a.pc ≤ b.pc)

/-- Backward data and control dependence for one required observation.
A nonzero representative denotes a forward continuation to a goal. -/
private def phase (g : Graph) (cg : CallGraph) (goal : Observation) (later : Option Phase)
    (history : Std.HashSet Cursor) : Phase := Id.run do
  let mut reps := Array.mkArray cg.keys.size 0
  let mut live := Array.mkArray cg.keys.size 0
  let mut distance := Array.mkArray cg.keys.size cg.keys.size
  -- The second backward sweep admits a continuation across a retry edge.
  for _ in [:2] do
    for i in cg.postorder do
      let some n := g.nodes[cg.keys[i]!.1]? | continue
      let edges := cg.succ[i]!
      let first := edges.head?.map (reps[·]!) |>.getD 0
      let mut label := first
      let mut mask := edges.foldl (fun bits j => bits ||| live[j]!) 0
      let hit := n.pos == goal.cursor && later.all (fun next => edges.any (next.reprs[·]! != 0))
      if hit then
        label := i+1
        if let some next := later then
          mask := edges.foldl (fun bits j => bits ||| next.live[j]!) mask
      if let .test e _ := n.ins.op then
        if edges.any (fun j => reps[j]! != first) then
          label := i+1
          mask := mask ||| reads e
      if label == 0 then continue
      if let some slot := n.ins.op.destination then
        if mask &&& bit slot != 0 then
          label := i+1
          mask := mask ^^^ bit slot
          if let .set _ e := n.ins.op then mask := mask ||| reads e
      if hit then
        for (e,_) in goal.scope.toList ++ goal.branch.toList do mask := mask ||| reads e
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
  let hkey := historyKey history
  let mut entries := cache.entries
  let mut suffix : List (Cursor × Nat) := []
  let mut later : Option Phase := none
  for goal in goals.reverse do
    suffix := phaseGoal goal :: suffix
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
  let mut maxLen := 0
  let mut prepared : Array (Array (Observation × (Cursor × Nat)) × List Cursor × Std.HashSet Cursor) := #[]
  for (goals, history) in requests do
    if goals.isEmpty then continue
    maxLen := max maxLen goals.length
    let rev := goals.reverse.toArray.map fun goal => (goal, phaseGoal goal)
    prepared := prepared.push (rev, historyKey history, history)
  let mut entries := cache.entries
  for len in [1:maxLen+1] do
    let mut wave : Array (PhaseKey × Observation × Option Phase × Std.HashSet Cursor) := #[]
    let mut queued : Std.HashSet PhaseKey := {}
    for (rev, hkey, history) in prepared do
      if rev.size < len then continue
      let mut suffix : List (Cursor × Nat) := []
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
  let hkey := historyKey history
  let mut layers := []
  let mut suffix : List (Cursor × Nat) := []
  for goal in goals.reverse do
    suffix := phaseGoal goal :: suffix
    let key : PhaseKey := ⟨suffix, hkey⟩
    let layer := match cache.entries[key]? with
      | some cached => cached
      | none => phase g cg goal layers.head? history
    layers := layer :: layers
  return layers.toArray

private structure SearchItem where
  remaining : Nat
  dist : Nat
  order : Nat
  node : Nat
  path : FastPath
  stage : Nat
  cut : Nat
  visits : List (Cursor × Nat)
  deriving Inhabited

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

/-- Find a legal single-entry continuation through an ordered declaration.
Each candidate is submitted to the original certificate checker. -/
def searchEntry (p : Program) (g : Graph) (cg : CallGraph) (goals : List Observation)
    (titles checkpoints : Array Path) (history : Std.HashSet Cursor) (skip : Bool)
    (accept : Path → Nat → Bool) (budget := 250000) (phaseCache : PhaseCache := {}) :
    Option Path := Id.run do
  if goals.isEmpty then return none
  let phases := resolvePhases g cg goals history phaseCache
  let goals := goals.toArray
  let mut pending : Array SearchItem := #[]
  let mut nextOrder := 0
  let mut distinct : Std.HashSet (Nat × List (Nat × Int)) := {}
  for start in checkpoints do
    let some pos := start.state.cursor | continue
    let id := g.vertex pos
    let some i := cg.ids[(id,start.state.stack.map g.vertex)]? | continue
    if phases[0]!.reprs[i]! != i+1 then continue
    let path := FastPath.ofPath start
    let key := (i,path.state.regs.project phases[0]!.live[i]!)
    if distinct.contains key then continue
    distinct := distinct.insert key
    pending := heapPush pending ⟨goals.size, phases[0]!.distance[i]!, nextOrder, i, path, 0, 0, []⟩
    nextOrder := nextOrder + 1
  let mut initial : Std.HashSet (Nat × List (Nat × Int)) := {}
  for title in titles do
    for j in [:cg.entries.size] do
      let i := cg.entries[j]!
      if phases[0]!.reprs[i]! == 0 then continue
      let some start := title.step p (.enter j) | continue
      let path := FastPath.ofPath start
      let key := (i,path.state.regs.project phases[0]!.live[i]!)
      if initial.contains key then continue
      initial := initial.insert key
      pending := heapPush pending ⟨goals.size, phases[0]!.distance[i]!, nextOrder, i, path, 0, 0, []⟩
      nextOrder := nextOrder + 1
  let mut seen : Std.HashSet (Nat × Nat × List (Nat × Int) × List (Cursor × Nat)) := {}
  let mut fuel := budget
  let mut current : Option SearchItem := none
  while fuel > 0 do
    let item ← match current with
      | some it =>
        current := none
        pure it
      | none =>
        let cur := pending
        pending := #[]
        let some (it, rest) := heapPop? cur | break
        pending := rest
        pure it
    let i := item.node
    let path := item.path
    let stage := item.stage
    let cut := item.cut
    let visits := item.visits
    let sl := phases[stage]!
    if sl.reprs[i]! == 0 then continue
    let some (path,id) := path.skipCues g | continue
    if cg.keys[i]!.1 != id then continue
    fuel := fuel-1
    let n := g.nodes[id]!
    let goal := goals[stage]!
    let relevant := sl.reprs[i]! == i+1
    let track := history.contains n.pos
    if skip && track then continue
    let actions := match n.ins.op with
      | .menu _ opts => if relevant then (List.range opts.size).map Action.choose else [.choose 0]
      | .dialog _ => if relevant then [.answer false,.answer true] else [.answer false]
      | _ => [.advance]
    if actions.length > 1 || (n.ins.op matches .test ..) then
      let key := (i,stage,path.state.regs.project sl.live[i]!,visits)
      if seen.contains key then continue
      seen := seen.insert key
    let edges := cg.succ[i]!
    let singleAction := actions.length == 1
    for a in actions do
      let hit := path.state.matches goal a
      let some state := path.state.execute p n.pos n.ins.op a | continue
      let next : FastPath := ⟨state,push path.moves a⟩
      let cut := if hit && stage == 0 then path.moves.foldl (fun k x => k+x.2) 0 else cut
      if hit && stage+1 == goals.size then
        if accept next.toPath cut then return some next.toPath
        continue
      let branch := match n.ins.op with
        | .test e _ => if path.state.regs.eval e != 0 then 0 else 1
        | _ => 0
      let some j := edges[branch]? | continue
      let nextStage := if hit then stage+1 else stage
      let nextSl := phases[nextStage]!
      if nextSl.reprs[j]! == 0 then continue
      let visits := match a with
        | .choose k => if track then (n.pos,k)::visits.filter (·.1 != n.pos) else visits
        | _ => visits
      let child : SearchItem := ⟨goals.size - nextStage, nextSl.distance[j]!, nextOrder, j, next, nextStage, cut, visits⟩
      nextOrder := nextOrder + 1
      if singleAction && (pending.isEmpty || child.lt pending[0]!) then
        current := some child
      else
        pending := heapPush pending child
  return none

end Clannad.Solver
