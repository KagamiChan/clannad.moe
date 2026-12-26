import Clannad.SearchState
import Std

namespace Clannad.BigStep
open Solver

/-- The index is the exact source cursor. A guard has two certified
continuations. Inputs and observable effects are ports, never advances. -/
inductive Block (p : Program) : Cursor → Type where
  | port (c : Cursor) : Block p c
  | ret (c : Cursor) (id : Nat) (ok : (p.fetch c).map Instr.op = some .ret) : Block p c
  | sys {c : Cursor} (on : Bool) (ok : (p.fetch c).map Instr.op = some (.syscom on))
      (tail : Block p {c with pc := c.pc+1}) : Block p c
  | call {c : Cursor} (target : Cursor)
      (ok : (p.fetch c).map Instr.op = some (.call target.scene target.pc))
      (body : Block p target) (tail : Block p {c with pc := c.pc+1}) : Block p c
  | check {c : Cursor} (id : Nat) (tail : Block p c) : Block p c
  | hop {c d : Cursor} (count cost : Nat)
      (ok : ∀ s : State, s.cursor = some c →
        replay p s (List.replicate count .advance) = some {s with cursor := some d})
      (tail : Block p d) : Block p c
  | write {c : Cursor} (slot : Slot) (index : Nat) (e : Expr)
      (ok : (p.fetch c).map Instr.op = some (.set slot e))
      (tail : Block p {c with pc := c.pc+1}) : Block p c
  | branch (c : Cursor) (e : Expr) (alt : Nat)
      (ok : (p.fetch c).map Instr.op = some (.test e alt))
      (yes : Block p {c with pc := c.pc+1}) (no : Block p {c with pc := alt}) : Block p c

structure Exit (p : Program) (α : Type) where
  pos : Cursor
  regs : FastStore
  log : α
  steps : Nat
  left : Nat
  enabled : Bool
  frames : List Cursor
  ready : Option {_id : Nat // frames = [] ∧ (p.fetch pos).map Instr.op = some .ret}

/-- Return ports are consumed by their immediate caller only. A cut
inside a helper materializes its pending frame, innermost first. -/
def Exit.resume {p : Program} {α : Type} (out : Exit p α) (gate : α → Nat → Option α) :
    Option {_log : α // out.frames = [] ∧ (p.fetch out.pos).map Instr.op = some .ret} := do
  let port ← out.ready
  return ⟨← gate out.log port.val, port.property⟩

/-- A gate can stop before a graph instruction. Only the VM guard
selects an arm. Narration spans cost physical moves but no graph ticks. -/
@[specialize] def runWith {α : Type} {p : Program}
    (gate : α → Nat → Option α) (observe : α → FastStore → Option Cursor → Expr → α) :
    {c : Cursor} → Block p c → FastStore → α → Nat → Nat → Bool → Exit p α
  | c, _, regs, log, n, 0, on => ⟨c, regs, log, n, 0, on, [], none⟩
  | _, .port c, regs, log, n, k+1, on => ⟨c, regs, log, n, k+1, on, [], none⟩
  | c, .ret _ id ok, regs, log, n, k+1, on =>
    ⟨c, regs, log, n, k+1, on, [], some ⟨id,rfl,ok⟩⟩
  | _, .sys value _ tail, regs, log, n, k+1, _ =>
    runWith gate observe tail regs log (n+1) k value
  | c, .call _ _ body tail, regs, log, n, k+1, on =>
    let out := runWith gate observe body regs log (n+1) k on
    match out.resume gate with
    | some next => runWith gate observe tail out.regs next.val (out.steps+1) (out.left-1) out.enabled
    | none => ⟨out.pos, out.regs, out.log, out.steps, out.left, out.enabled,
        out.frames ++ [{c with pc := c.pc+1}], none⟩
  | c, .check id tail, regs, log, n, k+1, on =>
    match gate log id with
    | none => ⟨c, regs, log, n, k+1, on, [], none⟩
    | some next => runWith gate observe tail regs next n (k+1) on
  | _, .hop m cost _ tail, regs, log, n, k+1, on =>
    runWith gate observe tail regs log (n+m) (k+1-cost) on
  | _, .write r index e _ tail, regs, log, n, k+1, on =>
    let log := observe log regs none e
    runWith gate observe tail (regs.writeHint r index (regs.eval e)) log (n+1) k on
  | _, .branch c e _ _ yes no, regs, log, n, k+1, on =>
    let log := observe log regs (some c) e
    if regs.eval e != 0 then runWith gate observe yes regs log (n+1) k on
    else runWith gate observe no regs log (n+1) k on

/-- Nodes are compiled in postorder. An unresolved back edge
ends this block, so even an untrusted cyclic program builds a finite DAG. -/
abbrev Table (p : Program) := Array (Option ((c : Cursor) × Block p c))

/-- A leaf that immediately returns restores the caller's entire stack. -/
theorem leaf_return {p : Program} {c target : Cursor}
    (call : (p.fetch c).map Instr.op = some (.call target.scene target.pc))
    (ret : (p.fetch target).map Instr.op = some .ret) (s : State) (cur : s.cursor = some c) :
    replay p s (List.replicate 2 .advance) = some {s with cursor := some {c with pc := c.pc+1}} := by
  obtain ⟨i, fetch, op⟩ := Option.map_eq_some.mp call
  obtain ⟨j, fetchRet, opRet⟩ := Option.map_eq_some.mp ret
  simp [List.replicate_succ, replay, transition, cur, fetch, op, execute, fetchRet, opRet]

theorem leaf_write {p : Program} {c target : Cursor} {r : Slot} {e : Expr}
    (call : (p.fetch c).map Instr.op = some (.call target.scene target.pc))
    (write : (p.fetch target).map Instr.op = some (.set r e))
    (ret : (p.fetch {target with pc := target.pc+1}).map Instr.op = some .ret)
    (s : State) (cur : s.cursor = some c) :
    replay p s (List.replicate 3 .advance) = some {s with
      cursor := some {c with pc := c.pc+1}, regs := s.regs.write r (e.eval s.regs)} := by
  obtain ⟨i, fetch, op⟩ := Option.map_eq_some.mp call
  obtain ⟨j, fetchWrite, opWrite⟩ := Option.map_eq_some.mp write
  obtain ⟨l, fetchRet, opRet⟩ := Option.map_eq_some.mp ret
  simp [List.replicate_succ, replay, transition, cur, fetch, op, execute, fetchWrite, opWrite, fetchRet, opRet]

/-- In a fork there are no intermediate search observations. These
leaf shapes have no interrupt port and can use the caller's list store
directly, without constructing a stack frame or converting registers. -/
structure Leaf (p : Program) (c : Cursor) where
  steps : Nat
  apply : State → State
  sound : ∀ s : State, s.cursor = some c →
    replay p s (List.replicate steps .advance) = some (apply s)

def leaf? (p : Program) (c target : Cursor) : Option (Leaf p c) :=
  if call : (p.fetch c).map Instr.op = some (.call target.scene target.pc) then
    let next := some {c with pc := c.pc+1}
    match op : (p.fetch target).map Instr.op with
    | some .ret => some ⟨2, fun s => {s with cursor := next}, leaf_return call op⟩
    | some (.set r e) =>
      if ret : (p.fetch {target with pc := target.pc+1}).map Instr.op = some .ret then
        some ⟨3, fun s => {s with cursor := next, regs := s.regs.write r (e.eval s.regs)},
          leaf_write call op ret⟩
      else none
    | _ => none
  else none

end Clannad.BigStep

namespace Clannad.Solver
open Clannad

structure Node where
  pos : Cursor
  ins : Instr
  next : Nat
  dest : Nat
  deriving Inhabited

/-- A scene directory borrows the graph's existing PC arrays. Its size is
bounded by the graph, even for programs with sparse scene numbers. -/
private abbrev Directory (pcs : Std.HashMap Nat (Array Nat)) :=
  {xs : Array (Array Nat) // ∀ i : Fin xs.size, xs[i] = pcs[i.val]?.getD #[]}

private def directory (pcs : Std.HashMap Nat (Array Nat)) (size : Nat) : Directory pcs :=
  ⟨Array.ofFn (fun i : Fin size => pcs[i.val]?.getD #[]), by intro i; simp⟩

/-- The extra vertex is the end of the source stream, never an implicit return. -/
structure Graph where
  nodes : Array Node
  pcs : Std.HashMap Nat (Array Nat)
  pred : Array (List Nat)
  returns : Array Nat
  slots : SlotTable := default
  private scenes : Directory pcs := directory pcs 0

instance : Inhabited Graph := ⟨{nodes := #[], pcs := {}, pred := #[], returns := #[]}⟩

def Graph.vertex (g : Graph) (c : Cursor) := ((g.pcs[c.scene]?).bind (·[c.pc]?)).getD g.nodes.size

private def Graph.lookup (g : Graph) (c : Cursor) : Nat :=
  let rows := if h : c.scene < g.scenes.val.size then g.scenes.val[c.scene]
    else g.pcs[c.scene]?.getD #[]
  rows[c.pc]?.getD g.nodes.size

@[csimp] theorem Graph.vertex_eq_lookup : Graph.vertex = Graph.lookup := by
  funext g c
  unfold vertex lookup
  split
  · rename_i h
    have eq : g.scenes.val[c.scene] = g.pcs[c.scene]?.getD #[] := g.scenes.property ⟨c.scene,h⟩
    rw [eq]
    cases g.pcs[c.scene]? <;> simp
  · cases g.pcs[c.scene]? <;> simp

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
  return ⟨nodes,pcs,pred,returns,p.sceneTable.slotTable,directory pcs sink⟩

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

/-- Visit the same reads in source order without constructing an intermediate list. -/
@[specialize] def foldReads {α : Type} (visit : α → Slot → α) (acc : α) : Expr → α
  | .lit _ => acc
  | .read slot => visit acc slot
  | .bin _ a b => foldReads visit (foldReads visit acc a) b

theorem foldReads_exact {α : Type} (visit : α → Slot → α) (acc : α) (e : Expr) :
    foldReads visit acc e = (readSlots e).foldl visit acc := by
  induction e generalizing acc <;> simp_all [foldReads, readSlots]

structure Slice where
  distance : Array Nat
  live : Array RegMask
  considers : Array Bool
  deriving Inhabited

/-- Local transfer on the fall-through and destination labels. The third
component is demand sent back to every return port. -/
structure Demand where
  label : Nat
  live : RegMask
  caller : RegMask
  deriving Inhabited, BEq

inductive Effect where
  | ret | stop | jump | call | pass
  | test (inputs : RegMask)
  | set (idx : Nat) (inputs : RegMask)
  | kill (idx : Nat)
  deriving Inhabited

def Effect.compile (table : SlotTable) : Op → Effect
  | .ret => .ret
  | .returnmenu => .stop
  | .jump .. | .go _ => .jump
  | .test e _ => .test (readsMask table e)
  | .call .. => .call
  | .set r e => .set (table.bitIndex r) (readsMask table e)
  | .menu r _ | .nameCheck r .. | .dialog r => .kill (table.bitIndex r)
  | _ => .pass

def Effect.pull (op : Effect) (i sink a b : Nat) (x y caller : RegMask) : Demand :=
  match op with
  | .ret => ⟨sink+1,caller,caller⟩
  | .stop => ⟨sink,RegMask.empty,caller⟩
  | .jump => ⟨b,y,caller⟩
  | .test inputs => if a == b then ⟨a,x,caller⟩ else ⟨i,(x.or y).or inputs,caller⟩
  | .call =>
    let out := if a == sink then caller else caller.or x
    if b == sink+1 then ⟨a,x,out⟩ else ⟨i,x.or y,out⟩
  | .set idx inputs =>
    if x.testBit idx then ⟨i,(x.clearBit idx).or inputs,caller⟩ else ⟨a,x,caller⟩
  | .kill idx => if x.testBit idx then ⟨i,x.clearBit idx,caller⟩ else ⟨a,x,caller⟩
  | .pass => ⟨a,x,caller⟩

/-- Compilation preserves the raw backward equations for arbitrary
representatives, live sets and caller demand, including intermediate
iterations where the two arms may not have stabilized yet. -/
theorem Effect.pull_compile (t : SlotTable) (op : Op) (i sink a b : Nat) (x y c : RegMask) :
    (compile t op).pull i sink a b x y c = match op with
    | .ret => ⟨sink+1,c,c⟩
    | .returnmenu => ⟨sink,RegMask.empty,c⟩
    | .jump .. | .go _ => ⟨b,y,c⟩
    | .test e _ => if a == b then ⟨a,x,c⟩ else ⟨i,(x.or y).or (readsMask t e),c⟩
    | .call .. =>
      let caller := if a == sink then c else c.or x
      if b == sink+1 then ⟨a,x,caller⟩ else ⟨i,x.or y,caller⟩
    | .set r e =>
      let k := t.bitIndex r
      if x.testBit k then ⟨i,(x.clearBit k).or (readsMask t e),c⟩ else ⟨a,x,c⟩
    | .menu r _ | .nameCheck r .. | .dialog r =>
      let k := t.bitIndex r
      if x.testBit k then ⟨i,x.clearBit k,c⟩ else ⟨a,x,c⟩
    | _ => ⟨a,x,c⟩ := by
  cases op <;> rfl

private structure Transfer where
  next : Nat
  dest : Nat
  effect : Effect
  deriving Inhabited

private def transfers (g : Graph) : Array Transfer :=
  g.nodes.map fun n =>
    ⟨min n.next g.nodes.size, min n.dest g.nodes.size, Effect.compile g.slots n.ins.op⟩

/-- Evaluate one node's backward demand transfer. At `i == target`, this matches
the original `slice` base case (`rep := i; mask := after`): multi-stage callers
(`prepareCheckedCached`/`populateSliceCache`) already fold the next stage's
`sl.live[prev]!`—including any `.test` guard at `target`—into `after`. -/
@[noinline] private def pullAt (ts : Array Transfer) (reps : Array Nat) (live : Array RegMask)
    (i target : Nat) (after caller : RegMask) : Demand :=
  if i == target then ⟨i,after,caller⟩ else
  let t := ts[i]!
  t.effect.pull i ts.size reps[t.next]! reps[t.dest]! live[t.next]! live[t.dest]! caller

/-- Backwards liveness and control dependence. Transparent instructions inherit their
successor's representative. Branches with identical continuations need no guard.
Returns propagate the liveness of callers, including nested calls. -/
private def sliceWith (ts : Array Transfer) (g : Graph) (ret : Array Nat) (target : Nat) (after : RegMask := RegMask.empty) : Slice := Id.run do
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
    let ⟨rep,mask,nextCaller⟩ := pullAt ts reps live i target after callerMask
    if nextCaller != callerMask then
      callerMask := nextCaller
      for k in g.returns do
        unless queued[k]! do
          queued := queued.set! k true
          queue := queue.push k
    if rep != reps[i]! || mask != live[i]! then
      reps := reps.set! i rep
      live := live.set! i mask
      for prev in g.pred[i]! do
        unless queued[prev]! do
          queued := queued.set! prev true
          queue := queue.push prev
    relevant := relevant.set! i (rep == i)
  return ⟨dist,live,relevant⟩

def slice (g : Graph) (ret : Array Nat) (target : Nat) (after : RegMask := RegMask.empty) : Slice :=
  sliceWith (transfers g) g ret target after

/-- Run lengths are storage only. The checker replays the original actions. -/
abbrev Moves := List (Action × Nat)

def actionCount (xs : Moves) : Nat := xs.foldl (fun n run => n + run.2) 0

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
  if count == 0 then return (path,id)
  return (⟨{path.state with cursor := some pos},push path.moves .advance count⟩,id)

private structure Key where
  pos : Nat
  stack : List Cursor
  values : List (Nat × Int)
  stage : Nat
  root : Nat
  visits : List (Cursor × Nat)
  deriving BEq, Hashable, Inhabited

namespace SeedIndex

private abbrev Row := Nat × Int
private def before (a b : Row) := decide (a.1 ≤ b.1)
private theorem transRow (a b c : Row) : before a b → before b c → before a c := by
  simp [before]; omega
private theorem totalRow (a b : Row) : before a b || before b a := by
  simp [before]; omega

private theorem splitRow (x : Row) (xs : List Row) :
    (x :: xs).mergeSort before = (xs.mergeSort before).filter (fun y => !before x y) ++
      x :: (xs.mergeSort before).filter (before x) := by
  obtain ⟨l,r,h,e,hl⟩ := List.mergeSort_cons transRow totalRow x xs
  have hr := List.sorted_mergeSort transRow totalRow (x :: xs)
  simp only [h, List.pairwise_append, List.pairwise_cons] at hr
  have l0 : l.filter (before x) = [] := List.filter_eq_nil_iff.mpr (by simpa using hl)
  have r0 : r.filter (fun y => !before x y) = [] := List.filter_eq_nil_iff.mpr (by simpa using hr.2.1.1)
  simp [h,e,List.filter_append,List.filter_eq_self.mpr hl,List.filter_eq_self.mpr hr.2.1.1,l0,r0]

private theorem project_sorted (xs : List (Nat × Int)) (keep : Nat × Int → Bool) :
    (xs.mergeSort before).filter keep = (xs.filter keep).mergeSort before := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : keep x
    · obtain ⟨l,r,h,e,_⟩ := List.mergeSort_cons transRow totalRow x xs
      simp [h, List.filter_append, hx, ← ih, e]
    · simp [splitRow, List.filter_append, hx, ← ih, List.filter_filter, Bool.and_comm]

/-- Preserve even shadowed rows in their original relative order. -/
def compile (regs : Store) : List (Nat × Int) :=
  (regs.map fun (r,v) => (slotCode r,v)).mergeSort before

/-- The index cannot be reused with a different checkpoint store. -/
abbrev Rows (regs : Store) := {xs : List (Nat × Int) // xs = compile regs}

def project (table : SlotTable) (xs : List (Nat × Int)) (mask : RegMask) :=
  xs.filter fun row => mask.testBit (table.bitIndexOfCode row.1)

theorem project_compile (table : SlotTable) (regs : Store) (mask : RegMask) :
    project table (compile regs) mask =
      (regs.filterMap fun (r,v) =>
        if mask.testBit (table.bitIndex r) then some (slotCode r,v) else none).mergeSort (·.1 ≤ ·.1) := by
  unfold project compile
  rw [project_sorted]
  apply congrArg (fun xs : List Row => xs.mergeSort before)
  induction regs with
  | nil => rfl
  | cons row _ ih =>
    have bit : table.bitIndexOfCode (slotCode row.1) = table.bitIndex row.1 :=
      SlotTable.bitIndexOfCode_eq table row.1
    simp only [List.map_cons, List.filter_cons, bit, ih, List.filterMap_cons]; split <;> rfl

end SeedIndex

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

def goalReads (table : SlotTable) (goal : Observation) : RegMask :=
  let mask := fun (pred : Option (Expr × Bool)) => (pred.map (fun (e,_) => readsMask table e)).getD RegMask.empty
  (mask goal.branch).or (mask goal.scope)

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
    let needed := goalReads table goal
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
  let ts := transfers g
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
        let needed := goalReads table goal
        let key := (i, after.or needed)
        unless cache.contains key do
          missing := missing.insert key
    if !missing.isEmpty then
      let jobs ← missing.toArray.mapM fun key => do
        let job ← IO.asTask (IO.lazyPure fun _ => sliceWith ts g ret key.1 key.2)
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
          let needed := goalReads table goal
          let sl := cache[(i, after.or needed)]!
          let prev := g.vertex goals[goals.size - 2 - stage]!.cursor
          nextActive := nextActive.push (goals, sl.live[prev]!)
    active := nextActive
    stage := stage + 1
  return cache

def prepare (g : Graph) (ret : Array Nat) (goals : Array Observation) : Array Slice :=
  (prepareChecked g ret goals).1

private structure SearchNode where
  path : FastPath
  stage : Nat
  cut : Nat
  initial : Bool
  visits : List (Cursor × Nat)
  written : RegMask
  deriving Inhabited

@[noinline] private def pushEntries (p : Program) (g : Graph) (sl : Slice)
    (path : FastPath) (collect : Bool)
    (pending : List SearchNode) : List SearchNode × RegMask := Id.run do
  let mut acc := pending
  let mut guards := RegMask.empty
  for i in [:p.entries.size] do
    let id := g.vertex ⟨p.entries[i]!.scene, 0⟩
    if sl.distance[id]! > g.nodes.size then continue
    -- Include failed guards too, but only for entries that can reach the goal.
    if collect then guards := guards.or (readsMask g.slots p.entries[i]!.guard)
    if let some state := path.state.enter p i then
      let next : FastPath := ⟨state, push path.moves (.enter i)⟩
      acc := ⟨next, 0, 0, false, [], RegMask.empty⟩ :: acc
  return (acc, guards)

@[inline] private def stepSearchChild (p : Program) (g : Graph) (ret : Array Nat)
    (sl : Slice) (n : Node) (goal : Observation) (historySites : Std.HashSet Cursor)
    (stage cut : Nat) (visits : List (Cursor × Nat))
    (written : RegMask) (ranked : Bool) (path : FastPath) (a : Action) : Option (Nat × SearchNode) := do
  let hit := path.state.matches goal a
  let state ← path.state.execute p n.pos n.ins.op a
  let next : FastPath := ⟨state, push path.moves a⟩
  let rank := if !ranked || hit then 0 else ((state.cursor.map (fun c =>
    closer g sl ret (min (g.vertex c) g.nodes.size) state.stack)).getD (g.nodes.size + 1)) + 1
  let cut' := if hit && stage == 0 then actionCount path.moves else cut
  let visits' := match a with
    | .choose i => if historySites.contains n.pos then
        (n.pos, i) :: visits.filter (·.1 != n.pos) else visits
    | _ => visits
  return (rank, ⟨next, (if hit then stage + 1 else stage), cut', false, visits', written⟩)

@[noinline] private def expandSearchBranch (p : Program) (g : Graph) (ret : Array Nat)
    (sl : Slice) (n : Node) (goal : Observation) (historySites : Std.HashSet Cursor)
    (stage cut : Nat) (visits : List (Cursor × Nat))
    (written : RegMask) (path : FastPath) (actions : List Action) (pending : List SearchNode) : List SearchNode :=
  let children := actions.filterMap (stepSearchChild p g ret sl n goal historySites stage cut visits written true path)
  (children.mergeSort (·.1 ≤ ·.1)).map (·.2) ++ pending

private def recordAccess (table : SlotTable) (op : Op) (acc : RegMask × RegMask) : RegMask × RegMask :=
  let footprint := match op with
    | .test e _ | .set _ e => acc.1.or (readsMask table e)
    | _ => acc.1
  match op.destination with
  | some dst => if dst.bank == .g then
      let bit := table.bitIndex dst
      (footprint.setBit bit, acc.2.setBit bit)
    else (footprint, acc.2)
  | none => (footprint, acc.2)

-- Keep the graph, distance tables and goal borrowed during block execution.
@[noinline] private def sliceGate (g : Graph) (sl : Slice) (ret : Array Nat) (goal : Cursor)
    (collect : Bool) (acc : (RegMask × RegMask) × List Cursor) (i : Nat) :
    Option ((RegMask × RegMask) × List Cursor) := do
  let node := g.nodes[i]!
  guard (node.pos != goal && (sl.distance[i]! ≤ g.nodes.size ||
    closer g sl ret i acc.2 ≤ g.nodes.size))
  if !collect && !(node.ins.op matches .call .. | .ret) then return acc
  let stack := match node.ins.op with
    | .call .. => {node.pos with pc := node.pos.pc+1} :: acc.2
    | .ret => acc.2.tail
    | _ => acc.2
  return (if collect then recordAccess g.slots node.ins.op acc.1 else acc.1, stack)

-- One DFS order and budget for both modes. With a checker we stop at the
-- first accepted prefix. Without one we collect all suffixes and their
-- read/write footprint for later grafting onto equivalent title states.
private def traverseSlices (p : Program) (g : Graph) (ret : Array Nat) (goals : Array Observation)
    (slices : Array Slice) (starts : Array Path) (budget : Nat)
    (accept : Option (Path → Path → Nat → Bool)) (historySites : Std.HashSet Cursor)
    (forbiddenMenus : List Cursor) (blocks : BigStep.Table p) : SearchReport × SuffixSearchReport := Id.run do
  let goalCount := goals.size
  let mut rejected := Array.mkArray starts.size false
  if slices.size != goalCount then
    return ({result := .exhausted, exhausted := 0, rejected, missingGoal := true, goalCount},
      {missingGoal := true, goalCount})
  let mut pending : List SearchNode := []
  let mut nextRoot := 0
  let mut seen : Std.HashSet Key := {}
  let mut completions : Array SuffixCompletion := #[]
  let mut footprint := RegMask.empty
  if accept.isNone then
    for goal in goals do footprint := footprint.or (goalReads g.slots goal)
  let mut expanded := 0
  let mut popped := 0
  let mut rejections := 0
  let mut furthest := 0
  let mut result := Result.exhausted
  -- DFS drains a root before starting the next, so the root index is
  -- constant across the entire pending stack.
  while !pending.isEmpty || nextRoot < starts.size do
    if pending.isEmpty then
      pending := [⟨FastPath.ofPath starts[nextRoot]! g.slots, 0, 0, true, [], RegMask.empty⟩]
      nextRoot := nextRoot + 1
    let root := nextRoot - 1
    let ⟨path, stage, cut, initial, visits, written⟩ := pending.head!
    popped := popped + 1
    if popped > (budget + 1) * 64 then break
    pending := pending.tail!
    furthest := max furthest stage
    if stage == goalCount then
      if let some check := accept then
        let candidate := path.toPath
        if check starts[root]! candidate cut then
          result := .found candidate cut
          break
        rejections := rejections + 1
        rejected := rejected.set! root true
      else
        completions := completions.push ⟨path.moves, cut, path.state.toState, written⟩
      continue
    if path.state.cursor.isNone then
      if initial then
        let (next, guards) := pushEntries p g slices[stage]! path accept.isNone pending
        pending := next
        footprint := footprint.or guards
      continue
    let some (path, id) := path.skipCues g | continue
    let sl := slices[stage]!
    if closer g sl ret id path.state.stack ≥ g.nodes.size + 1 then continue
    let n := g.nodes[id]!
    let goal := goals[stage]!
    -- A block runs in DFS order. Stop before any goal, unreachable
    -- successor or keyed jump, charging exactly one pop per graph node.
    let mut path := path
    let atGoal := n.pos == goal.cursor
    if let some ⟨_, block⟩ := (if atGoal then none else blocks[id]?.join) then
      let gate := sliceGate g sl ret goal.cursor accept.isNone
      let left := (budget + 1) * 64 + 1 - popped
      let ⟨⟨_,stack,regs,on,names⟩,moves⟩ := path
      let out := BigStep.runWith gate (fun acc _ _ _ => acc) block regs
        ((footprint,written),stack) 0 left on
      let state : FastState := ⟨some out.pos, out.frames ++ stack, out.regs, out.enabled, names⟩
      path := ⟨state, push moves .advance out.steps⟩
      if out.steps != 0 then
        popped := popped + (left - out.left) - 1
        footprint := out.log.1.1
        pending := ⟨path,stage,cut,false,visits,out.log.1.2⟩ :: pending
        continue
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
      let key := Key.mk id path.state.stack (path.state.regs.projectMask sl.live[id]!) stage root visits
      let (visited, next) := seen.containsThenInsert key
      seen := next
      if visited then continue
      expanded := expanded + 1
      if expanded > budget then break
    let mut written := written
    if accept.isNone then
      -- Every untouched global is constant across the entire search tree, so
      -- it cannot distinguish two visited keys at the same node and stage.
      -- Count writes too, including clears that leave no row in the result.
      (footprint, written) := recordAccess g.slots n.ins.op (footprint, written)
    match actions with
    | [a] =>
      -- Avoid retaining the parent register table or computing an unused rank.
      if let some (_, next) := stepSearchChild p g ret sl n goal historySites stage cut visits written false path a then
        pending := next :: pending
    | _ =>
      pending := expandSearchBranch p g ret sl n goal historySites stage cut visits written path actions pending
  let hitPoppedLimit := decide (popped > (budget + 1) * 64)
  let hitExpandedLimit := decide (expanded > budget)
  let limited := hitPoppedLimit || hitExpandedLimit
  if limited then result := .limit expanded furthest
  let root := if result matches .exhausted then starts.size else nextRoot - 1
  return ({result, exhausted := root, rejected, budgetRoot := if limited then some root else none,
           hitPoppedLimit, hitExpandedLimit, goalCount, furthest, expanded, checkerRejections := rejections},
          {footprint, completions, popped, exhausted := !limited, hitPoppedLimit, hitExpandedLimit,
           goalCount, furthest, expanded})

/-- Search prioritizes reachable prefixes closest to the first goal. A rejected
candidate does not finish the search. Only the caller's checker admits evidence.
All initial roots share one budget; roots are consumed in order. -/
def searchSlices (p : Program) (g : Graph) (ret : Array Nat) (goals : Array Observation)
    (slices : Array Slice) (starts : Array Path) (budget : Nat)
    (accept : Path → Path → Nat → Bool := fun _ _ _ => true)
    (historySites : Std.HashSet Cursor := {}) (forbiddenMenus : List Cursor := []) (blocks : BigStep.Table p := #[]) : SearchReport :=
  (traverseSlices p g ret goals slices starts budget (some accept) historySites forbiddenMenus blocks).1

/-- State-only forward suffix collector for a single canonical title root
`{state := titleState, moves := []}`. Collects every completion reaching
`stage == goals.size` within `budget` without invoking a prefix-dependent
checker, so callers can cache and graft completions across all prefixes sharing
`titleState`. -/
def collectTitleSuffixes (p : Program) (g : Graph) (ret : Array Nat) (goals : Array Observation)
    (slices : Array Slice) (titleState : State) (budget : Nat)
    (historySites : Std.HashSet Cursor := {}) (forbiddenMenus : List Cursor := []) (blocks : BigStep.Table p := #[]) : SuffixSearchReport :=
  (traverseSlices p g ret goals slices #[{state := titleState}] budget none historySites forbiddenMenus blocks).2

/-- Index a BFS visit by control location before forcing the register
snapshot. Colliding visits still require full ordered-state equality. -/
def controlBucket (root : Nat) (pos : Option Cursor) (stack : List Cursor) : UInt64 :=
  mixHash (hash root) (mixHash (hash pos) (hash stack))

theorem controlBucket_exact (root : Nat) (s : FastState) (t : State) (h : s.eqState t) :
    controlBucket root s.cursor s.stack = controlBucket root t.cursor t.stack := by
  simp [FastState.eqState] at h
  rw [h.1.1.1.1,h.1.1.1.2]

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
    let h := controlBucket root s.cursor s.stack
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
@[specialize] def predecessorSeeds {α : Type} (g : Graph) (ret : Array Nat) (sl : Slice) (goal : Observation)
    (pool : Std.HashMap Cursor (Array α)) (titles : Array Path) (pathOf : α → Path)
    (eligible : α → Bool := fun _ => true)
    (rows : (a : α) → SeedIndex.Rows (pathOf a).state.regs := fun _ => ⟨_,rfl⟩) : Array Path := Id.run do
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
      if points.size > 1 then
        let key := (path.state.stack,SeedIndex.project g.slots (rows point).val sl.live[i]!)
        let (visited, next) := variants.containsThenInsert key
        variants := next
        if visited then
          later := later.push path
          continue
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
    -- A partial replay may cut between the call and the return.
    if let .call scene pc := ins.op then
      if let some leaf := BigStep.leaf? p pos ⟨scene,pc⟩ then
        if leaf.steps ≤ left then
          path := ⟨leaf.apply path.state, push path.moves .advance leaf.steps⟩
          left := left - leaf.steps
          continue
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
