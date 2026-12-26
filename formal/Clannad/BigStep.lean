import Clannad.Solver

namespace Clannad.BigStep
open Solver

@[inline] def run {α : Type} {p : Program}
    (observe : α → FastStore → Option Cursor → Expr → α)
    {c : Cursor} (block : Block p c) (r : FastStore) (log : α) (n left : Nat) (enabled := true) :=
  runWith (fun x _ => some x) observe block r log n left enabled

private theorem extend {p : Program} {a b t : State} {n k : Nat}
    (pre : replay p a (List.replicate n .advance) = some b)
    (post : replay p b (List.replicate k .advance) = some t) :
    replay p a (List.replicate (n+k) .advance) = some t := by
  rw [← List.append_replicate_replicate, replay_append, pre, Option.some_bind, post]

theorem run_append {p : Program} {c : Cursor} (block : Block p c)
    {α : Type} (gate : α → Nat → Option α) (observe : α → FastStore → Option Cursor → Expr → α) (log : α) (left : Nat) (s : State)
    (cur : s.cursor = some c) (r : FastStore) (rel : r.Models s.regs) {a : State} {n : Nat}
    (pre : replay p a (List.replicate n .advance) = some s) :
    let out := runWith gate observe block r log n left s.syscomEnabled
    ∃ regs, out.regs.Models regs ∧ replay p a (List.replicate out.steps .advance) =
      some {s with cursor := some out.pos, regs, stack := out.frames ++ s.stack, syscomEnabled := out.enabled} := by
  induction block generalizing log left s r n <;> cases left <;>
    try exact ⟨s.regs, rel, by simpa [runWith, ← cur] using pre⟩
  case sys.succ c on ok tail ih k =>
    apply ih log k {s with cursor := some {c with pc := c.pc+1}, syscomEnabled := on} rfl r rel
    obtain ⟨i, fetch, op⟩ := Option.map_eq_some.mp ok
    simp [List.replicate_succ', replay_append, pre, replay, transition, cur, fetch, op, execute]
  case call.succ c target ok body tail enter resume k =>
    let frame := {c with pc := c.pc+1}
    let init := {s with cursor := some target, stack := frame :: s.stack}
    have step : replay p a (List.replicate (n+1) .advance) = some init := by
      obtain ⟨i, fetch, op⟩ := Option.map_eq_some.mp ok
      simp [List.replicate_succ', replay_append, pre, replay, transition, cur, fetch, op, execute, init, frame]
    obtain ⟨regs, model, ran⟩ := enter log k init rfl r rel step
    let out := runWith gate observe body r log (n+1) k s.syscomEnabled
    simp only [runWith] <;> split
    · rename_i next _
      apply resume next.val (out.left-1)
        {s with cursor := some frame, regs, syscomEnabled := out.enabled} rfl out.regs model
      obtain ⟨i, fetch, op⟩ := Option.map_eq_some.mp next.property.2
      simp only [init] at ran
      simp [List.replicate_succ', replay_append, ran, replay, transition, fetch, op, execute,
        next.property.1, out]
    · exact ⟨regs, model, by simpa [init, frame] using ran⟩
  case check.succ c id tail ih k =>
    simp only [runWith]
    split <;> first | exact ih _ (k+1) s cur r rel pre | exact ⟨s.regs, rel, by simpa [← cur] using pre⟩
  case hop.succ src d count cost ok tail ih k =>
    exact ih log (k+1-cost) {s with cursor := some d} rfl r rel (extend pre (ok s cur))
  case write.succ c slot index e ok tail ih k =>
    simp only [runWith, FastStore.writeHint_eq]
    apply ih (observe log r none e) k {s with cursor := some {c with pc := c.pc+1}, regs := s.regs.write slot (r.eval e)} rfl _ (rel.write slot _)
    rw [List.replicate_succ', replay_append, pre]
    obtain ⟨ins, fetch, op⟩ := Option.map_eq_some.mp ok
    simp [replay, transition, cur, fetch, op, execute, rel.eval]
  case branch.succ c e alt ok yes no iy ino k =>
    obtain ⟨ins, fetch, op⟩ := Option.map_eq_some.mp ok
    simp only [runWith]
    split <;> rename_i h <;> simp [rel.eval] at h
    · apply iy (observe log r (some c) e) k {s with cursor := some {c with pc := c.pc+1}} rfl r rel
      simp [List.replicate_succ', replay_append, pre, replay, transition, cur, fetch, op, execute, h]
    · apply ino (observe log r (some c) e) k {s with cursor := some {c with pc := alt}} rfl r rel
      simp [List.replicate_succ', replay_append, pre, replay, transition, cur, fetch, op, execute, h]

/-- From matching dense or sparse search registers and VM state, the returned count
of ordinary advances replays to the same exit with the same register reads.
This also holds for an arbitrary observer and a partial block traversal. -/
theorem run_sound {p : Program} {c : Cursor} (block : Block p c)
    {α : Type} (observe : α → FastStore → Option Cursor → Expr → α) (log : α) (left : Nat)
    {s : State} (cur : s.cursor = some c) {r : FastStore} (rel : r.Models s.regs) :
    let out := run observe block r log 0 left s.syscomEnabled
    ∃ regs, out.regs.Models regs ∧ replay p s (List.replicate out.steps .advance) =
      some {s with cursor := some out.pos, regs, stack := out.frames ++ s.stack, syscomEnabled := out.enabled} :=
  run_append block (fun x _ => some x) observe log left s cur r rel (a := s) (n := 0) rfl

private def link (p : Program) (g : Graph) (table : Table p) (c : Cursor) : Block p c :=
  match table[g.vertex c]?.join with
  | none => .port c
  | some ⟨d, tail⟩ =>
    if h : d = c then h ▸ tail
    else
      let gap := d.pc - c.pc
      if ok : {c with pc := c.pc + gap} = d ∧ gap ≤ p.narrationRoom c then
        .hop gap 0 (by
          intro s cur
          simpa only [State.afterNarrations, ok.1] using replay_narrations cur ok.2) tail
      else .port c

/-- Check the graph instruction against the program at its actual PC.
A stale guard, destination or write cannot enter the automaton. -/
def checked (p : Program) (g : Graph) (table : Table p) (c : Cursor) (op : Op) :
    Option (Block p c) :=
  if ok : (p.fetch c).map Instr.op = some op then
    let next := {c with pc := c.pc+1}
    let atPC := link p g table
    match op with
    | .call scene pc => some (.call ⟨scene,pc⟩ ok (atPC ⟨scene,pc⟩) (atPC next))
    | .syscom on => some (.sys on ok (atPC next))
    | .ret => some (.ret c (g.vertex c) ok)
    | .set r e => some (.write r (g.slots.bitIndex r) e ok (atPC next))
    | .test e alt => some (.branch c e alt ok (atPC next) (atPC {c with pc := alt}))
    | .go pc => some (.hop 1 1 (by
        obtain ⟨i, fetch, eq⟩ := Option.map_eq_some.mp ok
        intro s cur
        simp [replay, transition, cur, fetch, eq, execute]) (atPC {c with pc}))
    | .jump scene pc => some (.hop 1 1 (by
        obtain ⟨i, fetch, eq⟩ := Option.map_eq_some.mp ok
        intro s cur
        simp [replay, transition, cur, fetch, eq, execute]) (atPC ⟨scene,pc⟩))
    | _ => none
  else none

/-- Postorder shares both arms, nested helpers and caller continuations.
Unresolved back edges end the current block, even on recursive input. -/
private def postorder (g : Graph) : Array Nat := Id.run do
  let mut order := #[]
  let mut seen := Array.mkArray g.nodes.size false
  for start in [:g.nodes.size] do
    if seen[start]! then continue
    let mut todo := [(start,false)]
    while !todo.isEmpty do
      let (i,done_) := todo.head!
      todo := todo.tail!
      if done_ then order := order.push i
      else if i < g.nodes.size && !seen[i]! then
        seen := seen.set! i true
        let n := g.nodes[i]!
        todo := (i,true)::todo
        match n.ins.op with
        | .test .. | .call .. => todo := (n.dest,false)::(n.next,false)::todo
        | .go .. | .jump .. => todo := (n.dest,false)::todo
        | .set .. | .syscom .. => todo := (n.next,false)::todo
        | _ => pure ()
  return order

def compile (p : Program) (g : Graph) (barrier : Node → Bool) (gated := false) : Table p := Id.run do
  let mut table : Table p := Array.mkArray g.nodes.size none
  for i in postorder g do
    let n := g.nodes[i]!
    if barrier n then continue
    if let some block := checked p g table n.pos n.ins.op then
      table := table.set! i (some ⟨n.pos, if gated && n.ins.op != .ret then .check i block else block⟩)
  -- Outer returns may enter the title. Only a matched call consumes a
  -- return port, so never dispatch one as a standalone block.
  for i in g.returns do table := table.set! i none
  return table

end Clannad.BigStep
