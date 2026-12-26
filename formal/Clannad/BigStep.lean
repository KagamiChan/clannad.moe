import Clannad.Solver

namespace Clannad.BigStep
open Solver

@[inline] def run {α : Type} {p : Program}
    (observe : α → FastStore → Option Cursor → Expr → α)
    {c : Cursor} (block : Block p c) (r : FastStore) (log : α) (n left : Nat) :=
  runWith (fun x _ => some x) observe block r log n left

private theorem extend {p : Program} {a b t : State} {n k : Nat}
    (pre : replay p a (List.replicate n .advance) = some b)
    (post : replay p b (List.replicate k .advance) = some t) :
    replay p a (List.replicate (n+k) .advance) = some t := by
  rw [← List.append_replicate_replicate, replay_append, pre, Option.some_bind, post]

theorem run_append {p : Program} {c : Cursor} (block : Block p c)
    {α : Type} (gate : α → Nat → Option α) (observe : α → FastStore → Option Cursor → Expr → α) (log : α) (left : Nat) (s : State)
    (cur : s.cursor = some c) (r : FastStore) (rel : r.Models s.regs) {a : State} {n : Nat}
    (pre : replay p a (List.replicate n .advance) = some s) :
    let out := runWith gate observe block r log n left
    ∃ regs, out.regs.Models regs ∧ replay p a (List.replicate out.steps .advance) =
      some {s with cursor := some out.pos, regs} := by
  induction block generalizing log left s r n <;> cases left <;>
    try exact ⟨s.regs, rel, by simpa [runWith, ← cur] using pre⟩
  case check.succ c id tail ih k =>
    simp only [runWith]
    split <;> first | exact ih _ (k+1) s cur r rel pre | exact ⟨s.regs, rel, by simpa [← cur] using pre⟩
  case hop.succ src d count cost ok tail ih k =>
    exact ih log (k+1-cost) {s with cursor := some d} rfl r rel (extend pre (ok s cur))
  case write.succ c slot e ok tail ih k =>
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
    let out := run observe block r log 0 left
    ∃ regs, out.regs.Models regs ∧ replay p s (List.replicate out.steps .advance) =
      some {s with cursor := some out.pos, regs} :=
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
    | .set r e => some (.write r e ok (atPC next))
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

def compile (p : Program) (g : Graph) (barrier : Node → Bool) (gated := false) : Table p := Id.run do
  let mut table : Table p := Array.mkArray g.nodes.size none
  for j in [:g.nodes.size] do
    let i := g.nodes.size-1-j
    let n := g.nodes[i]!
    if barrier n then continue
    if let some block := checked p g table n.pos n.ins.op then
      table := table.set! i (some ⟨n.pos, if gated then .check i block else block⟩)
  return table

end Clannad.BigStep
