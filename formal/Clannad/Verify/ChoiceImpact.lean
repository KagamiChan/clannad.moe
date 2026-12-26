import Clannad.Verify.BadgeClaims
import Clannad.ReadFlow

namespace Clannad.Verify

private def occurs (base regs : Store) (pos : Cursor) (line : Nat) : EventEffect → Bool
  | .increment n => regs.read ⟨.f,n⟩ == base.read ⟨.f,n⟩ + 1
  | .visit scene target => pos.scene == scene && line == target

/-- Observe the first effect before the next input, including the input site
itself for visit effects. An invalid advance or an exhausted budget is unknown. -/
private def observeFrom (p : Program) (effect : EventEffect) (base : Store) :
    Nat → State → Option Bool
  | 0, _ => none
  | fuel+1, s => do
    let some pos := s.cursor | return false
    let instr ← p.fetch pos
    if occurs base s.regs pos instr.line effect then return true
    if instr.op matches .menu .. | .dialog _ then return false
    observeFrom p effect base fuel (← transition p s .advance)

/-- Measure through the first observation, including the final inspection.
The proved observer below still checks each step. A repeated control or
an illegal transition leaves it short of a positive or negative result. -/
private def effectInspections (p : Program) (effect : EventEffect) (base : Store) (start : State) :
    Nat := Id.run do
  let mut s := start
  let mut progress := RunProgress.start s.cursor s.stack
  let mut n := 0
  repeat
    let some pos := s.cursor | return n+1
    let some ins := p.fetch pos | break
    if occurs base s.regs pos ins.line effect || (ins.op matches .menu .. | .dialog _) then return n+1
    let some t := transition p s .advance | break
    let some more := progress.step pos s.stack .advance t.cursor false | break
    progress := more
    s := t
    n := n+1
  return n

def observeEffect (p : Program) (effect : EventEffect) (start : State)
    (answer : Nat) : Option Bool := do
  let s ← transition p start (.choose answer)
  observeFrom p effect start.regs (effectInspections p effect start.regs s) s

namespace ChoiceImpact

/-- Specialize the menu result until the next input. Calls may be followed
into the callee, but returning through an unknown stack gives no proof. -/
private def successors (key : Slot) (answer : Nat) (counter : Option Slot) (c : Cursor)
    (op : Op) : Option (List Cursor) :=
  let next := Cursor.mk c.scene (c.pc+1)
  match op with
  | .test e alt =>
    let other := Cursor.mk c.scene alt
    match ReadFlow.specialize key answer e with
    | .lit v => some [if v != 0 then next else other]
    | _ => some [next,other]
  | .go pc => some [⟨c.scene,pc⟩]
  | .jump sc pc | .call sc pc => some [⟨sc,pc⟩]
  | .nar _ | .event _ | .syscom _ => some [next]
  | .set r _ =>
    if r == key || counter == some r then none else some [next]
  | .dialog _ | .menu .. | .returnmenu => some []
  | .ret | .nameCheck .. => none

private theorem successors_sound {p : Program} {s t : State} {c : Cursor} {op : Op}
    {key : Slot} {counter : Option Slot} {answer : Nat} {ds : List Cursor}
    (val : s.regs.read key = answer)
    (safe : successors key answer counter c op = some ds)
    (step : execute p s c op .advance = some t) (active : t.cursor ≠ none) :
    (∃ d ∈ ds, t.cursor = some d) ∧ t.regs.read key = answer ∧
      counter.map t.regs.read = counter.map s.regs.read := by
  cases op <;> simp only [successors, execute, Option.pure_def, Option.some.injEq] at safe step
  all_goals try contradiction
  all_goals try subst t; subst ds; simp [val, title] at *
  · split at safe <;> try contradiction
    rename_i distinct
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at distinct
    cases step
    cases safe
    cases counter <;> simp_all [Store.read_write, Ne.symm distinct.1]
  rename_i e alt
  have eqn := ReadFlow.specialize_eval val e
  cases spec : ReadFlow.specialize key answer e <;> simp only [spec, Expr.eval] at safe eqn
  all_goals cases safe
  all_goals split at step <;> cases step <;> simp_all

private def watched : EventEffect → Option Slot
  | .increment n => some ⟨.f,n⟩
  | .visit .. => none

private def misses (pos : Cursor) (line : Nat) : EventEffect → Bool
  | .increment _ => true
  | .visit sc target => !(pos.scene == sc && line == target)

private theorem misses_sound {pos : Cursor} {line : Nat} {effect : EventEffect}
    {base regs : Store} (miss : misses pos line effect = true)
    (same : (watched effect).map regs.read = (watched effect).map base.read) :
    occurs base regs pos line effect = false := by
  cases effect <;> simp_all [misses, occurs, watched]
  · omega
  · exact fun eq => miss.resolve_left (fun ne => ne eq)

/-- Budget exhaustion never certifies a path. Bound both path length and
branching so a large unknown subtree cannot turn the precheck into search. -/
private def quiet (p : Program) (key : Slot) (answer : Nat) (effect : EventEffect) :
    Nat → Nat → Cursor → Bool
  | 0, _, _ => false
  | fuel+1, forks, c =>
    (p.fetch c).any fun i => misses c i.line effect &&
      (successors key answer (watched effect) c i.op).any fun ds =>
        let cost := ds.length - 1
        cost ≤ forks && ds.all (quiet p key answer effect fuel (forks - cost))

private theorem quiet_sound {p : Program} {key : Slot} {answer fuel forks : Nat} {effect : EventEffect}
    {c : Cursor} {s : State} {base : Store} {steps : Nat}
    (h : quiet p key answer effect fuel forks c = true)
    (cur : s.cursor = some c) (val : s.regs.read key = answer)
    (same : (watched effect).map s.regs.read = (watched effect).map base.read) :
    observeFrom p effect base steps s ≠ some true := by
  induction fuel generalizing s c steps forks <;> simp only [quiet] at h
  · contradiction
  rename_i fuel ih
  cases fetch : p.fetch c <;>
    simp only [fetch, Option.any_none, Option.any_some, Bool.and_eq_true] at h <;> try contradiction
  rename_i ins
  obtain ⟨miss,h⟩ := h
  cases safe : successors key answer (watched effect) c ins.op <;>
    simp only [safe, Option.any_none, Option.any_some, Bool.and_eq_true] at h <;> try contradiction
  cases steps with
  | zero => simp [observeFrom]
  | succ steps =>
    simp [observeFrom, cur, fetch, misses_sound miss same]
    generalize (match ins.op with | .menu .. | .dialog _ => true | _ => false) = input
    cases input <;> simp
    intro bad
    obtain ⟨t,run,hit⟩ := Option.bind_eq_some.mp bad
    have step : execute p s c ins.op .advance = some t := by simpa [transition,cur,fetch] using run
    by_cases active : t.cursor = none
    · cases steps <;> simp [observeFrom,active] at hit
    obtain ⟨⟨d,mem,atD⟩,kept,unchanged⟩ := successors_sound val safe step active
    exact ih (List.all_eq_true.mp h.2 d mem) atD kept (unchanged.trans same) hit

/-- The chosen menu arm cannot produce the requested effect in any
incoming store. A possible overwrite or unknown return gives no proof. -/
def excludesEffect (p : Program) (c : Cursor) (answer : Nat) (effect : EventEffect) : Bool :=
  (p.fetch c).any fun ins => match ins.op with
  | .menu key _ =>
    watched effect != some key && quiet p key answer effect 128 2 ⟨c.scene,c.pc+1⟩
  | _ => false

theorem excludesEffect_sound {p : Program} {c : Cursor} {answer : Nat} {effect : EventEffect}
    (h : excludesEffect p c answer effect = true) {s : State} (cur : s.cursor = some c) :
    observeEffect p effect s answer ≠ some true := by
  cases fetch : p.fetch c <;> simp [excludesEffect, fetch] at h
  split at h <;> try contradiction
  rename_i ins key opts menu
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  intro bad
  obtain ⟨t,run,hit⟩ := Option.bind_eq_some.mp bad
  simp [transition,cur,fetch,menu,execute,guard] at run
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp run
  cases eq
  exact quiet_sound h.2 rfl (by simp [Store.read_write])
    (by cases he : watched effect <;> simp_all [Store.read_write]) hit

end ChoiceImpact
end Clannad.Verify
