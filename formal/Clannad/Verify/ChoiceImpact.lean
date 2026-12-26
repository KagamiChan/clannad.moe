import Clannad.Verify.BadgeClaims
import Clannad.ReadFlow

namespace Clannad.Verify

/-- Observe the first effect before the next input, including the input site
itself for visit effects. An invalid advance or an exhausted budget is unknown. -/
private def observeFrom (p : Program) (effect : EventEffect) (base : Store) :
    Nat → State → Option Bool
  | 0, _ => none
  | fuel+1, s => do
    let some pos := s.cursor | return false
    let instr ← p.fetch pos
    match effect with
    | .increment n =>
      if s.regs.read ⟨.f,n⟩ == base.read ⟨.f,n⟩ + 1 then return true
    | .visit scene line =>
      if pos.scene == scene && instr.line == line then return true
    if instr.op matches .menu .. | .dialog _ then return false
    observeFrom p effect base fuel (← transition p s .advance)

def observeEffect (p : Program) (effect : EventEffect) (start : State)
    (answer : Nat) : Option Bool := do
  observeFrom p effect start.regs 100000 (← transition p start (.choose answer))

namespace ChoiceImpact

/-- Specialize the menu result until the next input. Calls may be followed
into the callee, but returning through an unknown stack gives no proof. -/
private def successors (key : Slot) (answer : Nat) (counter : Slot) (c : Cursor)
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
    if r == key || r == counter then none else some [next]
  | .dialog _ | .menu .. | .returnmenu => some []
  | .ret | .nameCheck .. => none

private theorem successors_sound {p : Program} {s t : State} {c : Cursor} {op : Op}
    {key counter : Slot} {answer : Nat} {ds : List Cursor}
    (val : s.regs.read key = answer)
    (safe : successors key answer counter c op = some ds)
    (step : execute p s c op .advance = some t) (active : t.cursor ≠ none) :
    (∃ d ∈ ds, t.cursor = some d) ∧ t.regs.read key = answer ∧
      t.regs.read counter = s.regs.read counter := by
  cases op <;> simp only [successors, execute, Option.pure_def, Option.some.injEq] at safe step
  all_goals try contradiction
  all_goals try subst t; subst ds; simp [val, title] at *
  · split at safe <;> try contradiction
    rename_i distinct
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at distinct
    cases step
    cases safe
    simp [Store.read_write, Ne.symm distinct.1, Ne.symm distinct.2, val]
  rename_i e alt
  have eqn := ReadFlow.specialize_eval val e
  cases spec : ReadFlow.specialize key answer e <;> simp only [spec, Expr.eval] at safe eqn
  all_goals cases safe
  all_goals split at step <;> cases step <;> simp_all

/-- Budget exhaustion never certifies a path. Bound both path length and
branching so a large unknown subtree cannot turn the precheck into search. -/
private def quiet (p : Program) (key : Slot) (answer : Nat) (counter : Slot) :
    Nat → Nat → Cursor → Bool
  | 0, _, _ => false
  | fuel+1, forks, c =>
    (p.fetch c).any fun i => (successors key answer counter c i.op).any fun ds =>
      let cost := ds.length - 1
      cost ≤ forks && ds.all (quiet p key answer counter fuel (forks - cost))

private theorem quiet_sound {p : Program} {key : Slot} {answer n fuel forks : Nat}
    {c : Cursor} {s : State} {base : Store} {steps : Nat}
    (h : quiet p key answer ⟨.f,n⟩ fuel forks c = true)
    (cur : s.cursor = some c) (val : s.regs.read key = answer)
    (same : s.regs.read ⟨.f,n⟩ = base.read ⟨.f,n⟩) :
    observeFrom p (.increment n) base steps s ≠ some true := by
  induction fuel generalizing s c steps forks <;> simp only [quiet] at h
  · contradiction
  rename_i fuel ih
  cases fetch : p.fetch c <;> simp only [fetch, Option.any_none, Option.any_some] at h <;> try contradiction
  rename_i ins
  cases safe : successors key answer ⟨.f,n⟩ c ins.op <;>
    simp only [safe, Option.any_none, Option.any_some, Bool.and_eq_true] at h <;> try contradiction
  cases steps with
  | zero => simp [observeFrom]
  | succ steps =>
    simp [observeFrom, cur, fetch, same]
    refine ⟨by omega, ?_⟩
    generalize (match ins.op with | .menu .. | .dialog _ => true | _ => false) = input
    cases input <;> simp
    intro bad
    obtain ⟨t,run,hit⟩ := Option.bind_eq_some.mp bad
    have step : execute p s c ins.op .advance = some t := by simpa [transition,cur,fetch] using run
    by_cases active : t.cursor = none
    · cases steps <;> simp [observeFrom,active] at hit
    obtain ⟨⟨d,mem,atD⟩,kept,unchanged⟩ := successors_sound val safe step active
    exact ih (List.all_eq_true.mp h.2 d mem) atD kept (unchanged.trans same) hit

/-- The chosen menu arm cannot increment the requested counter in any
incoming store. An unknown dispatch, possible write or return fails open. -/
def excludesIncrement (p : Program) (c : Cursor) (answer n : Nat) : Bool :=
  (p.fetch c).any fun ins => match ins.op with
  | .menu key _ =>
    key != ⟨.f,n⟩ && quiet p key answer ⟨.f,n⟩ 128 2 ⟨c.scene,c.pc+1⟩
  | _ => false

theorem excludesIncrement_sound {p : Program} {c : Cursor} {answer n : Nat}
    (h : excludesIncrement p c answer n = true) {s : State} (cur : s.cursor = some c) :
    observeEffect p (.increment n) s answer ≠ some true := by
  cases fetch : p.fetch c <;> simp [excludesIncrement, fetch] at h
  split at h <;> try contradiction
  rename_i ins key opts menu
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  intro bad
  obtain ⟨t,run,hit⟩ := Option.bind_eq_some.mp bad
  simp [transition,cur,fetch,menu,execute,guard] at run
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some.mp run
  cases eq
  exact quiet_sound h.2 rfl (by simp [Store.read_write])
    (by simp [Store.read_write, Ne.symm h.1]) hit

end ChoiceImpact
end Clannad.Verify
