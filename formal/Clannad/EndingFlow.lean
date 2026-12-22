import Clannad.AfterStory

namespace Clannad.Ending

def relevant (r : Slot) := r.bank == .f && [305,306,307,314,320,321,512,513].contains r.index

def signature (s : Store) : Store := s.filter (relevant ·.1)

theorem read_sig {r : Slot} {s : Store} (keep : relevant r = true) :
    (signature s).read r = s.read r := by
  simp only [Store.read, signature, Store.lookupFilter s relevant r, keep, if_true]

private theorem write_sig (s : Store) (r : Slot) (v : Int) :
    signature (s.write r v) = if relevant r then (signature s).write r v else signature s := by
  have drop : (s.filter (·.1 != r)).filter (relevant ·.1) =
      (signature s).filter (·.1 != r) := by simp [signature, List.filter_filter, Bool.and_comm]
  cases keep : relevant r <;> by_cases zero : v = 0 <;>
    simp [signature, Store.write, zero, keep, List.filter_cons, drop, signature]
  all_goals apply List.filter_congr
            intro x hx
            by_cases e : x.1 = r <;> simp [e,keep]

def readsOnly (allow : Slot → Bool) : Expr → Bool
  | .lit _ => true
  | .read r => allow r
  | .bin _ x y => readsOnly allow x && readsOnly allow y

/-- Expressions only depend on the registers they read. -/
theorem eval_eq_on_reads {e : Expr} {allow : Slot → Bool} {s t : Store}
    (same : ∀ r, allow r = true → s.read r = t.read r)
    (bound : readsOnly allow e = true) : e.eval s = e.eval t := by
  induction e with
  | lit _ => rfl
  | read r => exact same r bound
  | bin _ x y ix iy =>
    simp only [readsOnly, Bool.and_eq_true] at bound
    simp [Expr.eval, ix bound.1, iy bound.2]

def known : Expr → Bool := readsOnly relevant

theorem known_eval {e : Expr} {r : Store} (h : known e = true) : e.eval (signature r) = e.eval r :=
  eval_eq_on_reads (allow := relevant) (s := signature r) (t := r)
    (fun _ keep => read_sig keep) h

abbrev Control := List Cursor
abbrev AbstractState := Control × Store

def keep (marked : Nat → Bool) (pos : Cursor) (stack : Control) :=
  if marked pos.scene then pos :: stack else stack

def frames (marked : Nat → Bool) (stack : List Cursor) := stack.filter (marked ·.scene)

theorem frames_cons {marked : Nat → Bool} {c : Cursor} {cs : List Cursor} :
    frames marked (c::cs) = keep marked c (frames marked cs) := by
  simp [frames, keep, List.filter_cons]

/-- Overapproximate one real instruction. A transfer into an entirely unobserved
procedure leaves its caller's continuation on the projected stack. -/
def successors (marked : Nat → Bool) (c : Cursor) (stk : Control) (sig : Store) (op : Op) :
    Option (List AbstractState) :=
  let goto := fun pos => keep marked pos stk
  let next := goto ⟨c.scene,c.pc+1⟩
  let advance := some [(next,sig)]
  match op with
  | .set r e => if relevant r then
      if known e then some [(next,sig.write r (e.eval sig))] else none
    else advance
  | .test e pc =>
    let alt := goto ⟨c.scene,pc⟩
    if known e then some [(if e.eval sig != 0 then next else alt,sig)]
    else some [(next,sig),(alt,sig)]
  | .go pc => some [(goto ⟨c.scene,pc⟩,sig)]
  | .jump id pc => some [(goto ⟨id,pc⟩,sig)]
  | .call id pc => some [(keep marked ⟨id,pc⟩ next,sig)]
  | .ret => some [(stk,sig)]
  | .returnmenu => some []
  | .menu r _ | .nameCheck r .. | .dialog r =>
    if relevant r then none else advance
  | _ => advance

theorem successors_sound {marked : Nat → Bool} {p : Program} {s t : State}
    {c : Cursor} {op : Op} {a : Action} {d : Cursor} {out : List AbstractState}
    (realStep : execute p s c op a = some t) (active : t.cursor = some d)
    (computed : successors marked c (frames marked s.stack) (signature s.regs) op = some out) :
    (keep marked d (frames marked t.stack),signature t.regs) ∈ out := by
  refine execute_cases (motive := fun op _ t =>
      t.cursor = some d →
      successors marked c (frames marked s.stack) (signature s.regs) op = some out →
      (keep marked d (frames marked t.stack), signature t.regs) ∈ out) realStep
    (set := fun r e act comp => by
      cases Option.some.inj act
      simp only [successors] at comp
      cases hrel : relevant r with
      | false =>
        simp only [hrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at comp
        subst out
        simp only [write_sig, hrel, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
      | true =>
        simp only [hrel, ↓reduceIte] at comp
        cases hkn : known e with
        | false => simp only [hkn, Bool.false_eq_true, ↓reduceIte] at comp; contradiction
        | true =>
          simp only [hkn, ↓reduceIte, Option.some.injEq] at comp
          subst out
          simp only [write_sig, hrel, ↓reduceIte, known_eval hkn, List.mem_singleton])
    (test := fun e pc act comp => by
      simp only [successors] at comp
      cases hkn : known e with
      | true =>
        simp only [hkn, ↓reduceIte, Option.some.injEq] at comp
        subst out
        rw [known_eval hkn]
        cases hcond : (e.eval s.regs != 0)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at act ⊢
          subst d
          exact List.mem_singleton_self _
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at act ⊢
          subst d
          exact List.mem_singleton_self _
      | false =>
        simp only [hkn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at comp
        subst out
        cases hcond : (e.eval s.regs != 0)
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at act ⊢
          subst d
          exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at act ⊢
          subst d
          exact List.mem_cons_self _ _)
    (go := fun _ act comp => by
      cases Option.some.inj act
      simp only [successors, Option.some.injEq] at comp
      subst out
      exact List.mem_singleton_self _)
    (jump := fun _ _ act comp => by
      cases Option.some.inj act
      simp only [successors, Option.some.injEq] at comp
      subst out
      exact List.mem_singleton_self _)
    (call := fun _ _ act comp => by
      cases Option.some.inj act
      simp only [successors, Option.some.injEq] at comp
      subst out
      simp only [frames_cons, List.mem_singleton])
    (ret := fun act comp => by
      simp only [successors, Option.some.injEq] at comp
      subst out
      cases hstk : s.stack with
      | nil => simp only [hstk, title] at act; contradiction
      | cons dest rest =>
        simp only [hstk, Option.some.injEq] at act
        subst d
        simp only [hstk, frames_cons, List.mem_singleton])
    (returnmenu := fun act _ => by simp only [title] at act; contradiction)
    (narInterrupt := fun _ _ act _ => by simp only [title] at act; contradiction)
    (menuInterrupt := fun _ _ _ act _ => by simp only [title] at act; contradiction)
    (menuChoose := fun r _ _ _ act comp => by
      cases Option.some.inj act
      simp only [successors] at comp
      cases hrel : relevant r with
      | true => simp only [hrel, ↓reduceIte] at comp; contradiction
      | false =>
        simp only [hrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at comp
        subst out
        simp only [write_sig, hrel, Bool.false_eq_true, ↓reduceIte, List.mem_singleton])
    (syscom := fun _ act comp => by
      cases Option.some.inj act
      simp only [successors, Option.some.injEq] at comp
      subst out
      exact List.mem_singleton_self _)
    (narAdvance := fun _ act comp => by
      cases Option.some.inj act
      simp only [successors, Option.some.injEq] at comp
      subst out
      exact List.mem_singleton_self _)
    (event := fun _ act comp => by
      cases Option.some.inj act
      simp only [successors, Option.some.injEq] at comp
      subst out
      exact List.mem_singleton_self _)
    (dialog := fun r _ act comp => by
      cases Option.some.inj act
      simp only [successors] at comp
      cases hrel : relevant r with
      | true => simp only [hrel, ↓reduceIte] at comp; contradiction
      | false =>
        simp only [hrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at comp
        subst out
        simp only [write_sig, hrel, Bool.false_eq_true, ↓reduceIte, List.mem_singleton])
    (nameCheck := fun r _ _ _ _ act comp => by
      cases Option.some.inj act
      simp only [successors] at comp
      cases hrel : relevant r with
      | true => simp only [hrel, ↓reduceIte] at comp; contradiction
      | false =>
        simp only [hrel, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at comp
        subst out
        simp only [write_sig, hrel, Bool.false_eq_true, ↓reduceIte, List.mem_singleton])
    active computed

end Clannad.Ending
