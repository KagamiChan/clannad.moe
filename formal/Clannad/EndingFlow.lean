import Clannad.Semantics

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
  -- A deterministic successor only needs agreement on the projected pair.
  have single {x : Cursor} {stk : Control} {sig : Store} (act : some x = some d)
      (comp : some [(keep marked x stk, sig)] = some out) :
      (keep marked d stk, sig) ∈ out := by
    cases Option.some.inj act
    cases Option.some.inj comp
    exact List.mem_singleton_self _
  have input (r : Slot) (v : Int) (act : some {c with pc := c.pc + 1} = some d)
      (comp : (if relevant r then none else
        some [(keep marked {c with pc := c.pc + 1} (frames marked s.stack),signature s.regs)]) = some out) :
      (keep marked d (frames marked s.stack), signature (s.regs.write r v)) ∈ out := by
    rw [write_sig]
    split at comp
    · contradiction
    · rename_i skip
      rw [if_neg skip]
      exact single act comp
  refine execute_cases (motive := fun op _ t =>
      t.cursor = some d →
      successors marked c (frames marked s.stack) (signature s.regs) op = some out →
      (keep marked d (frames marked t.stack), signature t.regs) ∈ out) realStep
    (set := fun r e act comp => by
      simp only [successors] at comp
      rw [write_sig]
      split at comp
      · rename_i rel
        rw [if_pos rel]
        split at comp
        · rename_i reads
          rw [known_eval reads] at comp
          exact single act comp
        · contradiction
      · rename_i skip
        rw [if_neg skip]
        exact single act comp)
    (test := fun e pc act comp => by
      simp only [successors] at comp
      split at comp
      · rename_i reads
        rw [known_eval reads] at comp
        cases cond : (e.eval s.regs != 0) <;> rw [cond] at act comp <;> exact single act comp
      · cases Option.some.inj comp
        cases cond : (e.eval s.regs != 0) <;> rw [cond] at act <;> cases Option.some.inj act
        · exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
        · exact List.mem_cons_self _ _)
    (go := fun _ => single)
    (jump := fun _ _ => single)
    (call := fun _ _ act comp => by rw [frames_cons]; exact single act comp)
    (ret := fun act comp => by
      simp only [successors, Option.some.injEq] at comp
      subst out
      cases hstk : s.stack with
      | nil => simp only [hstk, title] at act; contradiction
      | cons dest rest =>
        simp only [hstk, Option.some.injEq] at act
        subst d
        simp only [hstk, frames_cons, List.mem_singleton])
    (returnmenu := fun act _ => nomatch act)
    (narInterrupt := fun _ _ act _ => nomatch act)
    (menuInterrupt := fun _ _ _ act _ => nomatch act)
    (menuChoose := fun r _ i _ => input r i)
    (syscom := fun _ => single)
    (narAdvance := fun _ => single)
    (event := fun _ => single)
    (dialog := fun r b => input r (truth b))
    (nameCheck := fun r _ _ b _ => input r (truth b))
    active computed

end Clannad.Ending
