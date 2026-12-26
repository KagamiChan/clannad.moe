import Clannad.Generated.EntryWitness

namespace Clannad.EntryBound
open Generated Generated.EntryWitness

def entry : Action → Bool
  | .enter _ => true
  | _ => false

def Paid (s t : State) (n : Nat) :=
  ∃ as : List Action, replay program s as = some t ∧ as.countP entry = n

theorem Paid.trans {s t u : State} {n m : Nat} (h : Paid s t n) (k : Paid t u m) :
    Paid s u (n + m) := by
  obtain ⟨xs,hx,rfl⟩ := h
  obtain ⟨ys,hy,rfl⟩ := k
  exact ⟨xs ++ ys, by simp [replay_append, hx, hy], List.countP_append ..⟩

/- Compile a scene to a continuation for each possible starting PC. Only a
non-fallthrough transfer needs a fresh tree lookup. A plan supplies inputs
and scene hints, never opcodes or states. Stopping early is safe: each leg
must still reach its exact claimed exit after one successful title entry. -/
namespace Linear
noncomputable section

-- Direct list recursion avoids reducing the generic lookup/filter machinery
-- at every register access. Equality here includes the exact list order.
private def eq (a b : Slot) := Nat.beq a.index b.index && a.bank == b.bank

private def read (s : Store) (r : Slot) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun p _ t => bif eq p.1 r then p.2 else t) s

private def write (s : Store) (r : Slot) (n : Int) : Store :=
  let t := List.rec (motive := fun _ => Store) [] (fun p _ t => bif eq p.1 r then t else p::t) s
  bif n == 0 then t else (r,n)::t

private def eval (s : Store) : Expr → Int
  | .lit n => n
  | .read r => read s r
  | .bin op a b =>
    let x := eval s a
    let y := eval s b
    match op with
    | .add => x+y
    | .sub => x-y
    | .mul => x*y
    | .eq => truth (x == y)
    | .ne => truth (x != y)
    | .lt => truth (x < y)
    | .le => truth (x ≤ y)
    | .gt => truth (x > y)
    | .ge => truth (x ≥ y)
    | .and => truth (x != 0 && y != 0)
    | .or => truth (x != 0 || y != 0)

private theorem eq_correct (a b : Slot) : eq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  cases a; cases b
  simp [eq, Nat.beq_eq, and_comm]

private theorem read_correct (s : Store) (r : Slot) : read s r = s.read r := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    unfold read Store.read at *
    obtain ⟨a,b⟩ := p
    simp only [List.lookup_cons, ih]
    by_cases h : a = r
    · simp [eq_correct, h]
    · simp [eq_correct, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem write_correct (s : Store) (r : Slot) (n : Int) : write s r n = s.write r n := by
  have h : List.rec (motive := fun _ => Store) [] (fun p _ t => bif eq p.1 r then t else p::t) s =
      s.filter (·.1 != r) := by
    induction s with
    | nil => rfl
    | cons p t ih =>
      simp only [ih]
      cases e : p.1 == r <;> simp [eq_correct, List.filter, bne, e]
  unfold write Store.write
  rw [h]
  cases n == 0 <;> rfl

private theorem eval_correct (s : Store) (e : Expr) : eval s e = e.eval s := by
  induction e with
  | lit => rfl
  | read => exact read_correct ..
  | bin op a b ha hb => cases op <;> simp [eval, Expr.eval, ha, hb]

private abbrev K := State → Nat → State × Nat

-- A continuation may assume only its entry cursor. It must work for every
-- store, return stack, name mode and remaining input stream.
private def Good (id pc : Nat) (k : K) :=
  ∀ s b, s.cursor = some ⟨id,pc⟩ → Paid s (k s b).1 0

private theorem idle (s : State) : Paid s s 0 := ⟨[],rfl,rfl⟩

private def step (s : State) (c : Cursor) (o : Op) (b : Nat) : Option State :=
  let next := {s with cursor := some {c with pc := c.pc+1}}
  let put := fun r n => some {next with regs := write s.regs r n}
  match o with
  | .set r e => put r (eval s.regs e)
  | .menu r opts => if b%16 < opts.size then put r (b%16) else none
  | .dialog r => put r (truth (b%16 == 1))
  | .test e target =>
    if eval s.regs e != 0 then some next else some {s with cursor := some {c with pc := target}}
  | _ => execute program s c o .advance

private def op (id pc : Nat) (o : Op) (k : K) (s : State) (b : Nat) : State × Nat :=
  match step s ⟨id,pc⟩ o b with
  | none => (s,b)
  | some u =>
    let d := match o with | .menu .. | .dialog .. => b/16 | _ => b
    if u.cursor == some ⟨id,pc+1⟩ then k u d else (u,d)

private theorem op_good {id pc : Nat} {i : Instr} {k : K}
    (loc : program.fetch ⟨id,pc⟩ = some i) (hk : Good id (pc+1) k) :
    Good id pc (op id pc i.op k) := by
  intro s b cur
  let a := match i.op with
    | .menu .. => Action.choose (b%16)
    | .dialog .. => .answer (b%16 == 1)
    | _ => .advance
  have same : transition program s a = step s ⟨id,pc⟩ i.op b := by
    simp only [transition, cur, loc, Option.bind_eq_bind, Option.some_bind]
    unfold a
    cases i.op <;> simp [step, execute, write_correct, eval_correct, guard] <;> split <;> simp_all
  have free : entry a = false := by unfold a; cases i.op <;> rfl
  unfold op
  cases ex : step s ⟨id,pc⟩ i.op b with
  | none => exact idle s
  | some u =>
    have h : Paid s u 0 := ⟨[a], by simp [replay,same,ex], by simp [List.countP_cons,free]⟩
    simp only
    split
    · rename_i e; exact h.trans (hk u _ (eq_of_beq e))
    · exact h

private def flat (id : Nat) (k : K) : List Instr → Nat → Nat → K :=
  List.rec (motive := fun _ => Nat → Nat → K)
    (fun _ _ => k)
    (fun i _ tail pc idx =>
      bif Nat.beq idx 0 then op id pc i.op (tail (Nat.succ pc) 0)
      else tail (Nat.succ pc) (Nat.sub idx 1))

private theorem flat_good (id : Nat) (k : K) (rows : List Instr) (base j : Nat)
    (loc : ∀ i, i < rows.length → program.fetch ⟨id,base+i⟩ = rows[i]?)
    (hk : Good id (base + rows.length) k) (hj : j ≤ rows.length) :
    Good id (base+j) (flat id k rows base j) := by
  induction rows generalizing base j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst j; exact hk
  | cons i rows ih =>
    have tail := ih (base+1)
    have loc' : ∀ n, n < rows.length → program.fetch ⟨id,base+1+n⟩ = rows[n]? := by
      intro n hn
      rw [show base+1+n = base+(n+1) by omega, loc _ (by simp [hn])]
      simp
    have hk' : Good id (base+1+rows.length) k := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hk
    cases j with
    | zero => exact op_good (i := i) (by simpa using loc 0 (by simp)) (tail 0 loc' hk' (by omega))
    | succ j =>
      rw [show base+j.succ = base+1+j by omega]
      exact tail j loc' hk' (by simpa using hj)

private theorem narr_good (id base n : Nat) (s : State) (cur : s.cursor = some ⟨id,base⟩)
    (loc : ∀ i, i < n → ∃ l v, program.fetch ⟨id,base+i⟩ = some ⟨l,.nar v⟩) :
    Paid s {s with cursor := some ⟨id,base+n⟩} 0 := by
  induction n with
  | zero => simpa [← cur] using idle s
  | succ n ih =>
    obtain ⟨l,v,h⟩ := loc n (by omega)
    apply (ih (fun i hi => loc i (by omega))).trans (m := 0)
    exact ⟨[.advance], by simp [replay, transition, h, execute, Nat.add_assoc], rfl⟩

-- On falling off the left subtree, continue at offset zero of the right.
-- Density ensures that this is exactly the PC reached by the left subtree.
private def build (id : Nat) : Code → Nat → K → Nat → K :=
  Code.rec (motive := fun _ => Nat → K → Nat → K)
    (fun rows base k => flat id k rows.toList base)
    (fun n _ _ base k _ s b => k {s with cursor := some ⟨id,Nat.add base n⟩} b)
    (fun n _ _ l r base k pc =>
      bif Nat.ble n pc then r (Nat.add base n) k (Nat.sub pc n)
      else l base (r (Nat.add base n) k 0) pc)

private theorem build_good (id : Nat) (code : Code) (base : Nat) (k : K) (j : Nat)
    (dense : code.isDense = true)
    (loc : ∀ i, i < code.extent → program.fetch ⟨id,base+i⟩ = code.fetch i)
    (hk : Good id (base+code.extent) k) (hj : j ≤ code.extent) :
    Good id (base+j) (build id code base k j) := by
  induction code generalizing base k j with
  | flat rows =>
    exact flat_good id k rows.toList base j (by simpa [Code.fetch,Code.extent] using loc)
      (by simpa [Code.extent] using hk) (by simpa [Code.extent] using hj)
  | narration n lines serials =>
    intro s b cur
    simp only [Code.extent] at *
    have h := narr_good id (base+j) (n-j) s cur (by
      intro i hi
      rw [Nat.add_assoc,loc _ (by omega), Code.fetch, if_pos (by omega)]
      exact ⟨_,_,rfl⟩)
    rw [show base+j+(n-j) = base+n by omega] at h
    exact h.trans (hk _ b rfl)
  | branch n l r il ir =>
    simp only [Code.isDense,Bool.and_eq_true,beq_iff_eq] at dense
    simp only [Code.extent] at *
    have right (i : Nat) (hi : i ≤ r.extent) :
        Good id (base+n+i) (build id r (base+n) k i) := by
      apply ir _ _ _ dense.2 _ (by simpa [Nat.add_assoc] using hk) hi
      intro a ha
      rw [Nat.add_assoc, loc _ (by omega), Code.fetch, if_neg (by omega), Nat.add_sub_cancel_left]
    change Good _ _ (bif Nat.ble n j then build id r (base+n) k (j-n)
      else build id l base (build id r (base+n) k 0) j)
    by_cases h : n ≤ j
    · rw [Nat.ble_eq.mpr h, cond_true]
      simpa [Nat.add_assoc, Nat.add_sub_of_le h] using right (j-n) (by omega)
    · have e : Nat.ble n j = false := by simp [← Bool.not_eq_true, Nat.ble_eq, h]
      rw [e, cond_false]
      apply il _ _ _ dense.1.1 _ _ (by omega)
      · intro a ha
        rw [loc _ (by omega), Code.fetch, if_pos (by omega)]
      · rw [dense.1.2]; exact right 0 (by omega)

private abbrev View := SceneView program

private def visit (v : View) (k : K) (s : State) (b : Nat) : State × Nat :=
  match s.cursor with
  | none => (s,b)
  | some c =>
    bif Nat.beq c.scene v.id && decide (c.pc < v.code.extent) then
      match build v.id v.code 0 Prod.mk c.pc s b with
      | (u,d) => k u d
    else (s,b)

private def Safe (k : K) := ∀ s b, Paid s (k s b).1 0

private theorem visit_safe (v : View) (dense : v.code.isDense = true) {k : K}
    (hk : Safe k) : Safe (visit v k) := by
  intro s b
  unfold visit
  cases cur : s.cursor with
  | none => exact idle s
  | some c =>
    simp only
    cases h : Nat.beq c.scene v.id && decide (c.pc < v.code.extent) with
    | false => exact idle s
    | true =>
      simp only [Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
      have g := build_good v.id v.code 0 Prod.mk c.pc dense
        (fun i _ => by simpa using v.lookup i) (fun t _ _ => idle t) (by omega)
      have stepPaid := g s b (by simpa [← h.1] using cur)
      cases e : build v.id v.code 0 Prod.mk c.pc s b with
      | mk t d =>
        rw [e] at stepPaid
        exact stepPaid.trans (hk t d)

-- Fuel limits transfers within a single visit. Exhaustion returns the
-- current state and contributes no actions to the existential witness.
private def sweep (v : View) : Nat → K :=
  Nat.rec (motive := fun _ => K) Prod.mk (fun _ ih => visit v ih)

private def run : List View → K :=
  List.rec (motive := fun _ => K) Prod.mk (fun v _ k s b =>
    match sweep v 128 s b with
    | (u,d) => k u d)

private theorem run_safe (vs : List View) (dense : (vs.all fun v => v.code.isDense) = true) :
    Safe (run vs) := by
  induction vs with
  | nil => exact fun s _ => idle s
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at dense
    have iter (fuel : Nat) : Safe (sweep v fuel) := by
      induction fuel with
      | zero => exact fun s _ => idle s
      | succ _ h => exact visit_safe v dense.1 h
    intro s b
    have h := iter 128 s b
    exact h.trans (ih dense.2 _ (sweep v 128 s b).2)

private structure Plan where
  choice : Nat
  views : List View
  bits : Nat

private def check (p : Plan) (s t : State) : Bool :=
  match transition program s (.enter p.choice) with
  | none => false
  | some u => decide ((run p.views u p.bits).1 = t)

private theorem sound {p : Plan} (dense : (p.views.all fun v => v.code.isDense) = true)
    {s t : State} (ok : check p s t = true) : Paid s t 1 := by
  unfold check at ok
  cases e : transition program s (.enter p.choice) with
  | none => simp [e] at ok
  | some u =>
    have h : Paid s u 1 := ⟨[.enter p.choice], by simp [replay,e], rfl⟩
    have eq : (run p.views u p.bits).1 = t := by simpa [e] using ok
    rw [← eq]
    exact h.trans (run_safe p.views dense u p.bits)

end

-- Extract all legs together so the shared unlock data is evaluated once.
-- Each menu or dialog consumes one base-16 digit. The kernel independently
-- validates the resulting actions, including menu bounds, against program.
open Lean
local macro "plans!" : term => do
  let legs := #[leg0,leg1,leg2,leg3,leg4,leg5,leg6,leg7,leg8,leg9,leg10,leg11,leg12]
  let mut ps : Array (TSyntax `term) := #[]
  for leg in legs do
    let .single (.enter i) :: rest := leg | Macro.throwError "expected entry"
    let mut views : Array (TSyntax `term) := #[]
    let mut bits := 0
    let mut scale := 1
    for block in rest do
      let .scene v bs := block | Macro.throwError "expected scene"
      views := views.push (mkIdent (Name.str `Clannad.Generated s!"view{v.id}"))
      for a in bs do
        let some x := (match a with
          | .act (.choose j) => some j
          | .act (.answer y) => some (if y then 1 else 0)
          | _ => none) | continue
        if x ≥ 16 then Macro.throwError "choice exceeds one digit"
        bits := bits + scale*x
        scale := scale*16
    ps := ps.push (← `(Plan.mk $(quote i) [$views,*] $(quote bits)))
  `([$ps,*])

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000 in
private def plans : List Plan := plans!

-- Check shared scene layouts once, then release the reduction cache between legs.
private theorem dense : (plans.all fun p => p.views.all fun v => v.code.isDense) = true := by
  decide +kernel

private theorem leg (i : Fin plans.length) {s t : State}
    (ok : check (plans.get i) s t = true) : Paid s t 1 :=
  sound (List.all_eq_true.mp dense _ (List.get_mem ..)) ok

private theorem run0 : Paid {} state1 1 := leg ⟨0, by decide⟩ (by decide +kernel)
private theorem run1 : Paid state1 state2 1 := leg ⟨1, by decide⟩ (by decide +kernel)
private theorem run2 : Paid state2 state3 1 := leg ⟨2, by decide⟩ (by decide +kernel)
private theorem run3 : Paid state3 state4 1 := leg ⟨3, by decide⟩ (by decide +kernel)
private theorem run4 : Paid state4 state5 1 := leg ⟨4, by decide⟩ (by decide +kernel)
private theorem run5 : Paid state5 state6 1 := leg ⟨5, by decide⟩ (by decide +kernel)
private theorem run6 : Paid state6 state7 1 := leg ⟨6, by decide⟩ (by decide +kernel)
private theorem run7 : Paid state7 state8 1 := leg ⟨7, by decide⟩ (by decide +kernel)
private theorem run8 : Paid state8 state9 1 := leg ⟨8, by decide⟩ (by decide +kernel)
private theorem run9 : Paid state9 state10 1 := leg ⟨9, by decide⟩ (by decide +kernel)
private theorem run10 : Paid state10 state11 1 := leg ⟨10, by decide⟩ (by decide +kernel)
private theorem run11 : Paid state11 state12 1 := leg ⟨11, by decide⟩ (by decide +kernel)
private theorem run12 : Paid state12 state13 1 := leg ⟨12, by decide⟩ (by decide +kernel)
end Linear

open Linear

theorem school_run : Paid {} state10 10 :=
  run0.trans run1 |>.trans run2 |>.trans run3 |>.trans run4 |>.trans run5
    |>.trans run6 |>.trans run7 |>.trans run8 |>.trans run9

theorem true_run : Paid {} state13 13 :=
  school_run.trans run10 |>.trans run11 |>.trans run12

end Clannad.EntryBound
