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

namespace Linear
open LinearReplay
noncomputable section

private def machine : Machine State :=
  ⟨State.cursor, fun s c => {s with cursor := some c}, step program⟩

private theorem valid : Valid program machine (fun s t => Paid s t 0) where
  idle s := ⟨[],rfl,rfl⟩
  trans a b := a.trans b
  move _ _ := rfl
  op := by
    intro s u c i b cur loc ex
    change s.cursor = some c at cur
    change step program s c i.op b = some u at ex
    rw [step_eq] at ex
    have free : entry (action i.op b) = false := by cases i.op <;> rfl
    exact ⟨[action i.op b], by simp [replay,transition,cur,loc,ex], by simp [List.countP_cons,free]⟩
  skip := by
    intro s id base n cur loc
    exact ⟨_, narration (s := s) cur loc, by simp [List.countP_replicate,entry]⟩

private abbrev View := SceneView program

private structure Plan where
  choice : Nat
  views : List View
  bits : Nat

private def check (p : Plan) (s t : State) : Bool :=
  match transition program s (.enter p.choice) with
  | none => false
  | some u => decide ((run machine p.views u p.bits).1 = t)

private theorem sound {p : Plan} (dense : (p.views.all fun v => LinearReplay.dense v.code) = true)
    {s t : State} (ok : check p s t = true) : Paid s t 1 := by
  unfold check at ok
  cases e : transition program s (.enter p.choice) with
  | none => simp [e] at ok
  | some u =>
    have h : Paid s u 1 := ⟨[.enter p.choice], by simp [replay,e], rfl⟩
    have eq : (run machine p.views u p.bits).1 = t := by simpa [e] using ok
    rw [← eq]
    exact h.trans (run_safe valid p.views dense u p.bits)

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
private theorem dense : (plans.all fun p => p.views.all fun v => LinearReplay.dense v.code) = true := by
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
