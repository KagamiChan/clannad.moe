import Clannad.Generated.EntryWitness


namespace Clannad.EntryBound
open Generated Generated.EntryWitness

def entry : Action → Bool
  | .enter _ => true
  | _ => false

private def batchCost : BatchAction → Nat
  | .act a => if entry a then 1 else 0
  | _ => 0

private def blockCost : Block program → Nat
  | .single a => if entry a then 1 else 0
  | .scene _ bs => (bs.map batchCost).sum

private theorem cost (bs : List (Block program)) :
    (bs.flatMap Block.actions).countP entry = (bs.map blockCost).sum := by
  rw [List.countP_flatMap]
  suffices List.countP entry ∘ (Block.actions (p := program)) = blockCost by rw [this]
  funext b
  cases b with
  | single a => simp [Function.comp, Block.actions, blockCost, List.countP_cons]
  | scene v steps =>
    simp only [Function.comp_apply, Block.actions, List.countP_flatMap, blockCost]
    suffices List.countP entry ∘ BatchAction.actions = batchCost by rw [this]
    funext b
    cases b <;> simp [Function.comp, BatchAction.actions, batchCost, List.countP_cons,
      List.countP_replicate, entry]

def Paid (s t : State) (n : Nat) :=
  ∃ as : List Action, replay program s as = some t ∧ as.countP entry = n

theorem Paid.trans {s t u : State} {n m : Nat} (h : Paid s t n) (k : Paid t u m) :
    Paid s u (n + m) := by
  obtain ⟨xs,hx,rfl⟩ := h
  obtain ⟨ys,hy,rfl⟩ := k
  exact ⟨xs ++ ys, by simp [replay_append, hx, hy], List.countP_append ..⟩

private theorem leg (bs : List (Block program)) {s t : State}
    (ok : scriptRun program s bs = some t) (one : (bs.map blockCost).sum = 1) :
    Paid s t 1 := ⟨_, script_replay ok, (cost bs).trans one⟩

set_option maxRecDepth 100000
private theorem paid0 : Paid {} state1 1 :=
  leg leg0 (by decide +kernel) (by decide +kernel)
private theorem paid1 : Paid state1 state2 1 :=
  leg leg1 (by decide +kernel) (by decide +kernel)
private theorem paid2 : Paid state2 state3 1 :=
  leg leg2 (by decide +kernel) (by decide +kernel)
private theorem paid3 : Paid state3 state4 1 :=
  leg leg3 (by decide +kernel) (by decide +kernel)
private theorem paid4 : Paid state4 state5 1 :=
  leg leg4 (by decide +kernel) (by decide +kernel)
private theorem paid5 : Paid state5 state6 1 :=
  leg leg5 (by decide +kernel) (by decide +kernel)
private theorem paid6 : Paid state6 state7 1 :=
  leg leg6 (by decide +kernel) (by decide +kernel)
private theorem paid7 : Paid state7 state8 1 :=
  leg leg7 (by decide +kernel) (by decide +kernel)
private theorem paid8 : Paid state8 state9 1 :=
  leg leg8 (by decide +kernel) (by decide +kernel)
private theorem paid9 : Paid state9 state10 1 :=
  leg leg9 (by decide +kernel) (by decide +kernel)
private theorem paid10 : Paid state10 state11 1 :=
  leg leg10 (by decide +kernel) (by decide +kernel)
private theorem paid11 : Paid state11 state12 1 :=
  leg leg11 (by decide +kernel) (by decide +kernel)
private theorem paid12 : Paid state12 state13 1 :=
  leg leg12 (by decide +kernel) (by decide +kernel)
theorem school_run : Paid {} state10 10 :=
  (((((((((paid0.trans paid1).trans paid2).trans paid3).trans paid4).trans paid5).trans paid6).trans paid7).trans paid8).trans paid9)
theorem true_run : Paid {} state13 13 :=
  ((school_run.trans paid10).trans paid11).trans paid12

end Clannad.EntryBound
