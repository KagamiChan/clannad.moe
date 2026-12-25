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

/-- Check the claimed intermediate states independently, so no leg has to
normalize the preceding execution to obtain its input. -/
private def chain (s t : State) : List (List (Block program) × State) → Bool
  | [] => s == t
  | (bs,u) :: rest =>
    decide (scriptRun program s bs = some u) && (bs.map blockCost).sum == 1 && chain u t rest

private theorem chain_sound {s t : State} {legs : List (List (Block program) × State)}
    (ok : chain s t legs = true) : Paid s t legs.length := by
  induction legs generalizing s with
  | nil =>
    simp only [chain, beq_iff_eq] at ok
    exact ⟨[], by rw [ok]; rfl, rfl⟩
  | cons hd rest ih =>
    obtain ⟨bs,u⟩ := hd
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    have one : Paid s u 1 :=
      ⟨_, script_replay ok.1.1, (cost bs).trans ok.1.2⟩
    simpa only [List.length_cons, Nat.add_comm 1] using one.trans (ih ok.2)

set_option maxRecDepth 100000

theorem school_run : Paid {} state10 10 :=
  chain_sound (legs := [(leg0,state1), (leg1,state2), (leg2,state3), (leg3,state4),
    (leg4,state5), (leg5,state6), (leg6,state7), (leg7,state8), (leg8,state9),
    (leg9,state10)]) (by decide +kernel)

theorem true_run : Paid {} state13 13 :=
  school_run.trans (chain_sound (legs := [(leg10,state11), (leg11,state12), (leg12,state13)])
    (by decide +kernel))

end Clannad.EntryBound
