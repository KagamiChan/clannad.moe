import Clannad.Verify.PlannerHot
import Clannad.GlobalInvariants

namespace Clannad.Verify.Planner
open GlobalInvariants

private def cleared (r : Store) : Prop :=
  ∀ i ∈ schoolClearFlags, r.read ⟨.g,i⟩ = 1

-- On a title return the first promotion can be arbitrary. The second
-- establishes the lower bound and the third can only raise it.
private theorem promote (r : Store) (h : cleared r) (lt : r.read ⟨.g,1007⟩ < 2) :
    (promo2Guard.eval r != 0) = true := by
  simp only [cleared, schoolClearFlags, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at h
  rcases h with ⟨h1,h2,h3,h4,h5,h6,h9,h12,h13,h15,h30,h31⟩
  simp [promo2Guard, Expr.eval, truth, lt, *]

private theorem updated (r : Store) (h : cleared (titleUpdate Generated.program r)) :
    2 ≤ (titleUpdate Generated.program r).read ⟨.g,1007⟩ := by
  let first := if (Generated.program.promotions[0]!).guard.eval r != 0 then r.write ⟨.g,1007⟩ 1 else r
  let second := if promo2Guard.eval first != 0 then first.write ⟨.g,1007⟩ 2 else first
  let last := if promo3Guard.eval second != 0 then second.write ⟨.g,1007⟩ 3 else second
  change cleared last at h
  change 2 ≤ last.read ⟨.g,1007⟩
  unfold last at *
  split
  · simp [Store.read_write]
  · rename_i off
    rw [if_neg off] at h
    unfold second at *
    split
    · simp [Store.read_write]
    · rename_i no
      rw [if_neg no] at h
      exact Int.not_lt.mp (fun lt => no (promote first h lt))

private theorem returned {p : Program} {s t : State} (step : Step p s t)
    (idle : t.cursor = none) : t = title p s := by
  obtain ⟨a,ok⟩ := step
  cases cur : s.cursor with
  | none =>
    cases a <;> simp [transition, cur, enterTitle] at ok
    rename_i i
    cases hit : p.entries[i]? <;> simp [hit, guard] at ok
    split at ok <;> cases ok
    contradiction
  | some c =>
    cases hit : p.fetch c with
    | none => simp [transition, cur, hit] at ok
    | some ins =>
      have run : execute p s c ins.op a = some t := by simpa [transition, cur, hit] using ok
      apply execute_cases (motive := fun _ _ u => u.cursor = none → u = title p s) run <;>
        intros <;> first | assumption | contradiction | rfl | (split at * <;> first | contradiction | rfl)

private theorem ready {names : NameMode} {s : State} (reach : Reachable Generated.program {names} s) :
    s.cursor = none → cleared s.regs → 2 ≤ s.regs.read ⟨.g,1007⟩ := by
  refine reach.invariant (P := fun t => t.cursor = none → cleared t.regs →
    2 ≤ t.regs.read ⟨.g,1007⟩) ?_ ?_
  · intro u v step _ idle
    rw [returned step idle]
    exact updated (u.regs.filter (·.1.bank == .g))
  · intro _ h
    have impossible : (0 : Int) = 1 := h 1 (by decide)
    contradiction

private theorem enter_iff (s : State) (idle : s.cursor = none) :
    (transition Generated.program s (.enter 1)).isSome = true ↔ 2 ≤ s.regs.read ⟨.g,1007⟩ := by
  rw [transition, idle]
  change (enterTitle Generated.program s (.enter 1)).isSome = true ↔ _
  have entry : Generated.program.entries[1]? =
      some ⟨580,6800,.bin .ge (.read ⟨.g,1007⟩) (.lit 2)⟩ := rfl
  simp only [enterTitle, entry, Option.bind_eq_bind, Option.some_bind, Expr.eval, truth, guard]
  by_cases h : 2 ≤ s.regs.read ⟨.g,1007⟩ <;> simp [ge_iff_le,h]

private def requiresClear (gate : Gate) (i : Nat) : Bool :=
  gate.kind == "clear" && gate.flag == some i && gate.matches == some true

/-- Equality of conjunctions modulo order and repeated literals. -/
def checkAfterGates (gates : Array Gate) : Bool :=
  gates.toList.all (fun g => schoolClearFlags.any (requiresClear g)) &&
  schoolClearFlags.all (fun i => gates.toList.any (requiresClear · i))

private theorem clear_iff {g : Gate} {i : Nat} (h : requiresClear g i = true)
    (frame : Frame) (events : EventFlags) :
    permits frame g events = true ↔ frame.g i ≠ 0 := by
  simp only [requiresClear, Bool.and_eq_true, beq_iff_eq] at h
  simp [permits, Id.run, h.1.1, h.1.2, h.2]

/-- For every reachable title, including interrupts and re-entries, the
compiled conjunction admits exactly the legal AFTER STORY entry action.
Neither current nor archived choices can affect the result. -/
theorem checkAfterGates_iff {gates : Array Gate} (ok : checkAfterGates gates = true)
    {names : NameMode} {s : State} (reach : Reachable Generated.program {names} s)
    (idle : s.cursor = none) (current school : History) (events : EventFlags) :
    gates.all (permits ⟨current,school,s.regs⟩ · events) = true ↔
      (transition Generated.program s (.enter 1)).isSome = true := by
  simp only [checkAfterGates, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at ok
  rw [enter_iff s idle, ← Array.all_toList, List.all_eq_true]
  constructor
  · intro enabled
    apply ready reach idle
    intro i hi
    obtain ⟨g,hg,lit⟩ := ok.2 i hi
    have nz : s.regs.read ⟨.g,i⟩ ≠ 0 := (clear_iff lit _ events).mp (enabled g hg)
    have binary : ∀ j ∈ schoolClearFlags, isMonotoneSlot ⟨.g,j⟩ = true := by decide
    exact (progress_binary reach (binary i hi)).resolve_left nz
  · intro mode g hg
    obtain ⟨i,hi,lit⟩ := ok.1 g hg
    apply (clear_iff lit _ events).mpr
    change s.regs.read ⟨.g,i⟩ ≠ 0
    rw [(titleMode_prerequisites reach).2.2.1 mode i hi]
    decide

/-- Project the export once per worker instead of scanning the entire graph
for every fallback answer in every loaded school record. -/
def schoolGates (nodes : Array Node) : List Gate :=
  (nodes.toList.flatMap fun n => (n.gates.getD #[]).toList ++
    n.edges.toList.flatMap fun e => (e.gates.getD #[]).toList).filter (·.school == some true)

/-- Projection is exact for arbitrary gates and tests, including comparisons
between two different school histories on any VM frame. -/
theorem schoolGates_all (nodes : Array Node) (test : Gate → Bool) :
    (schoolGates nodes).all test =
      let agrees := fun gate => gate.school != some true || test gate
      nodes.all fun n => (n.gates.getD #[]).all agrees &&
        n.edges.all fun e => (e.gates.getD #[]).all agrees := by
  have eq : (fun g : Gate => decide (g.school == some true → test g)) =
      fun g => g.school != some true || test g := by
    funext g
    unfold bne
    cases g.school == some true <;> cases test g <;> decide
  simp only [schoolGates, List.all_filter, eq, List.all_flatMap, List.all_append, Array.all_toList]

end Clannad.Verify.Planner
