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

private def destination (nodes : Nodes) (s : Frame) (events : EventFlags) (e : Edge) :
    Option String := do
  guard (e.unresolved != some true && (e.gates.getD #[]).all (permits s · events))
  let child ← nodes[e.to]?
  guard ((child.gates.getD #[]).all (permits s · events))
  return e.to

def enabled (nodes : Nodes) (s : Frame) (id : String) (events : EventFlags := {}) : List String :=
  match nodes[id]? with
  | none => []
  | some n => (n.edges.toList.filterMap (destination nodes s events)).eraseDups

/-- Restrict both edge and destination gates to the register the VM tests.
History, event aliases and unrelated progress cells cannot enter the quotient. -/
private def localGate (i : Nat) (g : Gate) : Bool :=
  (g.kind == "clear" && g.flag == some i) ||
  (i == 0 && g.kind == "progress" && g.requirement.any (·.kind == "orbs"))

private def localEdge (nodes : Nodes) (i : Nat) (e : Edge) :=
  (e.gates.getD #[]).all (localGate i) &&
    nodes[e.to]?.any (fun child => (child.gates.getD #[]).all (localGate i))

private theorem local_all {gs : Array Gate} {i : Nat} (ok : gs.all (localGate i) = true)
    {a b : Frame} (eq : a.g i = b.g i) (events : EventFlags) :
    gs.all (permits a · events) = gs.all (permits b · {}) := by
  have agree (g : Gate) (m : g ∈ gs.toList) : permits a g events = permits b g {} := by
    rw [← Array.all_toList] at ok
    have h := List.all_eq_true.mp ok g m
    simp [localGate] at h
    rcases h with ⟨kind,flag⟩ | ⟨⟨rfl,kind⟩,orb⟩
    · simp [permits,Id.run,kind,flag,eq]
    · cases req : g.requirement with
      | none => simp [req] at orb
      | some r =>
        simp [req] at orb
        simp [permits,Id.run,kind,req,orb,eq]
  rw [← Array.all_toList, ← Array.all_toList]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h g m => (agree g m) ▸ h g m, fun h g m => (agree g m).symm ▸ h g m⟩

private theorem filter_same {α β : Type} {es : List α} {f g : α → Option β}
    (same : ∀ e ∈ es, f e = g e) : es.filterMap f = es.filterMap g := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.forall_mem_cons] at same
    simp only [List.filterMap_cons,same.1,ih same.2]

private theorem local_enabled {nodes : Nodes} {src : String} {i : Nat}
    (ok : nodes[src]?.any (fun n => n.edges.toList.all (localEdge nodes i)) = true)
    {a b : Frame} (eq : a.g i = b.g i) (events : EventFlags) :
    enabled nodes a src events = enabled nodes b src := by
  unfold enabled
  cases h : nodes[src]? with
  | none => rfl
  | some n =>
    simp only [h, Option.any_some] at ok
    apply congrArg (fun l : List String => l.eraseDups)
    apply filter_same
    intro e m
    have edge := List.all_eq_true.mp ok e m
    obtain ⟨gates,child⟩ := Bool.and_eq_true_iff.mp edge
    cases f : nodes[e.to]? with
    | none => simp [f] at child
    | some t =>
      simp only [f, Option.any_some] at child
      simp only [destination, f, Option.bind_eq_bind, Option.some_bind,
        local_all gates eq events, local_all child eq events]

private def sample (i n : Nat) : Frame := {regs := [(⟨.g,i⟩,n)]}

private def width (i : Nat) := if i = 0 then 14 else 2

/-- Check the actual exported dispatch, including missing destinations,
unresolved edges and destination gates, against every abstract input. -/
def checkProgressFork (nodes : Nodes) (src yes no : String) (i : Nat) (op : Bin) (k : Int) :=
  (i == 0 || isMonotoneSlot ⟨.g,i⟩) &&
  nodes[src]?.any (fun n => (n.gates.getD #[]).isEmpty && n.edges.toList.all (localEdge nodes i)) &&
  (List.range (width i)).all fun n =>
    enabled nodes (sample i n) src ==
      [if (Expr.bin op (.lit n) (.lit k)).eval [] != 0 then yes else no]

/-- The representative computation is exact for every reachable state,
regardless of names, interrupt history, archived choices or event bindings. -/
theorem checkProgressFork_sound {nodes : Nodes} {src yes no : String}
    {i : Nat} {op : Bin} {k : Int} (ok : checkProgressFork nodes src yes no i op k = true)
    {names : NameMode} {s : State} (reach : Reachable Generated.program {names} s)
    (current school : History) (events : EventFlags) :
    enabled nodes ⟨current,school,s.regs⟩ src events =
      [if (Expr.bin op (.read ⟨.g,i⟩) (.lit k)).eval s.regs != 0 then yes else no] := by
  obtain ⟨⟨bound,loc⟩,table⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
  have localEdges : nodes[src]?.any (fun n => n.edges.toList.all (localEdge nodes i)) = true := by
    cases h : nodes[src]? <;> simp only [h,Option.any_none,Option.any_some] at loc ⊢
    · contradiction
    · exact (Bool.and_eq_true_iff.mp loc).2
  let n := (s.regs.read ⟨.g,i⟩).toNat
  have bounds : 0 ≤ s.regs.read ⟨.g,i⟩ ∧ n < width i := by
    simp only [Bool.or_eq_true,beq_iff_eq] at bound
    unfold n width
    rcases bound with rfl | mono
    · have lo := (lightOrbs_bounds reach).1
      have hi := (lightOrbs_bounds reach).2.1
      exact ⟨lo, by change (s.regs.read ⟨.g,0⟩).toNat < 14; omega⟩
    · have := progress_binary reach mono
      split <;> omega
  have val : s.regs.read ⟨.g,i⟩ = (n : Int) := Int.toNat_of_nonneg bounds.1 |>.symm
  have eq : (Frame.mk current school s.regs).g i = (sample i n).g i := by
    simpa [sample,Frame.g,Store.read] using val
  rw [local_enabled localEdges eq events, eq_of_beq (List.all_eq_true.mp table n
    (List.mem_range.mpr bounds.2))]
  simp only [Expr.eval,val]

def checkDirectFork (p : Program) (pos : Cursor) (nodes : Nodes) (src yes no : String)
    (i : Nat) (op : Bin) (k : Int) : Bool :=
  ((p.fetch pos).any fun ins => match ins.op with
    | .test e dest => dest != pos.pc+1 && e == .bin op (.read ⟨.g,i⟩) (.lit k)
    | _ => false) && checkProgressFork nodes src yes no i op k

/-- A certified pair of guide arms predicts the actual next VM cursor,
including the polarity of the jump (the VM jumps on false). -/
theorem checkDirectFork_sound {pos : Cursor} {nodes : Nodes} {src yes no : String}
    {i : Nat} {op : Bin} {k : Int}
    (ok : checkDirectFork Generated.program pos nodes src yes no i op k = true)
    {names : NameMode} {s : State} (reach : Reachable Generated.program {names} s)
    (atTest : s.cursor = some pos) (current school : History) (events : EventFlags) :
    ∃ t, transition Generated.program s .advance = some t ∧
      enabled nodes ⟨current,school,s.regs⟩ src events =
        [if t.cursor = some ⟨pos.scene,pos.pc+1⟩ then yes else no] := by
  obtain ⟨test,table⟩ := Bool.and_eq_true_iff.mp ok
  rw [checkProgressFork_sound table reach current school events]
  cases f : Generated.program.fetch pos with
  | none => simp [f] at test
  | some ins =>
    cases h : ins.op <;> simp [f,h] at test
    obtain ⟨ne,rfl⟩ := test
    simp only [transition,atTest,f,Option.bind_eq_bind,Option.some_bind,h,execute,Option.pure_def]
    split <;> simp [ne]

end Clannad.Verify.Planner
