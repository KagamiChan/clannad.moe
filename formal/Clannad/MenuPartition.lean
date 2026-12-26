import Clannad.Verify
import Clannad.Generated.Program

namespace Clannad.Verify.MenuPartition

/-! A physical prompt can be shared across chapters, dates and retry rounds.
Check the final observations after chapter qualification. Exclusivity is
over arbitrary stores, independently of which routes have replay witnesses. -/

private abbrev Fact := Slot × Int × Bool

private def facts : Expr → Bool → List Fact
  | .bin .eq (.read r) (.lit n), b => [(r,n,b)]
  | .bin .and x y, true => facts x true ++ facts y true
  | .bin .ne x (.lit 0), b => facts x b
  | .bin .eq x (.lit 0), b => facts x (!b)
  | _, _ => []

private theorem holds (s : Store) (e : Expr) (b : Bool) (h : (e.eval s != 0) = b)
    (r : Slot) (n : Int) (p : Bool) (m : (r,n,p) ∈ facts e b) : (s.read r == n) = p := by
  induction e, b using facts.induct
  all_goals rw [facts] at m <;> try assumption
  all_goals simp [Expr.eval, truth] at m h
  · rw [m.1, m.2.1, m.2.2, ← h]
    split <;> simp_all
  case case2 left right => exact m.elim (left (bne_iff_ne.mpr h.1)) (right (bne_iff_ne.mpr h.2))
  all_goals split at h <;> simp_all

private def requirements (o : Observation) :=
  o.scope.toList.flatMap fun (e,b) => facts e b

private theorem necessary {o : Observation} {s : State} {a : Action}
    (h : o.matches s a = true) {r : Slot} {n : Int} {b : Bool}
    (m : (r,n,b) ∈ requirements o) : (s.regs.read r == n) = b := by
  obtain ⟨⟨e,t⟩,he,hm⟩ := List.mem_flatMap.mp m
  have eq : o.scope = some (e,t) := Option.mem_toList.mp he
  apply holds s.regs e t _ r n b hm
  simpa [eq] using (Bool.and_eq_true_iff.mp h).2

def separate (x y : Observation) : Bool :=
  (requirements x).any fun (r,n,b) => (requirements y).any fun (k,m,d) =>
    r == k && (if b && d then n != m else n == m && b != d)

/-- Even different actions or histories cannot select two variants at this store. -/
theorem separate_sound {x y : Observation} (ok : separate x y = true)
    {s : State} {a b : Action} (hx : x.matches s a = true) (hy : y.matches s b = true) :
    False := by
  obtain ⟨⟨r,n,u⟩,mx,h⟩ := List.any_eq_true.mp ok
  obtain ⟨⟨k,m,v⟩,my,h⟩ := List.any_eq_true.mp h
  have ex := necessary hx mx
  have ey := necessary hy my
  obtain ⟨rk,h⟩ := Bool.and_eq_true_iff.mp h
  have eq : r = k := eq_of_beq rk
  subst k
  cases u <;> cases v <;> simp_all

/-- Compare the actual catalog rows, including all chapter and node scopes.
Only the selected action may differ between a prompt and its answer. -/
def aligned (pos : Cursor) (arity i : Nat) (parents answers : List Observation) : Bool :=
  i < arity && parents.all (fun o => o.cursor == pos && o.action.isNone) &&
  answers == parents.map fun o => {o with action := some (.choose i)}

theorem aligned_sound {pos : Cursor} {arity i : Nat} {parents answers : List Observation}
    (ok : aligned pos arity i parents answers = true)
    {r : Slot} {opts : Array Choice}
    (vm : (Generated.program.fetch pos).map Instr.op = some (.menu r opts))
    (width : opts.size = arity) (s : State) (j : Nat) :
    (answers.any (·.matches s (.choose j)) = true ↔
      i = j ∧ parents.any (·.matches s (.choose j)) = true ∧
      transition Generated.program s (.choose j) =
        some {s with cursor := some {pos with pc := pos.pc+1}, regs := s.regs.write r j}) := by
  simp only [aligned, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨lt,ps⟩,rfl⟩ := ok
  simp only [List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_,⟨o,mem,rfl⟩,h⟩
    obtain ⟨loc,act⟩ := ps o mem
    simp [Observation.matches,loc] at h
    refine ⟨h.1.1.2, ⟨o,mem,?_⟩, ?_⟩
    · simp [Observation.matches,loc,act,h.1.1.1,h.1.2,h.2]
    cases fetch : Generated.program.fetch pos <;> simp [fetch] at vm
    simp [transition,h.1.1.1,fetch,vm,execute,guard,width,← h.1.1.2,lt]
  · rintro ⟨rfl,⟨o,mem,h⟩,_⟩
    refine ⟨_,⟨o,mem,rfl⟩,?_⟩
    simpa [Observation.matches,(ps o mem).2] using h

def exclusive (rows : List Observation) : Bool :=
  decide (rows.Pairwise fun x y => separate x y = true)

theorem exclusive_sound {rows : List Observation} (ok : exclusive rows = true)
    (s : State) : rows.Pairwise fun x y =>
      ∀ a b, x.matches s a = true → y.matches s b = true → False :=
  (of_decide_eq_true ok : rows.Pairwise fun x y => separate x y = true).imp
    fun h _ _ => separate_sound h

end Clannad.Verify.MenuPartition
