import Clannad.TitleCertificate
import Clannad.TitleWitness
namespace Clannad.TitleGuards
namespace Diagram

private theorem eval_bool (d : Diagram) (ok : d.Valid) {r : Nat} (hr : r < d.size)
    {xs : List Bool} (le : (d.nodes r).level ≤ xs.length) : eval d.nodes xs r < 2 := by
  induction xs generalizing r with
  | nil =>
    have h := ok.nodes r hr
    simp [nodeOk,show (d.nodes r).level = 0 by simpa using le] at h
    exact h.2
  | cons b xs ih =>
    have h := ok.nodes r hr
    rw [List.length_cons] at le
    by_cases e : (d.nodes r).level = xs.length+1
    · simp [nodeOk,ordered,e] at h
      cases b <;> simp [eval,branch,e] <;> apply ih <;> omega
    · rw [eval]
      have ne : branch d.nodes (xs.length+1) b r = r := by simp [branch,e]
      rw [ne]
      exact ih hr (by omega)

theorem signature_bit (d : Diagram) (ok : d.Valid) {rs : List Nat} {xs : List Bool}
    (len : xs.length = d.width) (valid : ∀ r ∈ rs, r < d.size)
    {i r : Nat} (atRoot : rs[i]? = some r) :
    (signature d.nodes xs rs).testBit i = true ↔ eval d.nodes xs r = 1 := by
  induction rs generalizing i with
  | nil => simp at atRoot
  | cons a tail ih =>
    have ha := valid a (by simp)
    have wf := ok.nodes a ha
    simp only [nodeOk,ordered,Bool.and_eq_true,decide_eq_true_eq] at wf
    have small := d.eval_bool ok ha (xs := xs) (len ▸ wf.1.1)
    change (eval d.nodes xs a + 2 * signature d.nodes xs tail).testBit i = true ↔ _
    cases i with
    | zero =>
      simp at atRoot
      subst r
      rw [Nat.testBit_zero, decide_eq_true_eq]
      omega
    | succ i =>
      simp at atRoot
      rw [Nat.testBit_succ,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt small,Nat.zero_add]
      exact ih (fun r m => valid r (List.mem_cons_of_mem a m)) atRoot

end Diagram
end Clannad.TitleGuards

namespace Clannad.TitleGuards.Steam

/-- One Boolean column per guard root, restricted to feasible signatures. -/
def columns := (List.range guardRoots.length).map fun i =>
  signatures.map fun v => v.testBit i

def inventory : Bool :=
  layoutOk fields && fields.length == 76 && diagram.width == 96 &&
  sites.length == 310 &&
  (sites.map (fun s => (s.1,s.2.1))).eraseDups.length == sites.length &&
  (sites.map (·.2.2)).eraseDups == guardRoots && guardRoots.length == 11 &&
  signatures.length == 42 && signatures.eraseDups.length == signatures.length &&
  columns.eraseDups.length == 8

private theorem fact :
    inventory = true ∧
    (diagram.rows root).title = 31205 ∧
    diagram.roots (diagram.rows root).guards = guardRoots ∧
    (diagram.rows root).mask = imageMask signatures ∧
    representatives.map Prod.fst = signatures := by decide +kernel

/-- The stored default-name title relation is the evidence boundary.
    Every output is witnessed by an encodable input. A signature states
    which sites are individually possible before the next title return.
    It says nothing about a shared play, custom names or future returns. -/
theorem title_guard_quotient :
    inventory = true ∧ ∀ v, v ∈ signatures ↔
      ∃ w, accept w = true ∧ signature diagram.nodes (input w) guardRoots = v := by
  obtain ⟨inv,rootId,vector,mask,reps⟩ := fact
  refine ⟨inv,?_⟩
  intro v
  constructor
  · intro mem
    rw [← reps] at mem
    obtain ⟨⟨u,w⟩,present,rfl⟩ := List.mem_map.mp mem
    have h := List.all_eq_true.mp witnesses _ present
    simp only [witnessOk,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨w,h⟩
  · rintro ⟨w,accepted,sig⟩
    have h := diagram.joint_eval_iff valid (j := root) (by decide) v
    rw [mask, imageMask_spec, rootId, Diagram.feasible, vector] at h
    simp only [accept,Bool.and_eq_true,beq_iff_eq] at accepted
    exact h.mpr ⟨input w,by simp [input],accepted.2,sig⟩

/-- Bit i reads the i-th guard column in the site's original root order. -/
theorem guard_bit {i r : Nat} (h : guardRoots[i]? = some r) (w : Nat) :
    (signature diagram.nodes (input w) guardRoots).testBit i = true ↔
      eval diagram.nodes (input w) r = 1 := by
  apply diagram.signature_bit valid (by simp [input]) _ h
  intro r hr
  have all : guardRoots.all (fun i => i < diagram.size) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all r hr)

end Clannad.TitleGuards.Steam
