import Clannad.GlobalInvariants
import Clannad.Guide

namespace Clannad.Verify.SaveProgress
open GlobalInvariants Guide

/-- Compare multisets: source order is editorial, but a duplicate would
count the same persistent bit twice. -/
private theorem total_eq {xs ys : List Nat} (h : xs.Perm ys) (r : Store) :
    flagSum xs r = flagSum ys r := by
  induction h <;> simp_all [flagSum] <;> omega

/-- Saturating a sum of binary save slots is equivalent to owning every
declared item, even if the declaration order changes. -/
private theorem saturated {xs : List Nat} {r : Store}
    (bits : ∀ i ∈ xs, r.read ⟨.g,i⟩ = 0 ∨ r.read ⟨.g,i⟩ = 1) :
    flagSum xs r = Int.ofNat xs.length ↔ ∀ i ∈ xs, r.read ⟨.g,i⟩ = 1 := by
  refine ⟨?_,flagSum_of_all_one⟩
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.forall_mem_cons,flagSum,List.length_cons] at bits ⊢
    have := flagSum_bounds bits.2
    have succ : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := rfl
    exact fun _ => ⟨by omega,ih bits.2 (by omega)⟩

variable {p : Program} {s : State} {names : NameMode}

def gains (rows : Array SaveClear) :=
  (rows.toList.filter (·.kind == .orb)).map (·.flag)

def spends (rows : Array SaveClear) :=
  rows.toList.filter (·.kind == .spend)

def checkOrbs (p : Program) (rows : Array SaveClear) :=
  decide ((gains rows).Perm orbFlags) &&
    (match spends rows with
    | [b] => b.flag == 32 && b.requires == some 2 &&
        decide ((b.enables.getD #[]).toList.Perm [10,33])
    | _ => false) && checkLightOrbs p

/-- Conservation includes the gap between writing a source bit and
updating G[0]. The spend and both dependencies refer to the actual
declaration, including at interrupt and re-entry boundaries. -/
theorem checkOrbs_sound {rows : Array SaveClear} (ok : checkOrbs p rows = true)
    (reach : Reachable p {names} s) :
    ∃ b req, spends rows = [b] ∧ b.requires = some req ∧
      (s.regs.read ⟨.g,b.flag⟩ = 1 → s.regs.read ⟨.g,req⟩ = 1) ∧
      (∀ i ∈ (b.enables.getD #[]).toList, s.regs.read ⟨.g,i⟩ = 1 →
        s.regs.read ⟨.g,b.flag⟩ = 1) ∧
      s.regs.read ⟨.g,0⟩ + orbPending s.cursor =
        flagSum (gains rows) s.regs - s.regs.read ⟨.g,b.flag⟩ ∧
      (s.regs.read ⟨.g,0⟩ = 13 ↔ orbPending s.cursor = 0 ∧
        ∀ i ∈ gains rows, s.regs.read ⟨.g,i⟩ = 1) := by
  simp only [checkOrbs,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨perm,h⟩,vm⟩ := ok
  split at h <;> try contradiction
  rename_i b one
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have inv := checkLightOrbs_sound vm names reach
  refine ⟨b,2,one,h.1.2,?_⟩
  rw [h.1.1,total_eq perm]
  refine ⟨inv.spendReqFuko,?_,inv.eq,?_⟩
  · intro i hi
    have mem := h.2.subset hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact inv.wish10ReqSpend
    · exact inv.wish33ReqSpend
  constructor
  · intro full
    obtain ⟨_,stable,all⟩ := lightOrbs_at_13_gen vm reach full
    exact ⟨stable,fun _ m => all _ (perm.subset m)⟩
  · rintro ⟨stable,all⟩
    have every : ∀ i ∈ orbFlags, s.regs.read ⟨.g,i⟩ = 1 := fun _ m => all _ (perm.symm.subset m)
    have eq := inv.eq
    rw [stable,flagSum_of_all_one every,inv.wish10ReqSpend (every 10 (by decide))] at eq
    simpa only [Int.add_zero] using eq

def contributors (rows : Array SteamAchievement) :=
  (rows.toList.filter (·.kind != .allAchievements)).map (·.flag)

def aggregate (rows : Array SteamAchievement) :=
  (rows.toList.filter (·.kind == .allAchievements)).map (·.flag)

def checkAggregate (p : Program) (rows : Array SteamAchievement) :=
  aggregate rows == [102] && decide ((contributors rows).Perm ach21Flags) &&
    checkAchievements p

/-- Count exactly the declared non-aggregate achievements. The aggregate
bit is equivalent to their conjunction outside the two update windows,
in particular at every title state. -/
theorem checkAggregate_sound {rows : Array SteamAchievement}
    (ok : checkAggregate p rows = true) (reach : Reachable p {names} s) :
    ∃ f, aggregate rows = [f] ∧
      s.regs.read ⟨.g,123⟩ + (if isAchPending s.cursor then 1 else 0) =
        flagSum (contributors rows) s.regs ∧
      (isAchPending s.cursor = false → isPlatPending s.cursor = false →
        (s.regs.read ⟨.g,f⟩ = 1 ↔ ∀ i ∈ contributors rows, s.regs.read ⟨.g,i⟩ = 1)) := by
  simp only [checkAggregate,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨agg,perm⟩,vm⟩ := ok
  have inv := checkAchievements_sound vm names reach
  have eq := inv.eq.trans (total_eq perm s.regs).symm
  refine ⟨102,agg,eq,?_⟩
  intro counted settled
  simp only [counted,Bool.false_eq_true,↓reduceIte,Int.add_zero] at eq
  have mono : checkMonotone p = true := by
    simp only [checkAchievements,Bool.and_eq_true] at vm
    exact vm.1.1.1
  have slots : ∀ i ∈ ach21Flags, isMonotoneSlot ⟨.g,i⟩ = true := by decide
  have bits := saturated (xs := contributors rows) (r := s.regs) fun i m =>
    (checkMonotone_sound mono).2 names reach _ (slots i (perm.subset m))
  rw [perm.length_eq,← eq] at bits
  exact Iff.trans ⟨inv.platImp,inv.platComplete counted settled⟩ bits

end Clannad.Verify.SaveProgress
