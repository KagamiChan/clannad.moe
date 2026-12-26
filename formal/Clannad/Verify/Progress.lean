import Clannad.GlobalInvariants
import Clannad.CardReplay

namespace Clannad.Verify.Progress
open GlobalInvariants

/-- Split on the counter, wish expenditure and True End clear status. -/
structure Cell where
  count : Int
  spent : Int
  cleared : Int

def cells : List Cell :=
  (List.range 14).flatMap fun n =>
    if n == 13 then [⟨13,1,0⟩, ⟨13,1,1⟩] else [⟨n,0,0⟩, ⟨n,1,0⟩]

def Cell.read (w : Cell) (i : Nat) : Option Int :=
  if i = 0 then some w.count
  else if i = 32 then some w.spent
  else if i = 45 then some w.cleared
  else if i = 43 ∧ w.cleared = 1 then some 1
  else if i = 2 ∧ w.spent = 1 then some 1
  else if (i = 10 ∨ i = 33) ∧ w.spent = 0 then some 0
  else if w.count = 13 ∧ i ∈ orbFlags then some 1
  else none

def Cell.Covers (w : Cell) (r : Store) :=
  ∀ i v, w.read i = some v → r.read ⟨.g,i⟩ = v

theorem covers {p : Program} (ok : checkEndings p = true) {names : NameMode} {s : State}
    (reach : Reachable p {names} s) : ∃ w ∈ cells, w.Covers s.regs := by
  have orb : checkLightOrbs p = true := by
    simp only [checkEndings, Bool.and_eq_true] at ok
    exact ok.1.1.1.1
  have mono : checkMonotone p = true := by
    simp only [checkLightOrbs, Bool.and_eq_true] at orb
    exact orb.1.1.1
  have binary := (checkMonotone_sound mono).2 names reach
  have b32 := binary ⟨.g,32⟩ (by decide)
  have b45 := binary ⟨.g,45⟩ (by decide)
  have b10 := binary ⟨.g,10⟩ (by decide)
  have b33 := binary ⟨.g,33⟩ (by decide)
  have clear := (checkEndings_sound ok names reach).trueEndFlagReq
  have full := lightOrbs_at_13_gen orb reach
  obtain ⟨lo,hi,spend,w33,w10,top⟩ := lightOrbs_bounds_gen orb reach
  refine ⟨⟨s.regs.read ⟨.g,0⟩,s.regs.read ⟨.g,32⟩,s.regs.read ⟨.g,45⟩⟩,?_,?_⟩
  · refine List.mem_flatMap.mpr ⟨(s.regs.read ⟨.g,0⟩).toNat,List.mem_range.mpr (by omega),?_⟩
    clear full b10 b33 w10 w33 spend
    simp only [beq_iff_eq]
    split <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Cell.mk.injEq] <;> omega
  intro i v h
  simp only [Cell.read] at h
  repeat' first | split at h | contradiction
  all_goals cases h <;> try subst i <;> rfl
  all_goals rename_i cond
  · exact cond.1.symm ▸ (clear cond.2).2
  · exact cond.1.symm ▸ spend cond.2
  · rcases cond with ⟨rfl | rfl, hz⟩ <;> omega
  exact (full cond.1).2.2 i cond.2

private def Cell.eval (w : Cell) : Expr → Option Int
  | .lit n => some n
  | .read r => if r.bank = .g then w.read r.index else none
  | .bin op a b => do
    let x ← w.eval a
    let y ← w.eval b
    return (Expr.bin op (.lit x) (.lit y)).eval []

private theorem eval_sound {w : Cell} {r : Store} (cover : w.Covers r)
    {e : Expr} {v : Int} (h : w.eval e = some v) : e.eval r = v := by
  induction e generalizing v <;> simp only [Cell.eval, Option.some.injEq, bind, Option.bind_eq_some, pure] at h
  · exact h
  · rename_i slot
    split at h <;> try contradiction
    rename_i hg
    exact (show slot = ⟨.g,slot.index⟩ from by rw [← hg]) ▸ cover _ _ h
  rename_i op a b ia ib
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  cases op <;> simp only [Expr.eval, ia hx, ib hy]

private def Cell.allows (w : Cell) (test : Option (Expr × Bool)) : Bool :=
  test.all fun (e,b) => (w.eval e).all fun n => (n != 0) == b

private theorem allows_sound {w : Cell} {r : Store} (cover : w.Covers r)
    {test : Option (Expr × Bool)}
    (h : test.all (fun (e,b) => (e.eval r != 0) == b) = true) : w.allows test = true := by
  cases test <;> simp only [Cell.allows, Option.all_none, Option.all_some] at *
  rename_i t
  cases he : w.eval t.1 <;> simp only [Option.all_none, Option.all_some]
  rwa [eval_sound cover he] at h

/-- Check the actual bytecode only after the finite abstraction finds a
contradiction. Missing mappings and unknown reads cannot rule out a witness. -/
def refutes (p : Program) (sites : Array CardSite) (possible : Cell → Bool) : Bool :=
  !sites.isEmpty && !(cells.any fun w => possible w && sites.any fun g =>
    w.allows g.site.branch && w.allows g.site.scope) && checkEndings p

theorem refutes_sound {p : Program} {sites : Array CardSite} {possible : Cell → Bool}
    (h : refutes p sites possible = true) {names : NameMode} {s : State}
    (reach : Reachable p {names} s) {g : CardSite} (hg : g ∈ sites)
    {m : Choices} {a : Action} (hit : g.matches s a m = true)
    (sat : ∀ w : Cell, w.Covers s.regs → possible w = true) : False := by
  simp only [refutes, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨w,hw,cover⟩ := covers h.2 reach
  simp only [CardSite.matches, Observation.matches, Bool.and_eq_true] at hit
  apply Bool.false_ne_true (h.1.2.symm.trans ?_)
  refine List.any_eq_true.mpr ⟨w,hw,Bool.and_eq_true_iff.mpr ⟨sat w cover,?_⟩⟩
  obtain ⟨i,hi,rfl⟩ := Array.getElem_of_mem hg
  exact Array.any_eq_true.mpr ⟨i,hi,Bool.and_eq_true_iff.mpr
    ⟨allows_sound cover hit.1.1.1.2, allows_sound cover hit.1.1.2⟩⟩

end Clannad.Verify.Progress
