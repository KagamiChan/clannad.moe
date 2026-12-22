import Clannad.EndingCard
import Clannad.ProgramIndex

namespace Clannad.Ending
open Clannad.Generated

def templates : List (List Instr) := templatesFor scene444.stream

private def checkDistinctTemplates : Bool :=
  let ts := templates
  ts.length == 7 && ts.Pairwise (· != ·)

private theorem distinct_templates_bool : checkDistinctTemplates = true := by decide +kernel

theorem distinct_templates : templates.length = 7 ∧ templates.Pairwise (· ≠ ·) := by
  have h := distinct_templates_bool
  simp only [checkDistinctTemplates, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.pairwise_iff_getElem] at h ⊢
  refine ⟨h.1, fun i j hi hj hlt => ?_⟩
  have := h.2 i j hi hj hlt
  simpa using this

private theorem models_covered :
    let ts := templates
    models.all (fun m => (render scene444.stream m 0 100).any (fun xs => ts.contains xs)) = true := by
  decide +kernel

private theorem agree_on {r m : Store} (xs : List Slot) (h : xs.map r.read = xs.map m.read) :
    ∀ k ∈ xs, r.read k = m.read k := by
  induction xs with
  | nil => simp
  | cons k more ih =>
    simp only [List.map_cons,List.cons.injEq] at h
    simpa using And.intro h.1 (ih h.2)

private theorem source444 (pc : Nat) : program.fetch ⟨444,pc⟩ = scene444.stream.fetch pc :=
  view444.lookup pc

theorem render_at_entry {s : State} {xs : List Instr} (cur : s.cursor = some ⟨444,0⟩)
    (ok : render scene444.stream s.regs 0 100 = some xs) : Presentation program s xs :=
  render_sound source444 cur (fun _ _ => rfl) ok

def checkEndingCard (s : State) (xs : List Instr) (source : Instr) :=
  checkEndingCardCode scene444.stream s xs source

theorem checkEndingCard_sound {s : State} {xs : List Instr} {source : Instr}
    (h : checkEndingCard s xs source = true) :
    source ∈ xs ∧ Presentation program s xs := by
  simp only [checkEndingCard,checkEndingCardCode,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at h
  exact ⟨h.1.2,render_at_entry h.1.1 h.2⟩

theorem complete_template {s : State} (cur : s.cursor = some ⟨444,0⟩) (legal : seven (signature s.regs) = true) :
    ∃ xs ∈ templates, Presentation program s xs := by
  have covered : flags.map (signature s.regs).read ∈ models.map (fun m => flags.map m.read) :=
    List.contains_iff_mem.mp legal
  obtain ⟨m,mem,equal⟩ := List.mem_map.mp covered
  have ag := agree_on flags equal.symm
  have ok := List.all_eq_true.mp models_covered m mem
  cases result : render scene444.stream m 0 100 with
  | none => simp [result] at ok
  | some xs =>
    refine ⟨xs,by simpa [result] using ok,render_sound source444 cur ?_ result⟩
    intro k hk
    have bound : relevant k = true := by
      simp [flags] at hk
      rcases hk with h|h|h|h|h <;> subst k <;> decide
    exact (read_sig bound).symm.trans (ag k hk)

end Clannad.Ending
