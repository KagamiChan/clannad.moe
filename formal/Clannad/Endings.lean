import Clannad.EndingBinding
import Clannad.Farkas
import Clannad.Generated.EndingCertificate
import Clannad.Generated.EndingSegments
import Clannad.Presentation
import Clannad.Unlock

namespace Clannad.Ending
open Clannad.Generated

/-- The test expression at a real branch, evaluated on the same ending signature. -/
def guardAt (pc : Nat) (r : Store) : Bool :=
  match program.fetch ⟨444,pc⟩ with
  | some ⟨_,.test e _⟩ => e.eval r != 0
  | _ => false

/-- Simultaneously taking both optional monologue guards would require
d + e ≤ 1, -d ≤ -1, -e ≤ -1. Adding the rows yields 0 ≤ -1. -/
def monologueRows : List Farkas.Row :=
  [⟨[1,1],1⟩, ⟨[-1,0],-1⟩, ⟨[0,-1],-1⟩]

theorem exclusive_monologues {names : NameMode} {s : State} {pc : Nat}
    (reachable : Reachable program {names} s) (atEnd : s.cursor = some ⟨444,pc⟩) :
    ¬ (guardAt 37 s.regs = true ∧ guardAt 41 s.regs = true) := by
  have ky : program.fetch ⟨444,37⟩ =
      some ⟨77,.test (.bin .eq (.read ⟨.f,307⟩) (.lit 1)) 41⟩ := rfl
  have ka : program.fetch ⟨444,41⟩ =
      some ⟨82,.test (.bin .eq (.read ⟨.f,321⟩) (.lit 1)) 45⟩ := rfl
  have poly := GeneratedCertificate.partition names reachable atEnd
  simp only [seven, decide_eq_true_eq] at poly
  have limit := poly.2.2.2.2.2.2
  rw [read_sig (by decide), read_sig (by decide)] at limit
  intro pair
  simp [guardAt, ky, ka, Expr.eval, truth] at pair
  apply Farkas.refute (rows := monologueRows) (ns := [1,1,1]) (by decide)
    [s.regs.read ⟨.f,307⟩,s.regs.read ⟨.f,321⟩]
  simp only [monologueRows, List.forall_mem_cons, List.not_mem_nil, false_implies,
    forall_const, and_true, Farkas.Row.holds, Farkas.dot]
  exact ⟨by simpa using limit, by simp [pair.1], by simp [pair.2], fun _ => trivial⟩

theorem all_presentations {names : NameMode} {s : State} {xs : List Instr}
    (reachable : Reachable program {names} s) (atStart : s.cursor = some ⟨444,0⟩)
    (played : Presentation program s xs) : xs ∈ templates := by
  obtain ⟨ys,member,matching⟩ := complete_template atStart (GeneratedCertificate.partition names reachable atStart)
  rwa [Presentation.unique played matching]

open Segment EndingSegments

private theorem checked_inputs :
    endings.all (fun seg => seg.input.all fun kv => Store.read [] kv.1 == kv.2) = true := by decide +kernel

private theorem checked_starts :
    endings.all (fun seg => seg.exit.state.cursor == some ⟨444,0⟩) = true := by decide +kernel

private theorem checked_renderings :
    (endings.map (fun seg => render scene444.stream seg.exit.state.regs 0 100) == templates.map some) = true := by
  decide +kernel

theorem every_presentation_reachable {xs : List Instr} (mem : xs ∈ templates) :
    ∃ s, Reachable program ({} : State) s ∧ s.cursor = some ⟨444,0⟩ ∧ Presentation program s xs := by
  have m := List.mem_map_of_mem (f := some) mem
  rw [← eq_of_beq checked_renderings] at m
  obtain ⟨seg,hs,rendered⟩ := List.mem_map.mp m
  obtain ⟨s,reach,ctrl,frame⟩ := seg.sound [] (accepts_of_all (List.all_eq_true.mp checked_inputs _ hs))
    {} (title_start [] seg.input)
  have start := (congrArg State.cursor ctrl).trans (eq_of_beq (List.all_eq_true.mp checked_starts _ hs))
  refine ⟨s,reach,start,render_sound (p := program) view444.lookup start ?_ rendered⟩
  intro k hk
  have localFlag : localSlot k = true := List.all_eq_true.mp (show flags.all localSlot = true by decide) k hk
  simp [frame k,covered,localFlag]

theorem afterStory_reached : ∃ s, Reachable program ({} : State) s ∧ s.cursor = some ⟨6800,1⟩ :=
  Unlock.fresh

/-- The checked card identifies precisely the complete presentation within
its chapter, for every history reaching the common ending. -/
theorem binding_correct {names : NameMode} {s : State} {xs : List Instr} {gate : Expr}
    {cue : Instr} {o : Observation} {route : Binding.Scope}
    (ok : Binding.check o route gate xs cue = true)
    (reach : Reachable program {names} s) (start : s.cursor = some ⟨444,0⟩) :
    Binding.Correct s o route xs cue :=
  Binding.check_sound ok start (GeneratedCertificate.partition names reach start)

end Clannad.Ending
