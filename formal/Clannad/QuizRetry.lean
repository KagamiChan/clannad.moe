import Clannad.Quiz
import Clannad.EntryReplay

namespace Clannad.Verify.Quiz
open Generated GlobalInvariants EntryBound.Linear LinearReplay

set_option maxRecDepth 100000

theorem generated_bridge : bridge program = true := by decide +kernel

theorem title_pair {names : NameMode} {s : State} (reach : Reachable program {names} s)
    (idle : s.cursor = none) : s.regs.read ⟨.g,13⟩ = s.regs.read ⟨.g,109⟩ :=
  title_flags generated_bridge generated_checkMonotone reach idle

-- Only the scene views are reused. Both concrete runs start at their own
-- title store and independently validate every move on the actual program.
private def views : List (SceneView program) := Unlock.g13.parts.filterMap fun
  | .enter _ => none
  | .scene v _ => some v

private noncomputable def trip (s : State) (bits : Nat) :=
  (run machine views ((transition program s (.enter 0)).getD s) bits).1

private theorem trip_sound (s : State) (bits : Nat)
    (entry : (transition program s (.enter 0)).isSome = true) :
    Reachable program s (trip s bits) := by
  have denseViews : (views.all fun v => dense v.code) = true := by decide +kernel
  obtain ⟨u,h⟩ := Option.isSome_iff_exists.mp entry
  obtain ⟨_,path,_⟩ := run_safe valid views denseViews u bits
  unfold trip
  rw [h]
  exact .cons (.act _ h) (replay_sound path)

/-- All-zero inputs clear the route. On re-entry the first 26 answers
are zero. An out-of-range digit stops the interpreter before the quiz,
without issuing any VM action at that prompt. -/
theorem reentry : ∃ t s, Reachable program {} t ∧ t.cursor = none ∧
    snapshot t = (1,1,2) ∧ Reachable program t s ∧
    s.cursor = some ⟨7500,416⟩ ∧ snapshot s = snapshot t := by
  refine ⟨trip {} 0,trip (trip {} 0) (15*16^26),trip_sound _ _ (by decide +kernel),?_,?_,
    trip_sound _ _ (by decide +kernel),?_,?_⟩ <;> decide +kernel

theorem retry (ok : check program = true) :
    ∃ t s u v, Reachable program {} t ∧ t.cursor = none ∧ snapshot t = (1,1,2) ∧
      Reachable program t s ∧ s.cursor = some ⟨7500,416⟩ ∧ snapshot s = snapshot t ∧
      Plays program s (picks 0 0 1) u ∧ u.cursor = some ⟨7500,1489⟩ ∧
      Settlement program u v ∧ v.cursor = none ∧ snapshot v = snapshot t := by
  obtain ⟨t,s,first,idle,has,again,pos,keep⟩ := reentry
  obtain ⟨u,v,path,bad,tail,eq⟩ := durable ok generated_bridge generated_checkMonotone
    (first.trans again) pos 0 0 1
  exact ⟨t,s,u,v,first,idle,has,again,pos,keep,path,bad,tail,tail.idle,eq.trans keep⟩

end Clannad.Verify.Quiz
