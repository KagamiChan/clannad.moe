import Clannad.Certificate
import Clannad.ReadFlow

namespace Steam
open Clannad Clannad.ReadFlow

/-- Entry history is supplied by the caller. Each chapter starts at PC zero. -/
structure TerminalCertificate where
  entry : Nat
  regs : Store
  visits : List Observation
  actions : List Action
  target : Cursor

def TerminalCertificate.initial (c : TerminalCertificate) : State :=
  {cursor := some ⟨c.entry, 0⟩, regs := c.regs}

def checkTerminal (p : Program) (c : TerminalCertificate) : Bool :=
  (p.fetch c.target).any (·.op == .returnmenu) &&
    (replayVisits p c.initial c.visits c.actions).any fun (s, rest) =>
      rest.isEmpty && s.cursor == some c.target && s.stack.isEmpty

private def covered (cs : List TerminalCertificate) (scene pc : Nat) (i : Instr) : Bool :=
  match i.op with
  | .returnmenu => cs.any (·.target == ⟨scene, pc⟩)
  | _ => true

/-- Check every supplied execution and require a witness at each compiled exit. -/
def checkTerminals (p : Program) (cs : List TerminalCertificate) : Bool :=
  cs.all (checkTerminal p) && p.sceneList.all fun sc =>
    allCode (covered cs sc.id) (fun _ _ => true) sc.stream 0 (limit sc.stream)

def TerminalCertificate.Valid (p : Program) (c : TerminalCertificate) : Prop :=
  (∃ line, p.fetch c.target = some ⟨line, .returnmenu⟩) ∧
  ∃ s, replayVisits p c.initial c.visits c.actions = some (s, []) ∧
    Visits p c.initial c.visits s ∧ s.cursor = some c.target ∧ s.stack = []

theorem checkTerminal_sound {p c} (ok : checkTerminal p c = true) : c.Valid p := by
  cases hit : p.fetch c.target <;> cases run : replayVisits p c.initial c.visits c.actions <;>
    simp [checkTerminal, hit, run, TerminalCertificate.Valid] at ok ⊢
  rename_i i result
  obtain ⟨op, ⟨rest, pos⟩, stack⟩ := ok
  have eq : result = (result.1, []) := congrArg (result.1, ·) rest
  exact ⟨⟨i.line, congrArg (Instr.mk i.line) op⟩, result.1, eq,
    replayVisits_sound (run.trans (congrArg some eq)), pos, stack⟩

theorem checkTerminals_sound {p cs} (ok : checkTerminals p cs = true)
    {target : Cursor} {line} (hit : p.fetch target = some ⟨line, .returnmenu⟩) :
    ∃ c ∈ cs, c.target = target ∧ c.Valid p := by
  simp only [checkTerminals, Bool.and_eq_true, List.all_eq_true] at ok
  cases found : p.sceneList.find? (·.id == target.scene) <;> simp [Program.fetch, found] at hit
  rename_i sc
  have sid : sc.id = target.scene :=
    eq_of_beq (List.find?_some (p := fun x : Scene => x.id == target.scene) found)
  have scan := ok.2 sc (List.mem_of_find?_eq_some found)
  rw [allCode_iff (by simp [covered])] at scan
  specialize scan _ (below_limit hit) _ hit
  simp [covered, sid] at scan
  exact scan.elim fun c h => ⟨c, h.1, h.2, checkTerminal_sound (ok.1 c h.1)⟩

end Steam
