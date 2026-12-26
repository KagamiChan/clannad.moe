import Clannad.Semantics

namespace Clannad.Ending

/-- Uninterrupted play must finish within the bound. A save prompt allows
either answer, but there is no choice of a favorable branch or interrupt. -/
inductive Returns (p : Program) : Nat → State → Prop where
  | titleStep {n s} (step : transition p s .advance = some (title p s)) : Returns p (n+1) s
  | advance {n s t} (step : transition p s .advance = some t)
      (tail : Returns p n t) : Returns p (n+1) s
  | dialog {n s} (t : Bool → State) (step : ∀ b, transition p s (.answer b) = some (t b))
      (tail : ∀ b, Returns p n (t b)) : Returns p (n+1) s

/-- Failure on either arm invalidates the whole suffix. The payload only
records structural incidence of a card on *some* arm, not feasibility. -/
private def both : Option Bool → Option Bool → Option Bool
  | some a, some b => some (a || b)
  | _, _ => none

private def follow (next : Cursor → List Cursor → Option Bool) (c : Cursor)
    (ks : List Cursor) : Op → Option Bool
  | .returnmenu => some false
  | .set .. | .nar .. | .event .. | .syscom .. | .dialog .. => next ⟨c.scene,c.pc+1⟩ ks
  | .go j => next ⟨c.scene,j⟩ ks
  | .test _ j => both (next ⟨c.scene,c.pc+1⟩ ks) (next ⟨c.scene,j⟩ ks)
  | .jump sc j => next ⟨sc,j⟩ ks
  | .call sc j => next ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩ :: ks)
  | .ret => match ks with
    | [] => none
    | k :: tail => next k tail
  | _ => none

/-- Only pop continuations pushed since the anchor. Compare to the source
before descending so even a redirect to a different short ending fails. -/
def suffix (p source : Program) (sites : Array Cursor) :
    Nat → Cursor → List Cursor → Option Bool
  | 0, _, _ => none
  | n+1, c, ks => do
    let i ← p.fetch c
    guard (source.fetch c == some i)
    let hit ← follow (suffix p source sites n) c ks i.op
    return hit || sites.contains c

private theorem both_ok {a b} (h : (both a b).isSome = true) :
    a.isSome = true ∧ b.isSome = true := by
  cases a <;> cases b <;> simp_all [both]

theorem suffix_sound {p source : Program} {sites : Array Cursor} {n : Nat}
    {c : Cursor} {ks base : List Cursor} {s : State}
    (ok : (suffix p source sites n c ks).isSome = true)
    (pos : s.cursor = some c) (stk : s.stack = ks ++ base) : Returns p n s := by
  induction n generalizing c ks s with
  | zero => contradiction
  | succ n ih =>
    cases fetch : p.fetch c <;> simp [suffix,fetch,guard] at ok
    rename_i i
    split at ok <;> simp [failure] at ok
    cases h : follow (suffix p source sites n) c ks i.op <;> simp [h] at ok
    have pass : (follow (suffix p source sites n) c ks i.op).isSome = true := by simp [h]
    cases op : i.op <;> simp [op,follow] at pass
    case returnmenu => exact .titleStep (by simp [transition,pos,fetch,op,execute])
    case dialog r =>
      exact .dialog (fun b =>
        {s with cursor := some ⟨c.scene,c.pc+1⟩, regs := s.regs.write r (truth b)})
        (by simp [transition,pos,fetch,op,execute]) (fun _ => ih pass rfl stk)
    case ret => cases ks with
      | nil => contradiction
      | cons k tail =>
        exact .advance (t := {s with cursor := some k, stack := tail ++ base})
          (by simp [transition,pos,fetch,op,execute,stk]) (ih pass rfl rfl)
    all_goals
      have step : ∃ t, transition p s .advance = some t ∧
          ∃ d us, t.cursor = some d ∧ t.stack = us ++ base ∧
            (suffix p source sites n d us).isSome = true := by
        simp [transition,pos,fetch,op,execute,stk]
        all_goals try exact pass
        all_goals try exact ⟨_,rfl,pass⟩
        all_goals split <;> simp [both_ok pass]
      obtain ⟨t,act,d,us,cur,stack,valid⟩ := step
      exact .advance act (ih valid cur stack)

/-- All suffixes terminate. Each incoming cue must also have a structural
path to the card. Replay still checks that the actual run takes such a path. -/
def checkReturns (p source : Program) (sites cues : Array Cursor) : Bool :=
  !sites.isEmpty && (sites ++ cues).all fun c => suffix p source sites 256 c [] == some true

theorem checkReturns_sound {p source : Program} {sites cues : Array Cursor}
    (ok : checkReturns p source sites cues = true) {s : State} {c : Cursor}
    (mem : c ∈ sites ++ cues) (pos : s.cursor = some c) : Returns p 256 s := by
  simp only [checkReturns,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,beq_iff_eq] at ok
  exact suffix_sound (source := source) (sites := sites) (ks := []) (base := s.stack)
    (by rw [ok.2 c mem]; rfl) pos rfl

end Clannad.Ending
