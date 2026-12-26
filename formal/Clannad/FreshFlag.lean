import Clannad.GlobalInvariants

namespace Clannad.Verify

/-- After a write, execution stays in the terminal region or its helpers
until title resets the volatile bank. A helper may return only with a
protected continuation underneath it. -/
structure FreshFlag where
  index : Nat
  writer : Cursor → Bool
  terminal : Cursor → Bool
  helper : Nat → Bool
  jumps : Bool := false

namespace FreshFlag
open GlobalInvariants
variable (q : FreshFlag)

private def key := Slot.mk .f q.index

private def sealedStack : List Cursor → Prop
  | [] => False
  | c::ks => q.terminal c = true ∨ (q.helper c.scene = true ∧ sealedStack ks)

private def Safe (s : State) :=
  (∃ c, s.cursor = some c ∧ q.sealedStack (c::s.stack)) ∨ s.regs.read q.key = 0

private def stays (c d : Cursor) :=
  q.terminal d || (!q.terminal c && q.helper d.scene)

private def confined (c : Cursor) (op : Op) :=
  let next := {c with pc := c.pc+1}
  match op with
  | .call sc _ => q.helper sc && q.stays c next
  | .ret => !q.terminal c
  | .jump sc pc => q.jumps && q.stays c ⟨sc,pc⟩
  | .go pc => q.stays c {c with pc}
  | .test _ pc => q.stays c next && q.stays c {c with pc}
  | .returnmenu => true
  | _ => q.stays c next

private def legal (sc pc : Nat) (op : Op) :=
  let c := Cursor.mk sc pc
  (op.destination != some q.key ||
    (q.writer c && op == .set q.key (.lit 1) && q.terminal ⟨sc,pc+1⟩)) &&
  (!(q.terminal c || q.helper sc) || q.confined c op)

def check (p : Program) :=
  p.mode.bank == .g && checkProgramAt p (fun sc pc i => q.legal sc pc i.op)
    (fun sc b n => (List.range' b n).all fun pc => q.legal sc pc (.nar none))

variable {p : Program} {s t : State} {c : Cursor} {a : Action}

private theorem title_zero (mode : p.mode.bank = .g) :
    (title p s).regs.read q.key = 0 := by
  have ne : q.key ≠ p.mode := by intro eq; rw [← eq] at mode; contradiction
  simp only [title,titleUpdate_read_ne ne]
  rw [Store.read,Store.lookupFilter s.regs (·.bank == .g) q.key]; rfl

private theorem move {d : Cursor} (h : q.sealedStack (c::s.stack))
    (ok : q.stays c d = true) : q.sealedStack (d::s.stack) := by
  rw [sealedStack] at h ⊢
  simp only [stays,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ok.imp_right fun ⟨no,helper⟩ => ⟨helper,(h.resolve_left (by simp [no])).2⟩

private theorem confined_step {op : Op} (mode : p.mode.bank = .g)
    (h : q.sealedStack (c::s.stack)) (allowed : q.confined c op = true)
    (run : execute p s c op a = some t) : q.Safe t := by
  have exit : q.Safe (title p s) := .inr (q.title_zero mode)
  revert allowed
  apply execute_cases (motive := fun o _ u => q.confined c o = true → q.Safe u) run <;> intros
  all_goals try first | exact exit | exact .inl ⟨_,rfl,q.move h (by assumption)⟩
  all_goals rename_i ok
  all_goals simp only [confined,Bool.and_eq_true,Bool.not_eq_true'] at ok
  · split
    · exact .inl ⟨_,rfl,q.move h ok.1⟩
    · exact .inl ⟨_,rfl,q.move h ok.2⟩
  · exact .inl ⟨_,rfl,q.move h ok.2⟩
  · left; refine ⟨_,rfl,?_⟩; rw [sealedStack]; exact .inr ⟨ok.1,q.move h ok.2⟩
  · rw [sealedStack] at h
    have sub := (h.resolve_left (by simp [ok])).2
    split
    · exact exit
    · rename_i d ks eq
      exact .inl ⟨d,rfl,eq ▸ sub⟩

private theorem preserve (ok : q.check p = true) (step : Step p s t) (h : q.Safe s) : q.Safe t := by
  obtain ⟨a,move⟩ := step
  obtain ⟨mode,scan⟩ := Bool.and_eq_true_iff.mp ok
  cases pos : s.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at move
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at move
    split at move <;> cases move
    right
    rw [Store.read,Store.lookupFilter s.regs (·.bank == .g) q.key]; rfl
  | some c =>
    cases f : p.fetch c <;> simp [transition,pos,f] at move
    rename_i i
    have law := checkProgramAt_sound scan (by
      intro sc b n pc all lo hi _ _
      exact List.all_eq_true.mp all pc (by simp; omega)) f
    simp only [legal,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne,beq_iff_eq] at law
    rcases h with ⟨d,cur,stack⟩ | zero
    · cases Option.some.inj (cur.symm.trans pos)
      apply q.confined_step (eq_of_beq mode) stack _ move
      apply law.2.resolve_left
      rw [sealedStack] at stack
      rcases stack with l | ⟨u,_⟩ <;> simp_all
    have exit : q.Safe (title p s) := .inr (q.title_zero (eq_of_beq mode))
    rcases law.1 with ne | ⟨⟨_,op⟩,late⟩
    · revert ne
      apply execute_cases (motive := fun o _ u => o.destination ≠ some q.key → q.Safe u) move <;> intros
      all_goals try first | exact exit | exact .inr zero | split <;> first | exact exit | exact .inr zero
      all_goals rename_i ne
      all_goals simp [Op.destination] at ne
      all_goals right; simp [Store.read_write,Ne.symm ne,zero]
    · cases a <;> simp [op,execute] at move
      cases move
      left; refine ⟨_,rfl,?_⟩; rw [sealedStack]; exact .inl late

theorem zero {names : NameMode} (ok : q.check p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some c)
    (early : q.terminal c = false) (main : q.helper c.scene = false) :
    s.regs.read ⟨.f,q.index⟩ = 0 := by
  rcases reach.invariant (P := q.Safe) (fun _ _ => q.preserve ok) (.inr rfl) with ⟨d,cur,h⟩ | z
  · simp [pos] at cur
    subst d
    simp [sealedStack,early,main] at h
  · exact z

end FreshFlag
end Clannad.Verify
