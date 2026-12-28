import Clannad.GlobalInvariants

namespace Clannad.Verify

/-- After a write, execution stays in the terminal region or its helpers
until title resets the volatile bank. A helper may return only with a
protected continuation underneath it. -/
structure Fence where
  terminal : Cursor → Bool
  helper : Nat → Bool
  jumps : Bool := false

namespace Fence
open GlobalInvariants
variable (q : Fence)

private def sealedStack : List Cursor → Prop
  | [] => False
  | c::ks => q.terminal c = true ∨ (q.helper c.scene = true ∧ sealedStack ks)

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

variable {p : Program} {s t : State} {c : Cursor} {a : Action}

private theorem move {d : Cursor} (h : q.sealedStack (c::s.stack))
    (ok : q.stays c d = true) : q.sealedStack (d::s.stack) := by
  rw [sealedStack] at h ⊢
  simp only [stays,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ok.imp_right fun ⟨no,helper⟩ => ⟨helper,(h.resolve_left (by simp [no])).2⟩

def Trapped (s : State) := ∃ c, s.cursor = some c ∧ q.sealedStack (c::s.stack)

private def legal (c : Cursor) (op : Op) :=
  !(q.terminal c || q.helper c.scene) || q.confined c op

private theorem confined_step {op : Op}
    (h : q.sealedStack (c::s.stack)) (allowed : q.legal c op = true)
    (run : execute p s c op a = some t) : q.Trapped t ∨ t = title p s := by
  have exit : q.Trapped (title p s) ∨ title p s = title p s := .inr rfl
  have allowed : q.confined c op = true := by
    simp only [legal,Bool.or_eq_true] at allowed
    exact allowed.resolve_left (by rw [sealedStack] at h; rcases h with l | ⟨u,_⟩ <;> simp_all)
  revert allowed
  apply execute_cases (motive := fun o _ u => q.confined c o = true → q.Trapped u ∨ u = title p s) run <;> intros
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

def check (p : Program) :=
  checkProgramAt p (fun sc pc i => q.legal ⟨sc,pc⟩ i.op)
    (fun sc b n => (List.range' b n).all fun pc => q.legal ⟨sc,pc⟩ (.nar none))

theorem trapped (h : s.cursor = some c) (inside : q.terminal c = true) : q.Trapped s :=
  ⟨c,h,by rw [sealedStack]; exact .inl inside⟩

theorem outside (h : s.cursor = some c) (early : q.terminal c = false)
    (main : q.helper c.scene = false) : ¬ q.Trapped s := by
  rintro ⟨d,pos,stack⟩
  cases Option.some.inj (pos.symm.trans h)
  simp [sealedStack,early,main] at stack

theorem check_sound (ok : q.check p = true) (pre : q.Trapped s) (step : Step p s t) :
    q.Trapped t ∨ t = title p s := by
  obtain ⟨c,pos,stack⟩ := pre
  obtain ⟨a,move⟩ := step
  cases f : p.fetch c <;> simp [transition,pos,f] at move
  exact q.confined_step stack (checkProgramAt_sound ok (by
    intro sc b n pc all lo hi _ _
    exact List.all_eq_true.mp all pc (by simp; omega)) f) move

end Fence

structure FreshFlag extends Fence where
  index : Nat
  writer : Cursor → Bool
  value : Expr := .lit 1

namespace FreshFlag
open GlobalInvariants
variable (q : FreshFlag) {p : Program} {s t : State} {c : Cursor}

private def key := Slot.mk .f q.index

private def Safe (s : State) :=
  q.Trapped s ∨ s.regs.read q.key = 0

private def legal (sc pc : Nat) (op : Op) :=
  let c := Cursor.mk sc pc
  (op.destination != some q.key ||
    (q.writer c && op == .set q.key q.value && q.terminal ⟨sc,pc+1⟩)) &&
  q.toFence.legal c op

def check (p : Program) :=
  p.mode.bank == .g && checkProgramAt p (fun sc pc i => q.legal sc pc i.op)
    (fun sc b n => (List.range' b n).all fun pc => q.legal sc pc (.nar none))

private theorem title_zero (mode : p.mode.bank = .g) :
    (title p s).regs.read q.key = 0 := by
  have ne : q.key ≠ p.mode := by intro eq; rw [← eq] at mode; contradiction
  simp only [title,titleUpdate_read_ne ne]
  rw [Store.read,Store.lookupFilter s.regs (·.bank == .g) q.key]; rfl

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
      exact (q.toFence.confined_step stack law.2 move).imp_right (by rintro rfl; exact q.title_zero (eq_of_beq mode))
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
      left; refine ⟨_,rfl,?_⟩; rw [Fence.sealedStack]; exact .inl late

theorem zero {names : NameMode} (ok : q.check p = true)
    (reach : Reachable p {names} s) (pos : s.cursor = some c)
    (early : q.terminal c = false) (main : q.helper c.scene = false) :
    s.regs.read ⟨.f,q.index⟩ = 0 := by
  rcases reach.invariant (P := q.Safe) (fun _ _ => q.preserve ok) (.inr rfl) with ⟨d,cur,h⟩ | z
  · simp [pos] at cur
    subst d
    simp [Fence.sealedStack,early,main] at h
  · exact z

end FreshFlag
end Clannad.Verify
