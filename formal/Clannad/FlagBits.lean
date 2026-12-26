import Clannad.Semantics

namespace Clannad.FlagBits

variable (watched : Slot → Bool)

private def legal : Op → Bool
  | .set k e => !watched k || (match e with
      | .lit n => n == 0 || n == 1
      | .read src => watched src
      | _ => false)
  | .menu k _ | .dialog k | .nameCheck k .. => !watched k
  | _ => true

def Bits (r : Store) := ∀ k, watched k = true → r.read k = 0 ∨ r.read k = 1

variable {watched}

private theorem writing {r : Store} {k : Slot} {n : Int} (h : Bits watched r)
    (ok : watched k = true → n = 0 ∨ n = 1) : Bits watched (r.write k n) := by
  intro j mem; rw [Store.read_write]; split <;> subst_vars <;> first | exact ok mem | exact h _ mem

private theorem assign {r : Store} {k : Slot} {e : Expr} (h : Bits watched r)
    (ok : legal watched (.set k e) = true) : Bits watched (r.write k (e.eval r)) := by
  apply writing h
  intro mem
  cases e <;> simp [legal,mem,Expr.eval] at ok ⊢
  · exact ok
  · exact h _ ok

private theorem reset {r : Store} (h : Bits watched r) : Bits watched (r.filter (·.1.bank == .g)) := by
  intro k mem
  by_cases hg : k.bank == .g
  · simpa only [Store.read,Store.lookupFilter r (·.bank == .g) k,hg,if_true] using h k mem
  · simp only [Store.read,Store.lookupFilter r (·.bank == .g) k,hg,Bool.false_eq_true,if_false,Option.getD_none,true_or]

private theorem other {r : Store} {k : Slot} (h : Bits watched r) (off : (!watched k) = true)
    (n : Int) : Bits watched (r.write k n) := writing h fun on => by simp [on] at off

private theorem atTitle {p : Program} {s : State} (off : (!watched p.mode) = true)
    (h : Bits watched s.regs) : Bits watched (title p s).regs := by
  simp only [title,titleUpdate,← Array.foldl_toList]
  generalize p.promotions.toList = ps
  have init := reset h
  generalize s.regs.filter (·.1.bank == .g) = regs at *
  induction ps generalizing regs <;> simp only [List.foldl_cons,List.foldl_nil]
  · exact init
  · apply_assumption; split <;> first | exact init | exact other init off _

variable (watched)

def audit (p : Program) := !watched p.mode && p.checkExplicit (legal watched ·.op)

variable {watched}

theorem binary {p : Program} {names : NameMode} {s : State}
    (ok : audit watched p = true) (reach : Reachable p {names} s) : Bits watched s.regs := by
  refine reach.invariant (P := fun t => Bits watched t.regs) ?_ (fun _ _ => .inl rfl)
  obtain ⟨off,code⟩ := Bool.and_eq_true_iff.mp ok
  rintro t u ⟨a,act⟩ h
  cases pos : t.cursor with
  | none =>
    cases a <;> simp [transition,pos,enterTitle] at act
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at act
    split at act <;> cases act <;> exact reset h
  | some c =>
    cases f : p.fetch c <;> simp [transition,pos,f] at act
    have pass := Program.checkExplicit_sound code (fun _ _ => rfl) f
    have exit := atTitle off h
    revert pass
    apply execute_cases (motive := fun op _ v => legal watched op = true → Bits watched v.regs) act <;> intros
    all_goals first
      | exact h
      | exact exit
      | apply assign h; assumption
      | apply other h; assumption
      | split <;> first | exact h | exact exit

end Clannad.FlagBits
