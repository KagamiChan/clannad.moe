import Clannad.EndingFlow
import Clannad.GlobalInvariants
import Clannad.Replay

namespace Clannad.RapCounter
open GlobalInvariants

def slot : Slot := ⟨.g,20⟩
def inc : Cursor := ⟨415,182⟩
private def test : Cursor := ⟨415,183⟩
private def reset : Cursor := ⟨415,184⟩
private def stop : Cursor := ⟨415,185⟩
private def add := Op.set slot (.bin .add (.read slot) (.lit 1))
private def wrap := Op.test (.bin .eq (.read slot) (.lit 8)) stop.pc
private def one := Op.set slot (.lit 1)

private def legal (sc pc : Nat) (i : Instr) :=
  i.op.destination != some slot || (sc == 415 &&
    ((pc == 145 && i.op == one) || pc == 182 || pc == 184))

def check (p : Program) :=
  slot != p.mode && checkProgramAt p legal (fun _ _ _ => true) &&
  (p.fetch inc).map Instr.op == some add &&
  (p.fetch test).map Instr.op == some wrap &&
  (p.fetch reset).map Instr.op == some one

variable {p : Program} {s t : State} {a : Action}

private theorem frame (ok : check p = true) (move : transition p s a = some t)
    (away : s.cursor ≠ some inc) (off : s.cursor ≠ some reset) :
    t.regs.read slot = s.regs.read slot ∨ t.regs.read slot = 1 := by
  simp only [check,Bool.and_eq_true,bne_iff_ne] at ok
  obtain ⟨mode,scan⟩ := ok.1.1.1
  have exit : (title p s).regs.read slot = s.regs.read slot := by
    simp only [title,titleUpdate_read_ne mode]; exact Store.read_persistent _ _
  cases cur : s.cursor with
  | none =>
    cases a <;> simp [transition,cur,enterTitle] at move
    rename_i i
    cases f : p.entries[i]? <;> simp [f,guard] at move
    split at move <;> cases move
    exact .inl (Store.read_persistent _ _)
  | some c =>
    cases f : p.fetch c <;> simp [transition,cur,f] at move
    rename_i i
    have h := checkProgramAt_sound scan (fun _ _ _ _ _ _ _ _ _ => rfl) f
    have safe : i.op.destination ≠ some slot ∨ i.op = one := by
      simp only [legal,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at h
      simp [cur,inc,reset] at away off
      rcases h with ne | ⟨sc,((⟨_,eq⟩ | pc) | pc)⟩
      · exact .inl ne
      · exact .inr eq
      · exact False.elim (away (by cases c; simp_all))
      · exact False.elim (off (by cases c; simp_all))
    revert safe
    apply execute_cases (motive := fun op _ v => op.destination ≠ some slot ∨ op = one →
      v.regs.read slot = s.regs.read slot ∨ v.regs.read slot = 1) move <;> intros
    all_goals try first | exact .inl rfl | exact .inl exit | split <;> first | exact .inl rfl | exact .inl exit
    all_goals rename_i h
    all_goals simp [Op.destination,one] at h
    all_goals try (left; simp [Store.read_write,Ne.symm h])
    rcases h with ne | ⟨rfl,rfl⟩
    · exact .inl (by simp [Store.read_write,Ne.symm ne])
    · exact .inr (by simp [Store.read_write,Expr.eval])

private theorem layout (ok : check p = true) :
    (p.fetch inc).map Instr.op = some add ∧
    (p.fetch test).map Instr.op = some wrap ∧
    (p.fetch reset).map Instr.op = some one := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.2,ok.1.2,ok.2⟩

private def Valid (s : State) :=
  0 ≤ s.regs.read slot ∧ (s.regs.read slot ≤ 7 ∨
    (s.regs.read slot = 8 ∧ (s.cursor = some test ∨ s.cursor = some reset)))

private theorem preserve (ok : check p = true) (move : transition p s a = some t)
    (h : Valid s) : Valid t := by
  obtain ⟨i,f,op⟩ := Option.map_eq_some.mp (layout ok).1
  obtain ⟨j,g,guardOp⟩ := Option.map_eq_some.mp (layout ok).2.1
  obtain ⟨k,l,set⟩ := Option.map_eq_some.mp (layout ok).2.2
  by_cases r : s.cursor = some reset
  · cases a <;> simp [transition,r,l,set,one,execute] at move
    cases move
    simp [Valid,Store.read_write,Expr.eval]
  by_cases u : s.cursor = some inc
  · have bound : s.regs.read slot ≤ 7 := h.2.resolve_right fun e => by
      simp [u,inc,test,reset] at e
    cases a <;> simp [transition,u,f,op,add,execute] at move
    cases move
    have := h.1
    simp [Valid,inc,test,Store.read_write,Expr.eval]
    omega
  have eq := frame ok move u r
  rcases h with ⟨lo,hi | ⟨eight,pos | pos⟩⟩
  · exact ⟨by omega,.inl (by omega)⟩
  · cases a <;> simp [transition,pos,g,guardOp,wrap,execute,Expr.eval,eight,truth] at move
    cases move
    exact ⟨lo,.inr ⟨eight,.inr rfl⟩⟩
  · contradiction

/-- Eight is transient. Neither the test nor the reset accepts an interrupt. -/
theorem bounds {names : NameMode} (ok : check p = true) (reach : Reachable p {names} s) :
    0 ≤ s.regs.read slot ∧ s.regs.read slot ≤ 8 ∧
    (s.cursor ≠ some ⟨415,183⟩ → s.cursor ≠ some ⟨415,184⟩ → s.regs.read slot ≤ 7) := by
  have h := reach.invariant (P := Valid) (fun _ _ ⟨_,act⟩ => preserve ok act)
    (by exact ⟨Int.le_refl 0,.inl (show (0 : Int) ≤ 7 by decide)⟩)
  refine ⟨h.1,?_,fun ne off => h.2.resolve_right (fun e => e.2.elim ne off)⟩
  rcases h.2 with hi | ⟨hi,_⟩ <;> omega

/-- A complete complaint, with the original counter recoverable at every
message. The post-complaint interrupt instead preserves the new index. -/
inductive Complaint (p : Program) (old expected : Int) : State → Prop where
  | done {s t} : s.cursor = some ⟨415,185⟩ → s.regs.read slot = expected →
      transition p s .interrupt = some t → t.cursor = none → t.regs.read slot = expected →
      Complaint p old expected s
  | next {s t c} : s.cursor = some c → c ≠ ⟨415,185⟩ →
      (∀ serial, (p.fetch c).map Instr.op = some (.nar serial) →
        ∃ u, transition p s .interrupt = some u ∧ u.cursor = none ∧ u.regs.read slot = old) →
      transition p s .advance = some t → Complaint p old expected t → Complaint p old expected s

private def watches (advance : Bool) (k : Slot) :=
  k == slot || k == ⟨.f,801⟩ || (advance && k == ⟨.f,802⟩)

private def Same (advance : Bool) (s r : Store) :=
  ∀ k, watches advance k = true → s.read k = r.read k

private def walk (p : Program) (adv : Bool) (old expected : Int) :
    Nat → Cursor → Store → Bool
  | 0, _, _ => false
  | fuel+1, c, r =>
    let go := walk p adv old expected fuel
    let next := {c with pc := c.pc+1}
    match (p.fetch c).map Instr.op with
    | some (.nar (some _)) =>
      if c == stop then r.read slot == expected else r.read slot == old && go next r
    | some (.go pc) => c != stop && go {c with pc} r
    | some (.test e pc) => c != stop && Ending.readsOnly (watches adv) e &&
        go (if e.eval r != 0 then next else {c with pc}) r
    | some (.set k e) => c != stop && Ending.readsOnly (watches adv) e &&
        go next (r.write k (e.eval r))
    | _ => false

private theorem walk_sound {adv : Bool} {old expected : Int} {r : Store} {fuel : Nat} {c : Cursor}
    (mode : slot ≠ p.mode) (ok : walk p adv old expected fuel c r = true)
    (pos : s.cursor = some c) (on : s.syscomEnabled = true) (same : Same adv s.regs r) :
    Complaint p old expected s := by
  induction fuel generalizing s c r with
  | zero => contradiction
  | succ fuel ih =>
    simp only [walk] at ok
    split at ok <;> try contradiction
    all_goals rename_i op
    all_goals obtain ⟨i,f,eq⟩ := Option.map_eq_some.mp op
    · have back : transition p s .interrupt = some (title p s) := by
        simp [transition,pos,f,eq,execute,on,guard]
      have value : (title p s).regs.read slot = r.read slot := by
        simp only [title,titleUpdate_read_ne mode]
        exact (Store.read_persistent _ _).trans (same slot (by simp [watches]))
      split at ok
      · rename_i h
        have endVal := eq_of_beq ok
        exact .done (pos.trans (congrArg some (eq_of_beq h)))
          ((same slot (by simp [watches])).trans endVal) back rfl (value.trans endVal)
      · rename_i ne
        obtain ⟨oldVal,tail⟩ := Bool.and_eq_true_iff.mp ok
        refine .next pos (fun e => ne (by simp [e,stop]))
          (fun _ _ => ⟨_,back,rfl,value.trans (eq_of_beq oldVal)⟩) (by simp [transition,pos,f,eq,execute]; rfl) ?_
        · exact ih tail rfl on same
    all_goals simp only [Bool.and_eq_true,bne_iff_ne] at ok
    all_goals refine .next pos (by first | exact ok.1 | exact ok.1.1) (by simp [f,eq]) (by simp [transition,pos,f,eq,execute]; rfl) ?_
    · exact ih ok.2 rfl on same
    · rw [Ending.eval_eq_on_reads same ok.1.2]
      split <;> rename_i h <;> simp [h] at ok <;> exact ih ok.2 rfl on same
    · refine ih ok.2 rfl on ?_
      intro j w
      simp only [Store.read_write,Ending.eval_eq_on_reads same ok.1.2,same j w]

private def sample (n : Nat) (advance : Bool) : Store :=
  [(slot,n),(⟨.f,801⟩,truth advance),(⟨.f,802⟩,n)]

def result (maximum n : Nat) (advance : Bool) : Int :=
  if advance then if n == maximum then 1 else n+1
  else if n == 0 then 1 else n

def checkCycle (p : Program) (flag maximum : Nat) (start increment : Cursor) :=
  check p && flag == 20 && maximum == 7 && start == ⟨415,141⟩ && increment == inc &&
    (List.range (maximum+1)).all fun n => [false,true].all fun adv =>
      (adv && n == 0) || walk p adv n (result maximum n adv) 48 start (sample n adv)

/-- From the complaint boundary, both recording modes work for arbitrary
unrelated registers, names and call stacks. Only advancing needs F802. -/
theorem cycle_sound {flag maximum n : Nat} {start increment : Cursor} {adv : Bool}
    (ok : checkCycle p flag maximum start increment = true)
    (pos : s.cursor = some start) (on : s.syscomEnabled = true)
    (range : n ≤ maximum) (old : s.regs.read ⟨.g,flag⟩ = n)
    (choice : s.regs.read ⟨.f,801⟩ = truth adv)
    (version : adv = true → 0 < n ∧ s.regs.read ⟨.f,802⟩ = n) :
    Complaint p n (result maximum n adv) s := by
  simp only [checkCycle,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨h,rfl⟩,_⟩,_⟩,_⟩,rows⟩ := ok
  have mode := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1).1
  have pass := rows n (List.mem_range.mpr (by omega)) adv (by cases adv <;> simp)
  refine walk_sound (bne_iff_ne.mp mode) ((Bool.or_eq_true_iff.mp pass).resolve_left ?_) pos on ?_
  · simp only [Bool.and_eq_true,beq_iff_eq]
    exact fun e => by have := (version e.1).1; omega
  · intro k hk
    simp only [watches,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hk
    rcases hk with (rfl | rfl) | ⟨a,rfl⟩
    · exact old
    · exact choice
    · exact (version a).2

set_option maxHeartbeats 4000000 in
theorem generated : check Generated.program = true := by decide +kernel

end Clannad.RapCounter
