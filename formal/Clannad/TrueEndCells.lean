import Clannad.TrueEnd
import Clannad.EntryReplay

namespace Clannad.Verify.TrueEnd
open GlobalInvariants

/-- Title observations form two chains joined at the final flag.
G44 and G116 may differ inside the grant block, never at title. -/
def Stable (x : Cell) :=
  0 ≤ x.finalFlag ∧ x.finalFlag ≤ x.extra ∧ x.extra ≤ 1 ∧
  x.finalFlag ≤ x.ending ∧ x.ending = x.achievement ∧ x.ending ≤ x.repeatFlag ∧ x.repeatFlag ≤ 1

private theorem Stable.ordered {x : Cell} (h : Stable x) : Ordered x := by
  unfold Stable at h; unfold Ordered; omega

private def allowed (op : Op) :=
  (match op with
    | .jump d n | .call d n => d != 6803 || n == 0
    | _ => true) && match op.destination with
    | some r => r != g 34 && r != g 43 && r != g 44 && r != g 45 && r != g 116
    | none => true

private def externalOp (sc pc : Nat) (i : Instr) : Bool :=
  if i.op.destination == some (g 34) then
    sc == 6802 && pc == 2996 && i.op == .set (g 34) (.lit 1)
  else sc == 6803 || allowed i.op

def closed (p : Program) :=
  scene p && checkProgramAt p externalOp (fun _ _ _ => true)

variable {p : Program} {s t u : State} {w : List (Nat × Cell)}

private def StackOK (s : State) := ∀ d ∈ s.stack, d.scene ≠ 6803
private def Boundary (s : State) :=
  Stable (read s.regs) ∧ (s.cursor ≠ none → StackOK s) ∧
    ∀ c, s.cursor = some c → c.scene ≠ 6803 ∨ c = here 26

private def Safe (p : Program) (s : State) :=
  Ordered (read s.regs) ∧ ∃ t w, Span p s t w ∧ Boundary t ∧ ∀ z ∈ w, Stable z.2

private theorem boundary (h : Boundary s) : Safe p s :=
  ⟨h.1.ordered,s,[],.stop _,h,by simp⟩

private theorem safe_prepend (pre : Stable (read s.regs)) (h : Span p s t w) (good : ∀ z ∈ w, Stable z.2)
    (tail : Safe p t) : Safe p s := by
  obtain ⟨_,u,v,run,last,rest⟩ := tail
  exact ⟨pre.ordered,u,w ++ v,h.trans run,last,fun z m => (List.mem_append.mp m).elim (good z) (rest z)⟩

private theorem safe32 (ok : scene p = true) (s : State) (h : Stable (read s.regs)) :
    Safe p (loc s 32) := by
  have bit : (read s.regs).achievement = 0 ∨ (read s.regs).achievement = 1 := by
    unfold Stable at h; omega
  obtain ⟨_,t,path,ret,idle,eq,_⟩ := outcome ok s bit
  have run : Span p (loc s 32) t (exits s) := by simpa using path.trans ret
  have last : Stable (read t.regs) := by
    rw [eq]; unfold Cell.finish; split <;> simp [Stable,Cell.grant,Cell.clear] at * <;> omega
  refine ⟨h.ordered,t,_,run,⟨last,by simp [idle]⟩,?_⟩
  simp [exits,windows,Stable,Cell.clear,Cell.grant] at h ⊢
  rintro a b (⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩) <;> (try simp) <;> omega

private theorem land (ok : scene p = true) (s : State) (d : Cursor)
    (h : Stable (read s.regs)) (stk : StackOK s) (edge : d.scene ≠ 6803 ∨ d.pc = 0) :
    Safe p {s with cursor := some d} := by
  by_cases e : d.scene = 6803
  · have eq : d = here 0 := by cases d; simp_all [here]
    subst d
    refine safe_prepend h (entry ok s) (by intro z hz; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz; exact h) ?_
    split
    · exact boundary ⟨h,fun _ => stk,by simp [loc]⟩
    · exact safe32 ok s h
  · exact boundary ⟨h,fun _ => stk,by simp [e]⟩

private theorem safe_title (mode : p.mode = g 1007) (h : Stable (read s.regs)) :
    Safe p (title p s) :=
  boundary ⟨by rwa [redraw mode],by simp [title]⟩

private theorem menu_step (ok : scene p = true) (s : State) (h : Stable (read s.regs))
    (stk : StackOK s) (a : Action) (step : transition p (loc s 26) a = some t) : Safe p t := by
  rw [menu ok] at step
  cases a <;> simp at step
  · obtain ⟨_,rfl⟩ := step
    exact safe_title (mode_eq ok) h
  · rename_i i
    obtain ⟨_,rfl⟩ := step
    have stable : Stable (read (chosen s i).regs) := by rwa [chosen_read]
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact safe_prepend stable (dispatch ok s).1 (by simp) (safe32 ok _ stable)
    · exact safe_prepend stable (dispatch ok s).2 (by simp)
        (boundary ⟨stable,fun _ => stk,by simp [detour]⟩)

private theorem other_step {c : Cursor} {i : Instr} {a : Action} (ok : scene p = true)
    (h : Stable (read s.regs)) (stk : StackOK s) (out : c.scene ≠ 6803)
    (law : externalOp c.scene c.pc i = true) (run : execute p s c i.op a = some t) : Safe p t := by
  simp only [externalOp,beq_eq_false_iff_ne.mpr out,Bool.false_or] at law
  split at law
  · rw [eq_of_beq (Bool.and_eq_true_iff.mp law).2] at run
    cases a <;> simp [execute] at run
    subst t
    refine land ok {s with regs := s.regs.write (g 34) 1} {c with pc := c.pc+1} ?_ stk (.inl out)
    simp [read,Stable,Store.read_write,g] at h ⊢
    omega
  · have keep (r : Slot) (v : Int) (hr : r ≠ g 34 ∧ r ≠ g 43 ∧ r ≠ g 44 ∧ r ≠ g 45 ∧ r ≠ g 116) :
        Safe p {s with cursor := some {c with pc := c.pc+1}, regs := s.regs.write r v} := by
      refine land ok {s with regs := s.regs.write r v} _ ?_ stk (.inl out)
      simp [Stable,read,Store.read_write,Ne.symm hr.1,Ne.symm hr.2.1,Ne.symm hr.2.2.1,
        Ne.symm hr.2.2.2.1,Ne.symm hr.2.2.2.2] at h ⊢
      exact h
    revert law
    apply execute_cases (motive := fun o _ u => allowed o = true → Safe p u) run <;> intros
    case returnmenu | narInterrupt | menuInterrupt => exact safe_title (mode_eq ok) h
    all_goals rename_i allow
    all_goals simp only [allowed,Op.destination,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true,
      bne_iff_ne,beq_iff_eq,and_assoc] at allow
    case set | menuChoose | dialog | nameCheck => exact keep _ _ allow
    case jump id pc => exact land ok s ⟨id,pc⟩ h stk allow.1
    case call id pc =>
      exact land ok {s with stack := {c with pc := c.pc+1}::s.stack} ⟨id,pc⟩ h
        (by simp [StackOK,out]; exact stk) allow.1
    case ret =>
      split
      · exact safe_title (mode_eq ok) h
      · rename_i d ds eq
        simp [StackOK,eq] at stk
        exact boundary ⟨h,fun _ => stk.2,by simp [stk.1]⟩
    case test => split <;> exact boundary ⟨h,fun _ => stk,by simp [out]⟩
    all_goals exact boundary ⟨h,fun _ => stk,by simp [out]⟩

private theorem boundary_step (ok : closed p = true) (pre : Boundary s) (step : Step p s t) : Safe p t := by
  obtain ⟨h,stack,pos⟩ := pre
  obtain ⟨a,go⟩ := step
  obtain ⟨localOk,scan⟩ := Bool.and_eq_true_iff.mp ok
  cases cur : s.cursor with
  | none =>
    cases a <;> simp [transition,cur,enterTitle] at go
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at go
    split at go <;> cases go
    rename_i en _
    exact land localOk {names := s.names,regs := s.regs.filter (·.1.bank == .g)} ⟨en.scene,0⟩
      (by simpa [read,g,Store.read_persistent] using h) (by simp [StackOK]) (.inr rfl)
  | some c =>
    have stk := stack (by simp [cur])
    rcases pos _ cur with out|rfl
    · cases f : p.fetch c <;> simp [transition,cur,f] at go
      exact other_step localOk h stk out (checkProgramAt_sound scan
        (by intros; simp [externalOp,allowed,Op.destination]) f) go
    · exact menu_step localOk s h stk a (by simpa [loc,← cur] using go)

private theorem safe_step (ok : closed p = true) (pre : Safe p s) (step : Step p s t) : Safe p t := by
  obtain ⟨ord,u,w,path,last,good⟩ := pre
  cases path with
  | stop => exact boundary_step ok last step
  | step _ edge keep tail =>
    obtain ⟨a,go⟩ := step
    rw [edge] at go
    split at go <;> cases go
    exact ⟨keep ord,_,_,tail,last,good⟩
  | window _ edge keep tail =>
    obtain ⟨a,go⟩ := step
    rw [edge] at go
    split at go
    · cases go
      exact ⟨keep ▸ ord,_,_,tail,last,fun z m => good z (List.mem_cons_of_mem _ m)⟩
    · split at go <;> cases go
      exact boundary ⟨good _ (List.mem_cons_self ..),by simp [title]⟩

private theorem invariant (ok : closed p = true) (names : NameMode)
    (reach : Reachable p {names} s) : Safe p s := by
  have init : Safe p {names} := boundary ⟨by change Stable (read []); simp [Stable,read,Store.read],by simp [StackOK]⟩
  exact reach.invariant (fun _ _ step h => safe_step ok h step) init

theorem vm_cells (ok : closed p = true) (names : NameMode)
    (reach : Reachable p {names} s) : Ordered (read s.regs) :=
  (invariant ok names reach).1

theorem title_cells (ok : closed p = true) (names : NameMode)
    (reach : Reachable p {names} s) (idle : s.cursor = none) : Stable (read s.regs) := by
  obtain ⟨_,t,w,path,last,_⟩ := invariant ok names reach
  cases path with
  | stop => exact last.1
  | step live => exact False.elim (live idle)
  | window pos => simp [idle] at pos

open Generated Generated.EntryWitness

/-- Split the existing campaign just after G10, before G34, or keep its
original continuation. The replay offsets are untrusted witness data. -/
private def setup (b : Bool) :=
  let xs := leg10.flatMap Block.actions
  (if b then xs else xs.take 14367 ++ [.interrupt]) ++ leg11.flatMap Block.actions

private def approach := (leg12.flatMap Block.actions).take 10643

private def sample (p : Program) (x : Cell) (actions : List Action) :=
  match replay p state10 actions with
  | none => false
  | some t => t.cursor.isNone && read t.regs == x &&
    match replay p t approach with
    | none => false
    | some u => u.cursor == some (here 0) && u.syscomEnabled && read u.regs == x

private def base (b : Bool) : Cell := ⟨if b then 1 else 0,0,0,0,0,13⟩

private def pending (p : Program) (b : Bool) :=
  match replay p state10 (setup b ++ (leg12.flatMap Block.actions).take 10852) with
  | none => false
  | some s => s.cursor == some (here 207) && read s.regs == {(base b).clear with ending := 1}

private def witnesses (p : Program) (b : Bool) :=
  let xs := setup b
  let ys := leg12.flatMap Block.actions
  let x := base b
  sample p x xs &&
  sample p x.clear (xs ++ ys.take 10731 ++ [.interrupt]) &&
  sample p x.grant (xs ++ (if b then ys.take 10858 ++ [.interrupt] else ys.take 10861)) &&
  (!b || sample p x.finish (xs ++ ys))

def check (p : Program) := closed p && pending p false && pending p true && witnesses p false && witnesses p true

def Witnessed (p : Program) (x : Cell) :=
  ∃ t u, Reachable p {} t ∧ t.cursor = none ∧ read t.regs = x ∧
    Reachable p t u ∧ u.cursor = some (here 0) ∧ u.syscomEnabled = true ∧ read u.regs = x

private theorem sample_sound {x : Cell} {xs : List Action}
    (ok : sample program x xs = true) : Witnessed program x := by
  obtain ⟨_,run,_⟩ := EntryBound.school_run
  unfold sample at ok
  cases a : replay program state10 xs <;> simp [a] at ok
  rename_i t
  cases b : replay program t approach <;> simp [b] at ok
  exact ⟨_,_,(replay_sound run).trans (replay_sound a),ok.1.1,ok.1.2,replay_sound b,
    ok.2.1.1,ok.2.1.2,ok.2.2⟩

/-- The five bits determine a title cell. The counter is a witness value,
not a uniqueness claim about other campaigns. -/
theorem feasible (ok : check program = true) (x : Cell) (h : Stable x) :
    ∃ count, Witnessed program {x with count} := by
  have family (b : Bool) : Witnessed program (base b) ∧ Witnessed program (base b).clear ∧
      Witnessed program (base b).grant ∧ (b = true → Witnessed program (base b).finish) := by
    have w : witnesses program b = true := by
      simp only [check,Bool.and_eq_true] at ok
      cases b
      · exact ok.1.2
      · exact ok.2
    simp only [witnesses,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at w
    exact ⟨sample_sound w.1.1.1,sample_sound w.1.1.2,sample_sound w.1.2,
      fun e => sample_sound (w.2.resolve_left (by simp [e]))⟩
  let b := decide (x.extra = 1)
  have extra : x.extra = (base b).extra := by
    simp [base,b]; unfold Stable at h; split <;> omega
  have liftCell (y : Cell) (w : Witnessed program y)
      (same : x.extra = y.extra ∧ x.repeatFlag = y.repeatFlag ∧ x.ending = y.ending ∧
        x.finalFlag = y.finalFlag ∧ x.achievement = y.achievement) :
      ∃ count, Witnessed program {x with count} := by
    exact ⟨y.count,by rw [show {x with count := y.count} = y by cases x; cases y; simp_all]; exact w⟩
  unfold Stable at h
  by_cases f : x.finalFlag = 1
  · apply liftCell _ ((family true).2.2.2 (rfl))
    simp [Cell.finish,base,Cell.grant,Cell.clear]; omega
  by_cases e : x.ending = 1
  · apply liftCell _ (family b).2.2.1
    simp [Cell.grant,Cell.clear,extra,base]; omega
  by_cases r : x.repeatFlag = 1
  · apply liftCell _ (family b).2.1
    simp [Cell.clear,extra,base]; omega
  · apply liftCell _ (family b).1
    simp [base,b] at *; split <;> omega

theorem sole_writer (ok : closed p = true) {c : Cursor} {i : Instr}
    (fetch : p.fetch c = some i) (dest : i.op.destination = some (g 34)) :
    c = ⟨6802,2996⟩ ∧ i.op = .set (g 34) (.lit 1) := by
  have law := checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2
    (by intros; simp [externalOp,allowed,Op.destination]) fetch
  cases c
  simpa [externalOp,dest] using law

/-- The only additional cells between title observations occur after
the ending write and before the first achievement grant. -/
theorem vm_feasible (ok : check program = true) (x : Cell) (h : Ordered x) :
    ∃ s count, Reachable program {} s ∧ read s.regs = {x with count} := by
  by_cases eq : x.ending = x.achievement
  · obtain ⟨n,t,_,reach,_,obs,_⟩ := feasible ok x (by unfold Ordered at h; unfold Stable; omega)
    exact ⟨t,n,reach,obs⟩
  let b := decide (x.extra = 1)
  have w : pending program b = true := by
    simp only [check,Bool.and_eq_true] at ok
    cases b
    · exact ok.1.1.1.2
    · exact ok.1.1.2
  unfold pending at w
  cases f : replay program state10 (setup b ++ (leg12.flatMap Block.actions).take 10852) <;> simp [f] at w
  obtain ⟨_,run,_⟩ := EntryBound.school_run
  refine ⟨_,13,(replay_sound run).trans (replay_sound f),w.2.trans ?_⟩
  cases x
  simp [Cell.clear,base,b,Ordered] at *
  split <;> omega

theorem Span.advance (run : Span p s t w) : Reachable p s t := by
  induction run with
  | stop => exact .refl _
  | step _ edge _ _ ih | window _ edge _ _ ih =>
    exact .cons (.act .advance (by simp [edge])) ih

/-- Every listed interruption is a real VM alternative, including when
the spine subsequently returns through nested helper calls. -/
theorem Span.interrupt {pc : Nat} {x : Cell} (run : Span p s t w) (mem : (pc,x) ∈ w) :
    ∃ r, Reachable p s r ∧ r.cursor = some (here pc) ∧
      transition p r .interrupt = some (title p r) ∧ read (title p r).regs = x := by
  induction run with
  | stop => simp at mem
  | step _ edge _ _ ih =>
    obtain ⟨r,path,rest⟩ := ih mem
    exact ⟨r,.cons (.act .advance (by simp [edge])) path,rest⟩
  | window pos edge _ _ ih =>
    rcases List.mem_cons.mp mem with eq|later
    · cases eq
      exact ⟨_,.refl _,pos,by simp [edge],rfl⟩
    · obtain ⟨r,path,rest⟩ := ih later
      exact ⟨r,.cons (.act .advance (by simp [edge])) path,rest⟩

/-- G43 alone permits the repeat menu on both branches, with no ending,
achievement or final flag yet. -/
theorem reentry (ok : check program = true) (b : Bool) :
    ∃ t u, Reachable program {} t ∧ t.cursor = none ∧
      Reachable program t u ∧ u.cursor = some (here 26) ∧
      read t.regs = ⟨if b then 1 else 0,1,0,0,0,13⟩ ∧ read u.regs = read t.regs := by
  simp only [check,Bool.and_eq_true] at ok
  have w : witnesses program b = true := by cases b; exact ok.1.2; exact ok.2
  simp only [witnesses,Bool.and_eq_true] at w
  obtain ⟨t,u,path,idle,obs,again,cur,_,input⟩ := sample_sound w.1.1.2
  have flag := congrArg Cell.repeatFlag input
  change u.regs.read (g 43) = 1 at flag
  have span := entry (Bool.and_eq_true_iff.mp ok.1.1.1.1).1 u
  rw [if_pos flag,show loc u 0 = u by simp [loc,← cur]] at span
  exact ⟨t,_,path,idle,again.trans span.advance,rfl,obs,input.trans obs.symm⟩

end Clannad.Verify.TrueEnd
