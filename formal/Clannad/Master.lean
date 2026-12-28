import Clannad.EntryReplay
import Clannad.GlobalInvariants
import Clannad.Solver

/-!
G22 is a resettable event record. G117 contributes to G123 for life.
The only unordered VM states are inside a forced first grant. Interrupts
during the later cameo precede its reset and preserve the earned record.
-/
namespace Clannad.Verify.Master
open GlobalInvariants Generated

abbrev g := Slot.mk .g
abbrev f := Slot.mk .f
abbrev grant := Cursor.mk 1430

private def eq (r : Slot) (v : Int) := Expr.bin .eq (.read r) (.lit v)
private def pair (on : Bool) :=
  let v := if on then 1 else 0
  Expr.bin (if on then .and else .or) (eq (g 22) v) (eq (g 45) v)

private def cameo (on : Bool) :=
  let op := if on then Bin.and else Bin.or
  let v := if on then 1 else 0
  Expr.bin op (.bin op (eq (f 128) v) (eq (g 22) v)) (eq (g 45) v)

def writers : List (Cursor × Op) := [
  (grant 544,.set (g 22) (.lit 1)), (grant 546,.set (g 117) (.lit 1)),
  (⟨2508,170⟩,.set (g 22) (.lit 0)), (⟨2513,97⟩,.set (g 22) (.lit 0))]

def readers : List (Cursor × Op) := [
  (grant 545,.test (eq (g 117) 0) 548),
  (⟨2423,459⟩,.test (cameo true) 492), (⟨2423,492⟩,.test (cameo false) 495),
  (⟨2424,421⟩,.test (cameo true) 429), (⟨2502,189⟩,.test (cameo true) 212),
  (⟨2506,570⟩,.test (cameo true) 577), (⟨2506,577⟩,.test (cameo false) 579),
  (⟨2508,169⟩,.test (cameo true) 171),
  (⟨2511,305⟩,.test (pair true) 309), (⟨2511,309⟩,.test (pair false) 312),
  (⟨2511,542⟩,.test (cameo true) 547), (⟨2511,547⟩,.test (cameo false) 550),
  (⟨2513,87⟩,.test (cameo true) 98)]

private def skill := Expr.bin .and (eq (f 105) 2) (.bin .gt (.read (f 124)) (.lit 0))
def block : List (Cursor × Op) := writers ++ readers ++ [
  (grant 539,.test skill 555), (grant 541,.call 9070 1),
  (grant 542,.test (eq (f 125) 1) 552), (grant 543,.call 9070 1),
  (⟨9070,1⟩,.syscom false), (⟨9070,2⟩,.syscom true), (⟨9070,3⟩,.ret),
  (grant 547,.set (g 123) (.bin .add (.read (g 123)) (.lit 1))),
  (grant 548,.test (eq (g 123) 21) 550), (grant 549,.set (g 102) (.lit 1))]

def tracked (r : Slot) := r == g 22 || r == g 117
def reads (e : Expr) := (Solver.readSlots e).any tracked
def observes : Op → Bool
  | .set _ e | .test e _ => reads e
  | _ => false

private def legal (sc pc : Nat) (i : Instr) :=
  (!i.op.destination.any tracked || writers.contains (⟨sc,pc⟩,i.op)) &&
  (!observes i.op || readers.contains (⟨sc,pc⟩,i.op))

def windows : List Cursor := [grant 540,grant 550] ++ (List.range' 88 9).map (Cursor.mk 2513)

def closed (p : Program) :=
  p.mode == g 1007 && p.entries.all (fun e => !reads e.guard) &&
  p.promotions.all (fun e => !reads e.guard) &&
  block.all (fun z => (p.fetch z.1).map Instr.op == some z.2) &&
  windows.all (fun c => (p.fetch c).any fun i => match i.op with | .nar _ => true | _ => false) &&
  checkProgramAt p legal (fun _ _ _ => true)

variable {p : Program} {s t : State} {c : Cursor} {i : Instr}

theorem census (ok : closed p = true) (fetch : p.fetch c = some i) :
    (i.op.destination.any tracked = true ↔ (c,i.op) ∈ writers) ∧
    (observes i.op = true ↔ (c,i.op) ∈ readers) := by
  have h := checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2 (by intros; rfl) fetch
  simp [legal] at h
  exact ⟨⟨fun e => h.1.resolve_left (by simp [e]),
    List.all_eq_true.mp (by decide : writers.all (fun z => z.2.destination.any tracked) = true) (c,i.op)⟩,
    ⟨fun e => h.2.resolve_left (by simp [e]),
    List.all_eq_true.mp (by decide : readers.all (fun z => observes z.2) = true) (c,i.op)⟩⟩

theorem location (ok : closed p = true) {o : Op} (mem : (c,o) ∈ block) :
    ∃ i, p.fetch c = some i ∧ i.op = o :=
  Option.map_eq_some.mp (eq_of_beq (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).2 (c,o) mem))

def Ordered (r : Store) :=
  0 ≤ r.read (g 22) ∧ r.read (g 22) ≤ r.read (g 117) ∧ r.read (g 117) ≤ 1

def Safe (s : State) :=
  Ordered s.regs ∨ (s.regs.read (g 22) = 1 ∧ s.regs.read (g 117) = 0 ∧
    (s.cursor = some (grant 545) ∨ s.cursor = some (grant 546)))

private theorem steady (ok : closed p = true) (h : Ordered s.regs) (fetch : p.fetch c = some i)
    {a : Action} (run : execute p s c i.op a = some t) : Safe t := by
  by_cases w : i.op.destination.any tracked = true
  · have sites := (census ok fetch).1.mp w
    simp [writers] at sites
    rcases sites with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> cases a <;> simp [e,execute] at run
    all_goals subst t; simp [Safe,Ordered,g,grant,Store.read_write,Expr.eval] at h ⊢ <;> omega
  · have mode : p.mode = g 1007 := by
      simp only [closed,Bool.and_eq_true,beq_iff_eq] at ok
      exact ok.1.1.1.1.1
    have idle : Ordered (title p s).regs := by
      simp [title,Ordered,titleUpdate_read_ne (show g 22 ≠ p.mode by rw [mode]; decide),
        titleUpdate_read_ne (show g 117 ≠ p.mode by rw [mode]; decide)]
      simpa [g,Store.read_persistent] using h
    left
    revert w
    apply execute_cases (motive := fun o _ u => ¬o.destination.any tracked = true → Ordered u.regs) run <;> intros
    all_goals first | exact idle | exact h | (split <;> first | exact idle | exact h) | skip
    all_goals
      rename_i other
      simp [Op.destination,tracked] at other
      simpa [Ordered,Store.read_write,Ne.symm other.1,Ne.symm other.2] using h

def atPC (s : State) (c : Cursor) := {s with cursor := some c}

def Forced (p : Program) (s t : State) :=
  ∀ a, transition p s a = if a = .advance then some t else none

private theorem edge {o : Op} (ok : closed p = true) (mem : (c,o) ∈ block)
    (exec : ∀ a, execute p (atPC s c) c o a = if a = .advance then some t else none) :
    Forced p (atPC s c) t := by
  obtain ⟨_,fetch,op⟩ := location ok mem
  simpa [Forced,transition,atPC,fetch,op] using exec

private theorem test (ok : closed p = true) (s : State) (c : Cursor) (e : Expr) (dst : Nat)
    (mem : (c,.test e dst) ∈ block := by decide) :
    Forced p (atPC s c) (atPC s {c with pc := if e.eval s.regs = 0 then dst else c.pc+1}) :=
  edge ok mem (by intro a; cases a <;> simp [execute,atPC] <;> split <;> simp_all)

private theorem guardStep (ok : closed p = true) (s : State) :
    Forced p (atPC s (grant 545))
      (atPC s (grant (if s.regs.read (g 117) = 0 then 546 else 548))) :=
  by simpa [eq,Expr.eval,truth,grant] using test ok s (grant 545) (eq (g 117) 0) 548

def put (s : State) (k : Nat) (v : Int) := {s with regs := s.regs.write (g k) v}

private theorem assign (ok : closed p = true) (s : State) (c : Cursor) (k : Nat) (e : Expr)
    (mem : (c,.set (g k) e) ∈ block := by decide) :
    Forced p (atPC s c) (atPC (put s k (e.eval s.regs)) {c with pc := c.pc+1}) :=
  edge ok mem (by intro a; cases a <;> rfl)

theorem vm_cells (ok : closed p = true) {names : NameMode}
    (reach : Reachable p {names} s) : Safe s := by
  refine reach.invariant ?_ (.inl (by simp [Ordered,Store.read]))
  rintro u v ⟨a,go⟩ (h|⟨cur,life,pos|pos⟩)
  · cases pos : u.cursor with
    | none =>
      cases a <;> simp [transition,pos,enterTitle] at go
      rename_i j
      cases e : p.entries[j]? <;> simp [e,guard] at go
      split at go <;> cases go
      exact .inl (by simpa [Ordered,g,Store.read_persistent] using h)
    | some c =>
      cases fetch : p.fetch c <;> simp [transition,pos,fetch] at go
      exact steady ok h fetch go
  · have law := guardStep ok u a
    simp [atPC,← pos,life,go] at law
    rw [law.2]; exact .inr ⟨cur,life,.inr rfl⟩
  · have law := assign ok u (grant 546) 117 (.lit 1) (a := a)
    simp [atPC,← pos,go] at law
    rw [law.2]; left; simp [Ordered,put,Store.read_write,g,Expr.eval] at cur ⊢; omega

/-- A finite deterministic segment. No title interruption or other action
can replace any advance before the endpoint. -/
inductive Atomic (p : Program) : State → State → Prop where
  | stop (s) : Atomic p s s
  | next {s t u} : Forced p s t → Atomic p t u → Atomic p s u

theorem Atomic.reachable (h : Atomic p s t) : Reachable p s t := by
  induction h with
  | stop => exact .refl _
  | next edge _ ih => exact .cons (.act .advance (by simpa using edge .advance)) ih

def award (s : State) :=
  let u := put s 22 1
  if s.regs.read (g 117) = 0 then put (put u 117 1) 123 (s.regs.read (g 123) + 1) else u

private theorem toCount (ok : closed p = true) (s : State) :
    Atomic p (atPC s (grant 544)) (atPC (award s) (grant 548)) := by
  refine .next (assign ok s (grant 544) 22 (.lit 1)) (.next (guardStep ok (put s 22 1)) ?_)
  simp [award,put,g,Store.read_write]
  split
  · refine .next (assign ok (put s 22 1) (grant 546) 117 (.lit 1))
      (.next (assign ok (put (put s 22 1) 117 1) (grant 547) 123 (.bin .add (.read (g 123)) (.lit 1))) ?_)
    simp [put,g,Expr.eval,Store.read_write,grant]
    exact .stop _
  · exact .stop _

theorem Atomic.trans {u : State} (h : Atomic p s t) (k : Atomic p t u) : Atomic p s u := by
  induction h with
  | stop => exact k
  | next edge _ ih => exact .next edge (ih k)

def finish (s : State) :=
  let u := award s
  if u.regs.read (g 123) = 21 then put u 102 1 else u

theorem grant_block (ok : closed p = true) (s : State) :
    Atomic p (atPC s (grant 544)) (atPC (finish s) (grant 550)) := by
  refine (toCount ok s).trans (.next (test ok (award s) (grant 548) (eq (g 123) 21) 550) ?_)
  simp [eq,Expr.eval,truth,finish,grant]
  split
  · exact .next (assign ok (award s) (grant 549) 102 (.lit 1)) (.stop _)
  · exact .stop _

theorem grant_effect (s : State) (h : Ordered s.regs) :
    (finish s).regs.read (g 22) = 1 ∧ (finish s).regs.read (g 117) = 1 ∧
    (finish s).regs.read (g 123) = s.regs.read (g 123) + (1 - s.regs.read (g 117)) := by
  simp only [finish,award]
  split <;> split <;> simp [put,g,Store.read_write,Ordered] at * <;> omega

def enabled (s : State) := {s with syscomEnabled := true}

private theorem refresh (ok : closed p = true) (s : State) (pc : Nat)
    (mem : (grant pc,.call 9070 1) ∈ block := by decide) :
    Atomic p (atPC s (grant pc)) (atPC (enabled s) (grant (pc+1))) := by
  let pushed := {s with stack := grant (pc+1) :: s.stack}
  refine .next (t := atPC pushed ⟨9070,1⟩) (edge ok mem (by intro a; cases a <;> rfl)) ?_
  refine .next (t := atPC {pushed with syscomEnabled := false} ⟨9070,2⟩)
    (edge (o := .syscom false) ok (by decide) (by intro a; cases a <;> rfl)) ?_
  refine .next (t := atPC (enabled pushed) ⟨9070,3⟩)
    (edge (o := .syscom true) ok (by decide) (by intro a; cases a <;> rfl)) ?_
  exact .next (edge (o := .ret) ok (by decide) (by intro a; cases a <;> rfl)) (.stop _)

theorem skill_gate (ok : closed p = true) (s : State) :
    Forced p (atPC s (grant 539)) (atPC s (grant
      (if s.regs.read (f 105) = 2 ∧ 0 < s.regs.read (f 124) then 540 else 555))) := by
  simpa [skill,eq,Expr.eval,truth,grant,← not_and] using test ok s (grant 539) skill 555

theorem mastery_gate (ok : closed p = true) (s : State) :
    Atomic p (atPC s (grant 541))
      (if s.regs.read (f 125) = 1 then atPC (enabled s) (grant 544)
       else atPC (enabled s) (grant 552)) := by
  refine (refresh ok s 541).trans (.next (test ok (enabled s) (grant 542) (eq (f 125) 1) 552) ?_)
  simp [eq,Expr.eval,truth,grant,enabled]
  split
  · exact refresh ok (enabled s) 543
  · exact .stop _

/-- The only legal alternatives at the narration windows are advance
and, when syscom is enabled, return to title with the pre-step store. -/
theorem window (ok : closed p = true) (s : State) (c : Cursor) (mem : c ∈ windows) (a : Action) :
    transition p (atPC s c) a =
      if a = .advance then some (atPC s {c with pc := c.pc+1})
      else if a = .interrupt ∧ s.syscomEnabled = true then some (title p s) else none := by
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 c mem
  cases e : p.fetch c <;> simp [e] at h
  split at h <;> try contradiction
  rename_i op
  cases a <;> simp [transition,atPC,e,op,execute,guard,title]
  split <;> rfl

def ReplayOn (r : Store) :=
  (r.read (f 128) = 1 ∧ r.read (g 22) = 1) ∧ r.read (g 45) = 1

instance (r : Store) : Decidable (ReplayOn r) := by unfold ReplayOn; infer_instance

theorem replay_gates (ok : closed p = true) (s : State) :
    Forced p (atPC s ⟨2508,169⟩) (atPC s ⟨2508,if ReplayOn s.regs then 170 else 171⟩) ∧
    Forced p (atPC s ⟨2513,87⟩) (atPC s ⟨2513,if ReplayOn s.regs then 88 else 98⟩) := by
  simpa [cameo,eq,Expr.eval,truth,← not_and,ReplayOn] using
    And.intro (test ok s ⟨2508,169⟩ (cameo true) 171) (test ok s ⟨2513,87⟩ (cameo true) 98)

theorem resets (ok : closed p = true) (s : State) :
    Forced p (atPC s ⟨2508,170⟩) (atPC (put s 22 0) ⟨2508,171⟩) ∧
    Forced p (atPC s ⟨2513,97⟩) (atPC (put s 22 0) ⟨2513,98⟩) :=
  ⟨assign ok s ⟨2508,170⟩ 22 (.lit 0), assign ok s ⟨2513,97⟩ 22 (.lit 0)⟩

/-- Reach any of the nine narration PCs or the reset, with no register changes. -/
theorem cameo_prefix (ok : closed p = true) (s : State) (on : ReplayOn s.regs)
    (n : Nat) (bound : n ≤ 9) :
    Reachable p (atPC s ⟨2513,87⟩) (atPC s ⟨2513,88+n⟩) := by
  induction n with
  | zero => exact .cons (.act .advance (by simpa [on] using (replay_gates ok s).2 .advance)) (.refl _)
  | succ n ih =>
    have mem : Cursor.mk 2513 (88+n) ∈ windows := by
      simp [windows,List.mem_range']
      omega
    exact (ih (by omega)).trans (.cons (.act .advance (by simpa using window ok s _ mem .advance)) (.refl _))

-- Untrusted replay inputs from the certified True End title. The two
-- paths diverge before the last choice on May 5 due to earlier cameos.
private def approach :=
  batch! "a306 c0 a11 c0 a125 c0 a144 c0 a139 c0 a129 c0 a77 c1 a79 c0 a39 c0 a114 c0 a297 c0 a161 c0" ++
  batch! "a92 c0 a269 c0 a627 c0 a353 c0 a236 c0 a161 c0 a5 c0 a34 c1 a764 c0 a199 c0 a68 c0 a13 c1 a103" ++
  batch! "c0 a126 c0 a106 c0 a44 c0 a540 c0 a446 c0 a52 c0 a27 c0 a133 c1 a173 c0 a227 c0 a493 c0 a19 c0" ++
  batch! "a20 c0 a596 c0 a166 c0 a4 c1 a68 c0 a39 c0 a264 c0 a106 c0 a325 c0 a57 c1 a13 c0 a28 c0 a5 c2" ++
  batch! "a221 c0 a238 c0 a110 c0 a5 c2 a606 c0 a35 c3 a386 c0 a106 c0 a320 c0 a106 c1 a424 c0 a19 c0" ++
  batch! "a80 c0 a724 c0 a281 c0 a51 c0 a6 c3 a189 c0 a222 c0 a7 c0 a86 c0 a126 c1 a18"

private def common :=
  batch! "a306 c0 a11 c0 a125 c0 a144 c0 a139 c0 a129 c0 a77 c1 a79 c1 a32 c0 a92 c0 a114 c0 a315 c0" ++
  batch! "a161 c0 a92 c0 a24 c0 a407 c1 a517 c0 a139 c0 a172 c0 a275 c0 a195 c0 a14 c0 a33 c1 a132 c0" ++
  batch! "a255 c0 a164 c0 a196 c0 a199 c0 a68 c0 a13 c1 a103 c0 a126 c0 a44 c0 a114 c0 a143 c0 a292 c0" ++
  batch! "a7 c0 a330 c0 a27 c0 a242 c0 a82 c0 a20 c0 a143 c0 a152 c0 a147 c0 a153 c0 a138 c0 a81 c1 a496" ++
  batch! "c0 a260 c0 a355 c0 a219 c0 a211 c0"

private def active :=
  batch! "a209 c1 a553 c0 a253 c0 a249 c0 a763 c0 a9 c0 a243 c0 a83 c0 a149 c0 a187 c0 a133"

private def inactive :=
  batch! "a180 c1 a553 c0 a246 c0 a249 c0 a763 c0 a9 c0 a221 c0 a83 c0 a149 c0 a187 c0 a133"

private def route (late on : Bool) :=
  common ++ (if on then active else inactive) ++
    -- The second visit also carries the improved G1010 record.
    (if late then batch! "c1 a401 c0 a279 c1 a1146 c0" ++
      (if on then batch! "a646 c0 a333" else batch! "a643 c0 a333")
     else batch! "c0 a402 c0 a135")

def gate (late : Bool) : Cursor := if late then ⟨2513,87⟩ else ⟨2508,169⟩

private def visit (p : Program) (s : State) (xs : List BatchAction) (k : State → Bool) :=
  (replay p s (xs.flatMap BatchAction.actions)).any k

private def start (xs : List BatchAction) := BatchAction.act (.enter 0) :: xs

def Cell (s : State) (x y : Int) :=
  s.regs.read (g 22) = x ∧ s.regs.read (g 117) = y

instance (s : State) (x y : Int) : Decidable (Cell s x y) := by unfold Cell; infer_instance

def AtGate (s : State) (late : Bool) (x : Int) :=
  s.cursor = some (gate late) ∧ s.syscomEnabled = true ∧ s.regs.read (f 128) = 1 ∧
  s.regs.read (g 45) = 1 ∧ Cell s x 1

instance (s : State) (late : Bool) (x : Int) : Decidable (AtGate s late x) := by unfold AtGate; infer_instance

private def cycle (p : Program) (s : State) (late : Bool) :=
  visit p s (start (route late true)) fun u =>
    decide (AtGate u late 1) &&
    visit p u (if late then batch! "a12 i" else batch! "a6") fun t =>
      t.cursor.isNone && decide (Cell t 0 1) &&
      visit p t (start (route late false)) fun v => decide (AtGate v late 0)

def check (p : Program) :=
  closed p && visit p EntryWitness.state13 (start approach) fun u =>
    u.cursor == some (grant 544) && decide (Cell u 0 0) &&
    visit p u (batch! "a5 i") fun s =>
      s.cursor.isNone && decide (Cell s 1 1) && cycle p s false && cycle p s true

private theorem visit_sound {xs : List BatchAction} {k : State → Bool}
    (h : visit p s xs k = true) : ∃ t, Reachable p s t ∧ k t = true := by
  unfold visit at h
  cases r : replay p s (xs.flatMap BatchAction.actions) <;> simp [r] at h
  exact ⟨_,replay_sound r,h⟩

def Cycle (s : State) (late : Bool) :=
  ∃ u t v, Reachable program s u ∧ AtGate u late 1 ∧
    Reachable program u t ∧ t.cursor = none ∧ Cell t 0 1 ∧
    Reachable program t v ∧ AtGate v late 0

private theorem cycle_sound {late : Bool} (h : cycle program s late = true) : Cycle s late := by
  obtain ⟨u,su,hu⟩ := visit_sound h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hu
  obtain ⟨t,ut,ht⟩ := visit_sound hu.2
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ht
  obtain ⟨v,tv,hv⟩ := visit_sound ht.2
  exact ⟨u,t,v,su,hu.1,ut,ht.1.1,ht.1.2,tv,of_decide_eq_true hv⟩

/-- Both resets extend the same earned title. Re-entering each route
afterward reaches the same gate with G45 and F128 still set but G22 clear. -/
theorem reentry (ok : check program = true) :
    ∃ u s, Reachable program {} u ∧ u.cursor = some (grant 544) ∧ Cell u 0 0 ∧
      Reachable program u s ∧ s.cursor = none ∧ Cell s 1 1 ∧ Cycle s false ∧ Cycle s true := by
  obtain ⟨_,run,_⟩ := EntryBound.true_run
  obtain ⟨u,pre,hu⟩ := visit_sound (Bool.and_eq_true_iff.mp ok).2
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hu
  obtain ⟨s,post,hs⟩ := visit_sound hu.2
  simp only [Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at hs
  exact ⟨u,s,(replay_sound run).trans pre,hu.1.1,hu.1.2,post,hs.1.1.1,hs.1.1.2,
    cycle_sound hs.1.2,cycle_sound hs.2⟩

theorem title_cells (ok : check program = true) (x y : Int) :
    (∃ names s, Reachable program {names} s ∧ s.cursor = none ∧ Cell s x y) ↔
      0 ≤ x ∧ x ≤ y ∧ y ≤ 1 := by
  constructor
  · rintro ⟨names,s,reach,idle,rfl,rfl⟩
    exact (vm_cells (Bool.and_eq_true_iff.mp ok).1 reach).resolve_right (by simp [idle])
  · intro h
    obtain ⟨u,s,pre,_,_,post,idle,earned,early,_⟩ := reentry ok
    obtain ⟨v,t,_,sv,_,vt,back,reset,_⟩ := early
    have cells : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 1) ∨ (x = 0 ∧ y = 1) := by omega
    rcases cells with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨.steamDefault,{},.refl _,rfl,rfl,rfl⟩
    · exact ⟨_,s,pre.trans post,idle,earned⟩
    · exact ⟨_,t,((pre.trans post).trans sv).trans vt,back,reset⟩

/-- The transient inversion really occurs at both PCs on a first grant. -/
theorem pending (ok : check program = true) :
    ∃ s, Cell s 1 0 ∧ Reachable program {} (atPC s (grant 545)) ∧
      Forced program (atPC s (grant 545)) (atPC s (grant 546)) := by
  obtain ⟨u,_,reach,pos,before,_,_,_,_,_⟩ := reentry ok
  have cert := (Bool.and_eq_true_iff.mp ok).1
  have cell : Cell (put u 22 1) 1 0 := by simpa [Cell,put,g,Store.read_write] using before.2
  refine ⟨_,cell,reach.trans (.cons (.act .advance ?_) (.refl _)),?_⟩
  · simpa [atPC,← pos,grant,Expr.eval] using assign cert u (grant 544) 22 (.lit 1) (a := .advance)
  · simpa [cell.2] using guardStep cert (put u 22 1)

theorem lifetime {names : NameMode} (reach : Reachable program {names} s)
    (run : Reachable program s t) (earned : s.regs.read (g 117) = 1) :
    t.regs.read (g 117) = 1 ∧ (t.cursor = none →
      t.regs.read (g 123) = 1 + flagSum (ach21Flags.erase 117) t.regs) := by
  have keep := progress_monotone run (by decide) earned
  refine ⟨keep,fun idle => ?_⟩
  rw [(achievements_conservation (reach.trans run) idle).1]
  simp [ach21Flags,flagSum,g] at keep ⊢
  omega

end Clannad.Verify.Master
