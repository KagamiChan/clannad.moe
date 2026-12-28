import Clannad.GlobalInvariants
import Clannad.Certificate

namespace Clannad.NameEquiv
open GlobalInvariants

/-- Scene, VM PC, source line, F index, predicate bit and default. -/
def sites : List (Nat × Nat × Nat × Nat × Nat × Bool) := [
  (2417,155,527,1090,0,true),
  (5418,114,264,1090,1,false),
  (5428,222,592,1090,1,false),
  (6416,362,948,1091,2,false),
  (6416,363,949,1092,3,false),
  (6416,364,950,1093,4,false),
  (6416,365,951,1094,5,false),
  (6416,366,952,1095,6,false),
  (6416,367,953,1096,7,false),
  (6416,404,1080,1091,8,false),
  (6416,405,1081,1092,9,false),
  (6417,730,1717,1090,10,true),
  (6417,735,1724,1091,11,false),
  (6417,736,1725,1092,12,false),
  (6417,742,1735,1091,13,false),
  (6417,743,1736,1092,14,false),
  (6417,754,1767,1091,2,false),
  (6417,755,1768,1092,3,false),
  (6417,756,1769,1093,4,false),
  (6417,757,1770,1094,5,false),
  (6417,758,1771,1095,6,false),
  (6417,759,1772,1096,7,false),
  (6419,300,754,1090,15,false),
  (6419,306,765,1091,2,false),
  (6419,307,766,1092,3,false),
  (6419,308,767,1093,4,false),
  (6419,309,768,1094,5,false),
  (6419,310,769,1095,6,false),
  (6419,311,770,1096,7,false),
  (6419,314,779,1091,16,false),
  (6419,315,780,1092,15,false),
  (6419,368,939,1090,17,false),
  (6502,333,816,1091,18,false),
  (6502,334,817,1092,19,false)]

/-- Half-open intervals. 5418 tests the same bit again after three common lines. -/
def regions : List (Nat × Nat × Nat) :=
  [(2417,155,167), (5418,114,120), (5418,123,128), (5428,222,228),
   (6416,362,435), (6417,730,742), (6417,742,765), (6419,300,306),
   (6419,306,325), (6419,368,376), (6502,333,342)]

def inside (c : Cursor) := regions.any fun (s,l,h) => s == c.scene && l ≤ c.pc && c.pc < h

def scratch (r : Slot) := r.bank == .f && 1090 ≤ r.index && r.index ≤ 1096

/-- Archive dialogue reuses F[1090]. The write at 346 must dominate both reads. -/
def live (c : Cursor) := c.scene == 6514 && ((347 ≤ c.pc && c.pc ≤ 350) || c.pc == 368)

def clean (b : Bool) : Expr → Bool
  | .lit _ => true
  | .read r => !scratch r || (b && r == ⟨.f,1090⟩)
  | .bin _ x y => clean b x && clean b y

def row (s pc : Nat) (i : Instr) : Bool :=
  let c : Cursor := ⟨s,pc⟩
  let next := !live ⟨s,pc+1⟩
  match i.op with
  | .nameCheck r k d => inside c && r.bank == .f && sites.contains (s,pc,i.line,r.index,k,d)
  | .test e j => inside c || (clean (live c) e && (live c || (next && !live ⟨s,j⟩)))
  | .set r e => clean false e && (next || r == ⟨.f,1090⟩)
  | .go j => !live ⟨s,j⟩
  | .jump t j => !live ⟨t,j⟩
  | .call t j => next && !live ⟨t,j⟩
  | .ret | .returnmenu => true
  | .dialog _ => next || live c
  | _ => next

def localOp (pc stop : Nat) : Op → Bool
  | .nameCheck r .. => scratch r
  | .nar _ => true
  | .go j | .test _ j => pc < j && j ≤ stop
  | _ => false

def confined (p : Program) (s l h : Nat) :=
  !live ⟨s,h⟩ && (List.range' l (h-l)).all fun pc =>
    match p.fetch ⟨s,pc⟩ with
    | some i => localOp pc h i.op
    | none => false

def packed (s base n : Nat) := s != 6514 || decide (base+n ≤ 346)

def check (p : Program) :=
  checkProgramAt p row packed &&
  regions.all (fun (s,l,h) => confined p s l h) &&
  p.entries.toList.all (fun e => clean false e.guard) &&
  sites.all (fun (s,pc,line,r,k,d) => p.fetch ⟨s,pc⟩ == some ⟨line,.nameCheck ⟨.f,r⟩ k d⟩) &&
  p.sceneList.length == 212 && p.nameProfiles.size == 202

variable {p : Program} {c : Cursor} {i : Instr}

theorem checked (ok : check p) (f : p.fetch c = some i) : row c.scene c.pc i := by
  simp only [check, Bool.and_eq_true] at ok
  refine checkProgramAt_sound ok.1.1.1.1.1 ?_ f
  simp [packed, row, live]
  intros; omega

theorem census (ok : check p) (s pc line : Nat) (r : Slot) (k : Nat) (d : Bool) :
    p.fetch ⟨s,pc⟩ = some ⟨line,.nameCheck r k d⟩ ↔
      r.bank = .f ∧ (s,pc,line,r.index,k,d) ∈ sites := by
  constructor
  · intro f
    have h := checked ok f
    simp [row] at h
    exact ⟨h.1.2,h.2⟩
  · simp only [check, Bool.and_eq_true] at ok
    rcases r with ⟨bank,idx⟩
    rintro ⟨rfl,h⟩
    exact eq_of_beq (List.all_eq_true.mp ok.1.1.2 _ h)

def erase (x : Store) : Store := x.filter fun a => !scratch a.1

theorem read {x y : Store} (h : erase x = erase y) {r : Slot} (hr : scratch r = false) :
    x.read r = y.read r := by
  simpa [erase, Store.read, Store.lookupFilter _ (fun k => !scratch k), hr] using congrArg (Store.read · r) h

theorem persistent {x y : Store} (h : erase x = erase y) :
    x.filter (·.1.bank == .g) = y.filter (·.1.bank == .g) := by
  have aux (z : Store) : (erase z).filter (·.1.bank == .g) = z.filter (·.1.bank == .g) := by
    simp only [erase, List.filter_filter]
    congr 1
    funext a
    cases h : a.1.bank <;> simp [scratch, h]
  exact (aux x).symm.trans ((congrArg (List.filter (·.1.bank == .g)) h).trans (aux y))

private theorem written (x : Store) (r : Slot) (v : Int) :
    erase (x.write r v) = if scratch r then erase x else (erase x).write r v := by
  have aux : erase (x.filter (·.1 != r)) =
      if scratch r then erase x else (erase x).filter (·.1 != r) := by
    cases hr : scratch r <;> simp [erase, List.filter_filter, Bool.and_comm]
    congr 1
    funext a
    by_cases h : a.1 = r <;> simp [h,hr]
  unfold Store.write
  have cons (z : Store) : erase ((r,v)::z) =
      if scratch r then erase z else (r,v)::erase z := by
    cases hr : scratch r <;> simp [erase, hr]
  cases hv : (v == 0) <;> cases hr : scratch r <;> simp [cons,aux,hr]

def Agree (b : Bool) (x y : Store) :=
  erase x = erase y ∧ (b → x.read ⟨.f,1090⟩ = y.read ⟨.f,1090⟩)

theorem eval {x y : Store} {b : Bool} (a : Agree b x y) {e : Expr} (h : clean b e) :
    e.eval x = e.eval y := by
  induction e <;> simp only [clean, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, Expr.eval] at h ⊢
  · rcases h with h | ⟨hb,rfl⟩
    · exact read a.1 h
    · exact a.2 hb
  · rename_i l r
    rw [l h.1, r h.2]

/-- Only forward local advances, with no interrupt, menu, event or other effect. -/
inductive Quiet (p : Program) (stop : Nat) : State → State → Prop where
  | refl (x) : Quiet p stop x x
  | step {x y z : State} {atPc : Cursor} {ins : Instr} (before : atPc.pc < stop)
      (pos : x.cursor = some atPc) (fetch : p.fetch atPc = some ins)
      (safe : localOp atPc.pc stop ins.op)
      (move : transition p x .advance = some y) (tail : Quiet p stop y z) : Quiet p stop x z

private theorem progress {x : State} {h : Nat}
    (v : validProfile p x.names) (pos : x.cursor = some c) (f : p.fetch c = some i)
    (lt : c.pc < h) (safe : localOp c.pc h i.op) :
    ∃ j regs, c.pc < j ∧ j ≤ h ∧ erase regs = erase x.regs ∧
      transition p x .advance = some { x with cursor := some ⟨c.scene,j⟩, regs } := by
  simp only [transition,pos, f, Option.bind_eq_bind, Option.bind]
  cases op : i.op <;> simp [op,localOp] at safe
  · simp only [execute, Option.pure_def]
    split
    · exact ⟨_,_,Nat.lt_succ_self _,lt,rfl,rfl⟩
    · exact ⟨_,_,safe.1,safe.2,rfl,rfl⟩
  · exact ⟨_,_,safe.1,safe.2,rfl,rfl⟩
  · exact ⟨_,_,Nat.lt_succ_self _,lt,rfl,rfl⟩
  · rename_i r k d
    cases m : x.names with
    | steamDefault =>
      exact ⟨_,x.regs.write r (truth d),Nat.lt_succ_self _,lt,by simp [written,safe],by simp [execute,m]⟩
    | custom n =>
      simp [validProfile,m] at v
      exact ⟨_,x.regs.write r (truth (p.nameProfiles[n].testBit k)),Nat.lt_succ_self _,lt,
        by simp [written,safe], by simp [execute,m,Array.getElem?_eq_getElem v]⟩

theorem rejoin {s l h j : Nat} {x : State} (cert : confined p s l h)
    (v : validProfile p x.names) (pos : x.cursor = some ⟨s,j⟩) (lo : l ≤ j) (hi : j ≤ h) :
    ∃ regs, erase regs = erase x.regs ∧
      Quiet p h x { x with cursor := some ⟨s,h⟩, regs } := by
  by_cases e : j = h
  · subst j
    exact ⟨_,rfl,by simpa [← pos] using Quiet.refl (p := p) (stop := h) x⟩
  have mem : j ∈ List.range' l (h-l) := List.mem_range'.mpr ⟨j-l,by omega,by omega⟩
  have safe := List.all_eq_true.mp (Bool.and_eq_true_iff.mp cert).2 j mem
  split at safe
  · rename_i ins f
    obtain ⟨k,r,lt,le,eq,m⟩ := progress v pos f (h := h) (Nat.lt_of_le_of_ne hi e) safe
    change j < k at lt
    obtain ⟨t,et,tail⟩ := rejoin (j := k) (x := {x with cursor := some ⟨s,k⟩, regs := r})
      cert v rfl (by omega) le
    exact ⟨t,et.trans eq,.step (Nat.lt_of_le_of_ne hi e) pos f safe m tail⟩
  · contradiction
termination_by h-j

structure Sync (p : Program) (x y : State) : Prop where
  left : validProfile p x.names
  right : validProfile p y.names
  pc : x.cursor = y.cursor
  stack : x.stack = y.stack
  returns : ∀ d ∈ x.stack, live d = false
  sys : x.syscomEnabled = y.syscomEnabled
  regs : Agree (x.cursor.any live) x.regs y.regs

variable {x y : State}

private theorem titleSync (a : Sync p x y) : Sync p (title p x) (title p y) := by
  simp only [title, persistent a.regs.1]
  exact ⟨a.left,a.right,rfl,rfl,by simp,rfl,rfl,fun _ => rfl⟩

private theorem ordinary (a : Sync p x y) (pos : x.cursor = some c)
    (outside : inside c = false) (ok : row c.scene c.pc i) (act : Action) :
    Option.Rel (Sync p) (execute p x c i.op act) (execute p y c i.op act) := by
  have reg := a.regs
  rw [pos,Option.any_some] at reg
  have base : Agree false x.regs y.regs := ⟨reg.1,by simp⟩
  rcases i with ⟨line,op⟩
  cases op <;> simp only [row, outside, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, beq_iff_eq] at ok
  all_goals cases act <;> simp only [execute, Option.pure_def, Option.bind_eq_bind,
    Option.bind, guard, a.sys] <;> try exact .none
  case nameCheck.advance => cases ok.1.1
  case set.advance =>
    rw [eval base ok.1]
    refine .some ⟨a.left,a.right,rfl,a.stack,a.returns,rfl,by simp [written,reg.1],?_⟩
    rcases ok.2 with h|rfl
    · simp [h]
    · simp [Store.read_write]
  case test.advance =>
    rw [eval reg ok.1]
    split <;> refine .some ⟨a.left,a.right,rfl,a.stack,a.returns,rfl,reg.1,?_⟩
    all_goals rcases ok.2 with h|⟨h,k⟩
    all_goals first | exact fun _ => reg.2 h | simp [*]
  case call.advance =>
    exact .some ⟨a.left,a.right,rfl,congrArg (_ :: ·) a.stack,
      by simp only [List.forall_mem_cons]; exact ⟨ok.1,a.returns⟩,rfl,reg.1,by simp [ok.2]⟩
  case ret.advance =>
    rw [← a.stack]
    cases st : x.stack with
    | nil => exact .some (titleSync a)
    | cons d tail =>
      have hs := a.returns
      simp only [st,List.forall_mem_cons] at hs
      exact .some ⟨a.left,a.right,rfl,rfl,hs.2,rfl,reg.1,by simp [hs.1]⟩
  case returnmenu.advance => exact .some (titleSync a)
  all_goals try exact .some ⟨a.left,a.right,rfl,a.stack,a.returns,rfl,reg.1,by simp [ok]⟩
  case dialog.answer =>
    refine .some ⟨a.left,a.right,rfl,a.stack,a.returns,rfl,by simp [written,reg.1],?_⟩
    rcases ok with h|h
    · simp [h]
    · simp [Store.read_write,reg.2 h]
  case menu.choose =>
    rename_i choices idx
    by_cases h : idx < choices.size
    · rw [if_pos h]
      exact .some ⟨a.left,a.right,rfl,a.stack,a.returns,rfl,by simp [written,reg.1],by simp [ok]⟩
    · rw [if_neg h]; exact .none
  all_goals cases y.syscomEnabled <;> simp <;> first | exact .none | exact .some (titleSync a)

theorem lockstep (ok : check p) (a : Sync p x y) (out : x.cursor.any inside = false)
    (act : Action) : Option.Rel (Sync p) (transition p x act) (transition p y act) := by
  simp only [transition, ← a.pc, Option.bind_eq_bind, Option.bind]
  cases pos : x.cursor with
  | some d =>
    dsimp only
    cases f : p.fetch d with
    | none => exact .none
    | some ins => exact ordinary a pos (by simpa [pos] using out) (checked ok f) act
  | none =>
    cases act <;> try exact .none
    rename_i n
    simp only [enterTitle, Option.bind_eq_bind, Option.bind,guard,Option.pure_def]
    cases get : p.entries[n]? with
    | none => exact .none
    | some e =>
      simp only [check, Bool.and_eq_true] at ok
      have guardOk := List.all_eq_true.mp ok.1.1.1.2 e (by simpa using Array.mem_of_getElem? get)
      dsimp only
      rw [eval ⟨a.regs.1,by simp⟩ guardOk, persistent a.regs.1]
      cases (e.guard.eval y.regs != 0) <;> simp
      · exact .none
      · exact .some ⟨a.left,a.right,rfl,rfl,by simp,rfl,rfl,fun _ => rfl⟩

private theorem unique {h s : Nat} {z : State}
    (q : Quiet p h x y) (r : Quiet p h x z)
    (ey : y.cursor = some ⟨s,h⟩) (ez : z.cursor = some ⟨s,h⟩) : y = z := by
  induction q generalizing z with
  | refl =>
    cases r with
    | refl => rfl
    | step lt pos => cases Option.some.inj (pos.symm.trans ey); exact (Nat.lt_irrefl _ lt).elim
  | step lt pos _ _ m _ ih =>
    cases r with
    | refl => cases Option.some.inj (pos.symm.trans ez); exact (Nat.lt_irrefl _ lt).elim
    | step _ _ _ _ n tail =>
      cases Option.some.inj (m.symm.trans n)
      exact ih tail ey ez

/-- Record every ordinary action including legal interrupts. Inside a region,
advance uninterrupted to its exit. No per-line interrupt correspondence is assumed. -/
inductive Plays (p : Program) : State → List Action → State → Prop where
  | stop (x) : Plays p x [] x
  | act {x y z a as} (out : x.cursor.any inside = false) (step : transition p x a = some y)
      (rest : Plays p y as z) : Plays p x (a :: as) z
  | skip {x y z as s j l h} (pos : x.cursor = some ⟨s,j⟩) (region : (s,l,h) ∈ regions)
      (lo : l ≤ j) (hi : j < h) (q : Quiet p h x y) (exitPc : y.cursor = some ⟨s,h⟩)
      (rest : Plays p y as z) : Plays p x as z

theorem simulate {as : List Action} {z : State} (ok : check p) (a : Sync p x y)
    (play : Plays p x as z) : ∃ w, Plays p y as w ∧ Sync p z w := by
  induction play generalizing y with
  | stop => exact ⟨_,.stop _,a⟩
  | @act u t z act as out step _ ih =>
    have m := lockstep ok a out act
    rw [step] at m
    cases e : transition p y act with
    | none => rw [e] at m; cases m
    | some v =>
      rw [e] at m
      cases m with
      | some b =>
        obtain ⟨w,pw,sw⟩ := ih b
        exact ⟨w,.act (by rwa [← a.pc]) e pw,sw⟩
  | @skip u t z as s j l h pos region lo hi q exitPc _ ih =>
    simp only [check, Bool.and_eq_true] at ok
    have cert : confined p s l h := List.all_eq_true.mp ok.1.1.1.1.2 _ region
    have yp := a.pc.symm.trans pos
    obtain ⟨r,er,qr⟩ := rejoin cert a.left pos lo (Nat.le_of_lt hi)
    obtain ⟨v,ev,qv⟩ := rejoin cert a.right yp lo (Nat.le_of_lt hi)
    have eq := unique q qr exitPc rfl
    subst t
    have dead : live ⟨s,h⟩ = false := by simpa using (Bool.and_eq_true_iff.mp cert).1
    obtain ⟨w,pw,sw⟩ := ih (y := {y with cursor := some ⟨s,h⟩,regs := v})
      ⟨a.left,a.right,rfl,a.stack,a.returns,a.sys,er.trans (a.regs.1.trans ev.symm),
        by simp [dead]⟩
    exact ⟨w,.skip yp region lo hi qv rfl pw,sw⟩

/-- An interrupted local traversal exits to title precisely on a narration
instruction with syscom enabled. Such PCs need not coincide across profiles. -/
theorem interrupt {h : Nat} (pos : x.cursor = some c) (fetch : p.fetch c = some i)
    (safe : localOp c.pc h i.op) :
    transition p x .interrupt = some y ↔
      (∃ serial, i.op = .nar serial) ∧ x.syscomEnabled ∧ y = title p x := by
  simp only [transition,pos,fetch,Option.bind_eq_bind,Option.bind]
  cases op : i.op <;> simp [op,localOp] at safe
  all_goals cases sys : x.syscomEnabled <;> simp [execute,guard,sys,eq_comm, failure, Option.bind_eq_bind, Option.bind]

def observe (x : State) := (x.cursor,x.stack,x.syscomEnabled,erase x.regs)

private theorem matchesPlay {as : List Action} {o : Option Cursor × List Cursor × Bool × Store}
    (ok : check p) (a : Sync p x y) (run : ∃ z, Plays p x as z ∧ observe z = o) :
    ∃ w, Plays p y as w ∧ observe w = o := by
  obtain ⟨z,play,rfl⟩ := run
  obtain ⟨w,pw,b⟩ := simulate ok a play
  exact ⟨w,pw,by simp [observe,b.pc,b.stack,b.sys,b.regs.1]⟩

/-- Default and every in-bounds profile have the same observations after
any finite sequence of ordinary actions from the same title store. The PC
also identifies the exact next menu, event, write or return instruction. -/
theorem bisimulation (ok : check p) (n₁ n₂ : NameMode)
    (v₁ : validProfile p n₁) (v₂ : validProfile p n₂) (regs : Store) (as : List Action)
    (o : Option Cursor × List Cursor × Bool × Store) :
    (∃ z, Plays p {names := n₁,regs} as z ∧ observe z = o) ↔
    (∃ z, Plays p {names := n₂,regs} as z ∧ observe z = o) :=
  ⟨matchesPlay ok ⟨v₁,v₂,rfl,rfl,by simp,rfl,rfl,fun _ => rfl⟩,
   matchesPlay ok ⟨v₂,v₁,rfl,rfl,by simp,rfl,rfl,fun _ => rfl⟩⟩

/-- All potential interrupt PCs, in region order. This is a static inventory,
not a claim that every window is reachable from every entry history. -/
def windows (p : Program) := regions.map fun (s,l,h) =>
  (List.range' l (h-l)).filter fun j =>
    match p.fetch ⟨s,j⟩ with
    | some ⟨_,.nar _⟩ => true
    | _ => false

theorem interruptPCs : windows Generated.program = [
    [157] ++ List.range' 160 7, [116,119], [124,127], [224,227],
    List.range' 369 19 ++ List.range' 390 14 ++ List.range' 407 13 ++ List.range' 422 13,
    [732,738,741], [745,746,749,750,753,761,764], [302,305], [313,317,318,321,324],
    [370,371,374,375], [336,337,340,341]] := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem verified : check Generated.program = true := by decide +kernel

theorem generatedCensus : sites.length = 34 ∧ (sites.map fun t => (t.1,t.2.1)).Nodup ∧
    Generated.program.sceneList.length = 212 ∧ Generated.program.nameProfiles.size = 202 := by
  decide +kernel

/-- Local counterexample to raw action equivalence. From 2417:155, default
can interrupt at 157 while custom profile zero is still testing at 159.
The first missing profile cannot even perform the initial name check. -/
theorem boundary :
    let start := fun names => ({cursor := some ⟨2417,155⟩, names} : State)
    let actions := [Action.advance, .advance, .interrupt]
    replay Generated.program (start .steamDefault) actions = some {} ∧
    replay Generated.program (start (.custom 0)) actions = none ∧
    transition Generated.program (start (.custom 202)) .advance = none := by
  decide +kernel

end Clannad.NameEquiv
