import Clannad.GlobalInvariants
import Clannad.FormulaTruth
import Clannad.SkipBypass
import Clannad.SaveMeta
import Clannad.FlagBits

namespace Clannad.Verify.SchoolArchive
open Guide

/-- Automatic execution with exactly the listed dialog replies. -/
inductive Run (p : Program) : State → List Bool → State → Prop where
  | done {s} : Run p s [] s
  | advance {s t u bs} : transition p s .advance = some t → Run p t bs u → Run p s bs u
  | reply {s t u b bs} : transition p s (.answer b) = some t → Run p t bs u → Run p s (b::bs) u

private abbrev Env := Slot → Expr

private def substReg (v : Env) : Expr → Expr
  | .lit x => .lit x
  | .read r => v r
  | .bin op l r => .bin op (substReg v l) (substReg v r)

private def Models (r : Store) (v : Env) (s : Store) :=
  ∀ k, (v k).eval r = s.read k

private theorem subst_eval {r s : Store} {v : Env} (h : Models r v s) (e : Expr) :
    (substReg v e).eval r = e.eval s := by
  induction e <;> simp_all [substReg,Expr.eval,Models]

private def put (v : Env) (k : Slot) (e : Expr) : Env :=
  fun i => if i = k then e else v i

private theorem put_ok {r s : Store} {v : Env} (h : Models r v s) (k : Slot) (e : Expr) :
    Models r (put v k e) (s.write k (e.eval r)) := by
  intro i; simp [put,Store.read_write]; split <;> simp_all [Models]

private def unlocked : Expr := .bin .le (.lit 2) (.read ⟨.g,1007⟩)

/-- Resolve only the entry-mode test and literal comparisons. Unknown
achievement guards require certificates for both successor stores. -/
private def branches (mode : Bool) (e : Expr) (yes no : Unit → Bool) : Bool :=
  if e == unlocked then (if mode then yes () else no ())
  else match e with
    | .bin .eq (.lit x) (.lit y) => if x == y then yes () else no ()
    | _ => yes () && no ()

private theorem branches_ok {mode : Bool} {e : Expr} {yes no : Unit → Bool} {r : Store}
    (hm : (unlocked.eval r != 0) = mode) (h : branches mode e yes no = true) :
    (if e.eval r != 0 then yes () else no ()) = true := by
  unfold branches at h
  split at h
  · rename_i eq; simpa only [eq_of_beq eq,hm] using h
  split at h
  · split at h <;> simp_all [Expr.eval,truth]
  · simp_all

private abbrev Check := Cursor → List Cursor → List Bool → Env → Bool

private def follow (next : Check) (mode : Bool) (c : Cursor) (ks : List Cursor)
    (bs : List Bool) (v : Env) (op : Op) : Bool :=
  let d : Cursor := ⟨c.scene,c.pc+1⟩
  match op with
  | .set k e => next d ks bs (put v k (substReg v e))
  | .dialog k => match bs with
    | [] => false
    | b :: rest => next d ks rest (put v k (.lit (truth b)))
  | .test e j => branches mode (substReg v e) (fun _ => next d ks bs v)
      (fun _ => next ⟨c.scene,j⟩ ks bs v)
  | .go j => next ⟨c.scene,j⟩ ks bs v
  | .call sc j => next ⟨sc,j⟩ (d::ks) bs v
  | .syscom _ => next d ks bs v
  | .ret => match ks with
    | [] => false
    | k :: tail => next k tail bs v
  | _ => false

private def Valid (p : Program) (r : Store) (base : List Cursor) (goal : State → Prop)
    (next : Check) : Prop :=
  ∀ {c ks bs v s}, next c ks bs v = true → s.cursor = some c → s.stack = ks ++ base →
    Models r v s.regs → ∃ u, Run p s bs u ∧ goal u

private theorem follow_ok {p : Program} {r : Store} {base : List Cursor} {goal : State → Prop}
    {next : Check} {mode : Bool} {c : Cursor} {ks : List Cursor} {bs : List Bool}
    {v : Env} {s : State} {i : Instr} (ih : Valid p r base goal next)
    (hm : (unlocked.eval r != 0) = mode) (fetch : p.fetch c = some i)
    (h : follow next mode c ks bs v i.op = true) (pos : s.cursor = some c)
    (stk : s.stack = ks ++ base) (env : Models r v s.regs) :
    ∃ u, Run p s bs u ∧ goal u := by
  cases op : i.op <;> simp [op,follow] at h
  case dialog k => cases bs with
    | nil => contradiction
    | cons b rest =>
      let t := {s with cursor := some ⟨c.scene,c.pc+1⟩, regs := s.regs.write k (truth b)}
      obtain ⟨u,path,last⟩ := ih (s := t) h rfl stk (put_ok env k (.lit (truth b)))
      exact ⟨u,.reply (by simp [transition,pos,fetch,op,execute,t]) path,last⟩
  all_goals
    suffices step : ∃ t, transition p s .advance = some t ∧
        ∃ d us w, t.cursor = some d ∧ t.stack = us ++ base ∧ Models r w t.regs ∧
          next d us bs w = true from by
      obtain ⟨t,a,d,us,w,cur,stack,model,ok⟩ := step
      obtain ⟨u,path,last⟩ := ih ok cur stack model
      exact ⟨u,.advance a path,last⟩
  all_goals simp [transition,pos,fetch,op,execute,stk]
  all_goals try exact ⟨v,env,h⟩
  case call => exact ⟨⟨c.scene,c.pc+1⟩::ks,rfl,v,env,h⟩
  case set k e => exact ⟨_,by rw [← subst_eval env e]; apply put_ok env,h⟩
  case ret => cases ks <;> simp at h ⊢ <;> exact ⟨v,env,h⟩
  have arm := branches_ok hm h
  rw [subst_eval env] at arm
  split <;> simp_all <;> exact ⟨v,env,arm⟩

private def walk (p : Program) (mode : Bool) (stop : Cursor) (accept : Env → Bool) :
    Nat → Check
  | 0 => fun _ _ _ _ => false
  | n+1 => fun c ks bs v =>
    if c == stop then ks.isEmpty && bs.isEmpty && accept v
    else (p.fetch c).any fun i => follow (walk p mode stop accept n) mode c ks bs v i.op

private theorem walk_ok {p : Program} {mode : Bool} {stop : Cursor} {accept : Env → Bool}
    {r : Store} {base : List Cursor} (hm : (unlocked.eval r != 0) = mode) (n : Nat) :
    Valid p r base (fun u => u.cursor = some stop ∧ u.stack = base ∧
      ∃ w, Models r w u.regs ∧ accept w = true) (walk p mode stop accept n) := by
  induction n with
  | zero => exact fun h => by contradiction
  | succ n ih =>
    intro c ks bs v s h pos stk env
    simp only [walk,beq_iff_eq] at h
    split at h
    · simp at h
      obtain ⟨⟨rfl,rfl⟩,ok⟩ := h
      exact ⟨s,.done,by subst c; exact pos,stk,v,env,ok⟩
    cases fetch : p.fetch c <;> simp [fetch] at h
    exact follow_ok ih hm fetch h pos stk env

/-- The full transfer block includes three slots outside the guide projection. -/
def pairs : List (Nat × Nat) :=
  [(29,51),(31,52),(610,53),(831,54),(613,55),(601,56),(17,57),
   (14,59),(826,58),(21,60),(18,61),(611,62),(23,50),(833,63)]

def fields (school : SchoolSave) := school.records.flatMap fun r => r.answers.flatMap fun a =>
  a.flags ++ a.require.getD #[] ++ a.absent.getD #[]

private def archive (x : Nat × Nat) : Slot := ⟨.g,x.2⟩
private def localSlot (x : Nat × Nat) : Slot := ⟨.f,x.1⟩

private def stored (school : SchoolSave) (save : Bool) (v : Env) :=
  v ⟨.g,school.requires⟩ == .lit 1 && pairs.all fun x =>
    v (archive x) == .read (if save then localSlot x else archive x)

private def restored (v : Env) :=
  pairs.all fun x => v (localSlot x) == .read (archive x)

def replies (mode answer : Bool) := if mode then [answer] else []

def overwrite (school : SchoolSave) (mode answer : Bool) :=
  !mode || answer == school.overwriteAnswer

private def scenario (p : Program) (school : SchoolSave) (start : Cursor) (mode answer : Bool) :=
  walk p mode ⟨6514,372⟩ (stored school (overwrite school mode answer)) 40
    start [] (replies mode answer) .read

open GlobalInvariants

def bitSlot (k : Slot) :=
  [Slot.mk .f 826,⟨.f,833⟩,⟨.g,58⟩,⟨.g,63⟩].contains k

/-- An imported register bank may be used by the Boolean decoder only
after validation. Passing this test supplies no school play history. -/
def importBits (r : Store) :=
  [58,63].all fun j => r.read ⟨.g,j⟩ == 0 || r.read ⟨.g,j⟩ == 1

def copies (p : Program) := pairs.enum.all fun (i,x) =>
  (p.fetch ⟨6514,351+i⟩).any (·.op == .set (archive x) (.read (localSlot x))) &&
  (p.fetch ⟨6800,i⟩).any (·.op == .set (localSlot x) (.read (archive x)))

private def modeSlot : Slot := ⟨.g,1007⟩
private def clearSlot : Slot := ⟨.g,1⟩
private def pending : Slot := ⟨.f,1090⟩
private def next (c : Cursor) := {c with pc := c.pc+1}
private def saving (c : Cursor) := c.scene == 6514 && 340 ≤ c.pc && c.pc ≤ 364
private def loading (c : Cursor) := c.scene == 6800 && c.pc < 14
private def outside (c : Cursor) := (!saving c || c.pc == 340) && !loading c

def after (sc : Nat) := [6800,6801,6802,6803,7000,7200,3001].contains sc
def zone (af : Bool) (c : Cursor) :=
  if af then [6800,6801,6802,6803,7000,7200,3001,6900,7100,9054,9079,9081,9082,9600,9999].contains c.scene &&
    (c.scene != 7100 || 568 ≤ c.pc)
  else !after c.scene
private def safe (af : Bool) (c : Cursor) := outside c && zone af c

private def edges (af : Bool) (c : Cursor) : Op → Bool
  | .call sc pc => safe af (next c) && safe af ⟨sc,pc⟩
  | .jump sc pc => safe af ⟨sc,pc⟩
  | .test _ pc => safe af (next c) && safe af ⟨c.scene,pc⟩
  | .go pc => safe af ⟨c.scene,pc⟩
  | .returnmenu | .ret => true
  | _ => safe af (next c)

private def marker (c : Cursor) (i : Instr) (b : Bool) :=
  (if b then c.scene == 6514 else c.scene == 6800) &&
    (if b then i.line == 738 && i.op == .set ⟨.g,63⟩ (.read ⟨.f,833⟩)
     else i.line == 21 && i.op == .set ⟨.f,833⟩ (.read ⟨.g,63⟩))

private def plain (c : Cursor) (i : Instr) :=
  ([false,true].all fun af => !zone af c || edges af c i.op) && !marker c i true && !marker c i false &&
    i.op.destination != some modeSlot && i.op.destination != some clearSlot &&
    pairs.all fun x => i.op.destination != some (archive x)

private def line (sc pc : Nat) (i : Instr) :=
  let c : Cursor := ⟨sc,pc⟩
  if saving c || loading c then true else plain c i

private def layout (p : Program) :=
  checkProgramAt p line fun sc b n =>
    (List.range' b n).all fun pc => line sc pc ⟨0,.nar none⟩

/-- Protect the transaction from branches into its interior. During the
decision block all writes preserve both sides of the fourteen copies. -/
private def setup (pc : Nat) (op : Op) :=
  let writable := fun k => k != modeSlot && pairs.all (fun x => k != archive x && k != localSlot x)
  if pc == 347 then op == .test unlocked 350
  else if pc == 350 then op == .test (.bin .eq (.read pending) (.lit 1)) 368
  else match op with
    | .test _ j => pc < 346 && 341 ≤ j && j ≤ 346
    | .set k e => writable k && (pc != 346 || (k == pending && e == .lit 1))
    | .dialog k => writable k && pc == 348
    | _ => false

private def copied (n : Nat) (x : Nat × Nat) := (pairs.take n).contains x

private def transfer (save : Bool) (n : Nat) (i : Instr) :=
  let c : Cursor := if save then ⟨6514,351+n⟩ else ⟨6800,n⟩
  let dst := if save then archive else localSlot
  let src := if save then localSlot else archive
  marker c i save == (n == 13) && !marker c i (!save) &&
  match i.op with
  | .set k e =>
    k != modeSlot && k != ⟨.f,615⟩ && pairs.all fun x =>
      k != src x && (if k == dst x then e == .read (src x) && copied (n+1) x
        else copied (n+1) x == copied n x)
  | _ => false

def audit (p : Program) :=
  FlagBits.audit bitSlot p && SaveMeta.unlock p schoolClearFlags &&
  p.entries.all (fun e => if e.scene == 6800 then e.guard == .bin .ge (.read modeSlot) (.lit 2) else safe false ⟨e.scene,0⟩) &&
  layout p && copies p &&
  (List.range' 340 11).all (fun pc => (p.fetch ⟨6514,pc⟩).any fun i =>
    setup pc i.op && !marker ⟨6514,pc⟩ i true && !marker ⟨6514,pc⟩ i false) &&
  (List.range 14).all fun n =>
    (p.fetch ⟨6514,351+n⟩).any (transfer true n) &&
    (p.fetch ⟨6800,n⟩).any (transfer false n)

def check (p : Program) (school : SchoolSave) (start : Cursor) (gate : Expr) : Bool :=
  let flags := fields school
  let visible := pairs.filter fun x => ![50,53,54].contains x.2
  let entry := Expr.bin .ge (.read ⟨.g,1007⟩) (.lit 2)
  audit p && flags.all (fun i => visible.any (·.2 == i)) && visible.all (fun x => flags.contains x.2) &&
    school.requires == 1 && p.mode == ⟨.g,1007⟩ && gate == entry &&
    p.entries[1]?.any (fun e => e.guard == entry && e.scene == 6800) &&
    (p.fetch ⟨6514,372⟩).any (·.op == .returnmenu) &&
    walk p true ⟨6800,14⟩ restored 15 ⟨6800,0⟩ [] [] .read &&
    [false,true].all fun mode => [false,true].all (scenario p school start mode)

variable {p : Program} {school : SchoolSave} {start : Cursor} {gate : Expr} {s : State}

/-- The actual AFTER STORY entry restores every archived value, even when
the preceding title state came from an interrupt or a declined overwrite. -/
theorem restore_sound (ok : check p school start gate = true)
    (idle : s.cursor = none) (enabled : gate.eval s.regs ≠ 0) :
    ∃ t u, transition p s (.enter 1) = some t ∧ Run p t [] u ∧
      u.cursor = some ⟨6800,14⟩ ∧ ∀ x ∈ pairs,
        u.regs.read ⟨.f,x.1⟩ = s.regs.read ⟨.g,x.2⟩ := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨_,rfl⟩,entry⟩,_⟩,load⟩,_⟩ := ok
  cases e : p.entries[1]? <;> simp [e] at entry
  let t : State := {names := s.names, cursor := some ⟨6800,0⟩, regs := s.regs.filter (·.1.bank == .g)}
  have mode : (unlocked.eval t.regs != 0) = true := by simpa [unlocked,t,Expr.eval,Store.read_persistent,truth] using enabled
  obtain ⟨u,path,pos,_,w,model,pass⟩ := walk_ok (p := p) (s := t) (base := []) mode 15 load rfl rfl (fun _ => rfl)
  refine ⟨t,u,by simp [transition,idle,enterTitle,e,entry,guard,enabled,t],path,pos,?_⟩
  intro x hx
  have eq := eq_of_beq (List.all_eq_true.mp pass x hx)
  change u.regs.read (localSlot x) = _
  rw [← model,eq]
  exact Store.read_persistent s.regs x.2

private theorem kept {t : State} {i : Nat} (hne : (⟨.g,i⟩ : Slot) ≠ p.mode) :
    (title p t).regs.read ⟨.g,i⟩ = t.regs.read ⟨.g,i⟩ := by
  simp [title,GlobalInvariants.titleUpdate_read_ne hne,Store.read_persistent]

/-- From any store and caller stack, locked mode copies automatically.
Unlocked mode asks exactly once. A refusal preserves the previous archive,
while accepting replaces all fourteen cells with the corresponding locals. -/
theorem save_sound (ok : check p school start gate = true) (pos : s.cursor = some start)
    (answer : Bool) :
    let mode := gate.eval s.regs != 0
    ∃ t, Run p s (replies mode answer) t ∧ transition p t .advance = some (title p t) ∧
      (title p t).regs.read ⟨.g,school.requires⟩ = 1 ∧
      ∀ x ∈ pairs, (title p t).regs.read ⟨.g,x.2⟩ =
        s.regs.read (if overwrite school mode answer then ⟨.f,x.1⟩ else ⟨.g,x.2⟩) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_,req⟩,slot⟩,eq⟩,_⟩,stop⟩,_⟩,runs⟩ := ok
  intro mode
  have hm : (unlocked.eval s.regs != 0) = mode := by simp [mode,eq,unlocked,Expr.eval]
  have bits : ∀ b : Bool, b ∈ [false,true] := by decide
  have run := List.all_eq_true.mp (List.all_eq_true.mp runs mode (bits _)) answer (bits _)
  unfold scenario at run
  obtain ⟨t,path,endPos,_,w,model,pass⟩ := walk_ok (p := p) (s := s) (base := s.stack) hm 40 run pos rfl (fun _ => rfl)
  cases fetch : p.fetch ⟨6514,372⟩ <;> simp [fetch] at stop
  refine ⟨t,path,by simp [transition,endPos,fetch,stop,execute],?_,?_⟩
  · have clear := eq_of_beq (Bool.and_eq_true_iff.mp pass).1
    rw [kept (by rw [req,slot]; decide),← model,clear]
    rfl
  intro x hx
  have ne : ∀ y ∈ pairs, (⟨.g,y.2⟩ : Slot) ≠ p.mode := by rw [slot]; decide
  have copied := eq_of_beq (List.all_eq_true.mp (Bool.and_eq_true_iff.mp pass).2 x hx)
  rw [kept (ne x hx),← model]
  exact congrArg (fun e : Expr => e.eval s.regs) copied



variable {t : State} {a : Action} {c : Cursor} {i : Instr}
  {cards : List CardSite} {q : SkipBypass.Spec} {m : Choices} {es : FormulaEvents}

structure Log where
  current : List String := []
  saved : List String := []
  loaded : List String := []

variable {l : Log}

def observe (p : Program) (q : SkipBypass.Spec) (s : State) (a : Action) (m : Choices) (l : Log) :=
  match s.cursor with
  | none => {saved := l.saved : Log}
  | some c =>
    let now := SkipBypass.log q s a m.current l.current
    let u := {l with current := now}
    if a == Action.advance && schoolTransfer p c true then {u with saved := l.current}
    else if a == Action.advance && schoolTransfer p c false then {u with loaded := l.saved}
    else u

/-- One action stream drives all three observation folds. The initial
store is empty. An imported store cannot supply a prior run. -/
inductive Session (p : Program) (cards : List CardSite) (q : SkipBypass.Spec) :
    State → Choices → FormulaEvents → Log → Prop where
  | fresh (names : NameMode) : Session p cards q {names} {} {} {}
  | step {s t m es l a} : Session p cards q s m es l → transition p s a = some t →
      Session p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
        (observe p q s a m l)

def Prefix (p : Program) (s : State) (xs : MenuVisits) :=
  ∃ e ∈ p.entries, ∃ (r : Store) (names : NameMode),
    EventNecessity.Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s

structure Current (p : Program) (cards : List CardSite) (q : SkipBypass.Spec)
    (s : State) (m : Choices) (es : FormulaEvents) (l : Log) : Prop where
  choices : Prefix p s m.current
  formula : FormulaTruth.Run p cards s m es
  skip : SkipBypass.Play p q s m.current l.current

def Same (u v : Store) := ∀ x ∈ pairs, u.read (localSlot x) = v.read (localSlot x)

def Origin (p : Program) (r : Store) (xs : MenuVisits) :=
  ∃ u : State, u.cursor = some ⟨6514,340⟩ ∧ Prefix p u xs ∧ Same r u.regs

/-- Skip watches use the strict prefix. Formula observations at the
commit instruction itself are collected before the formula transfer. -/
def Accepted (p : Program) (cards : List CardSite) (q : SkipBypass.Spec)
    (r : Store) (xs : MenuVisits) (ev : FormulaEventSet) (ids : List String) :=
  ∃ u h f w, Current p cards q u h f w ∧ u.cursor = some ⟨6514,364⟩ ∧
    schoolTransfer p ⟨6514,364⟩ true ∧ Origin p u.regs h.current ∧
    r = u.regs ∧ xs = h.current ∧ ev = (FormulaTruth.collect cards u .advance h f).current ∧
    ids = w.current

def Snapshot (p : Program) (cards : List CardSite) (q : SkipBypass.Spec)
    (r : Store) (xs : Option MenuVisits) (ev : FormulaEventSet) (ids : List String) :=
  match xs with
  | none => r = [] ∧ ev = ({} : FormulaEventSet) ∧ ids = []
  | some ys => Accepted p cards q r ys ev ids

def Bank (r : Store) (s : State) (n : Nat) :=
  ∀ x ∈ pairs, s.regs.read (archive x) =
    if copied n x then s.regs.read (localSlot x) else r.read (localSlot x)

/-- Executed cursors since the last restore, newest first. Shared helpers
are restricted by the same control-flow audit as the transaction. -/
inductive Story (p : Program) (u : State) : List Cursor → State → Prop where
  | nil : Story p u [] u
  | step {s t a c cs} : Story p u cs s → s.cursor = some c → zone true c →
      loading c = false → transition p s a = some t → t.cursor.isSome →
      Story p u (c::cs) t

def Loaded (p : Program) (cards : List CardSite) (q : SkipBypass.Spec)
    (s : State) (m : Choices) (es : FormulaEvents) (l : Log) :=
  ∃ r xs, Accepted p cards q r xs es.loaded l.loaded ∧ m.loaded = some xs ∧
    ∃ u : State, u.cursor = some ⟨6800,14⟩ ∧ u.stack = [] ∧ u.regs.read ⟨.f,615⟩ = 0 ∧
      Same u.regs r ∧ EventNecessity.Run p u m.current s ∧ Bank r u 0 ∧ ∃ cs, Story p u cs s

private def Locked (s : State) := s.regs.read modeSlot < 2 ∧ s.regs.read clearSlot ≠ 1

private def Idle (r : Store) (s : State) (m : Choices) :=
  Bank r s 0 ∧ (m.saved = none → Locked s)

private def Prep (r : Store) (p : Program) (s : State) (m : Choices) (pc : Nat) :=
  Origin p s.regs m.current ∧ Bank r s (pc-351) ∧
    (m.saved = none → s.regs.read modeSlot < 2 ∧
      (pc = 347 ∨ pc = 350 → s.regs.read pending = 1) ∧ pc ≠ 348 ∧ pc ≠ 349)

private def Loading (r : Store) (s : State) (m : Choices) (n : Nat) :=
  Bank r s 0 ∧ m.saved ≠ none ∧ m.current = [] ∧ s.stack = [] ∧ s.regs.read ⟨.f,615⟩ = 0 ∧
    ∀ x ∈ pairs, copied n x → s.regs.read (localSlot x) = r.read (localSlot x)

private def Active (r : Store) (p : Program) (cards : List CardSite) (q : SkipBypass.Spec)
    (s : State) (m : Choices) (es : FormulaEvents) (l : Log) (c : Cursor) :=
  Current p cards q s m es l ∧
  if loading c then Loading r s m c.pc
  else ∃ af, zone af c ∧ (∀ j ∈ s.stack, safe af j) ∧
    (af → Loaded p cards q s m es l) ∧
    (if saving c then Prep r p s m c.pc else Idle r s m)

def Consistent (p : Program) (cards : List CardSite) (q : SkipBypass.Spec)
    (s : State) (m : Choices) (es : FormulaEvents) (l : Log) :=
  ∃ r, Snapshot p cards q r m.saved es.saved l.saved ∧
    match s.cursor with
    | none => Idle r s m
    | some c => Active r p cards q s m es l c

private theorem markers (f : p.fetch c = some i) (b : Bool) :
    schoolTransfer p c b = marker c i b := by simp [schoolTransfer,f,marker]

private theorem audit_ok (ok : check p school start gate) : audit p := by
  simp only [check,Bool.and_eq_true] at ok
  exact ok.1.1.1.1.1.1.1.1.1


private theorem collect_banks (cards : List CardSite) (s : State) (a : Action)
    (m : Choices) (es : FormulaEvents) :
    (FormulaTruth.collect cards s a m es).saved = es.saved ∧
    (FormulaTruth.collect cards s a m es).loaded = es.loaded := by
  induction cards generalizing es with
  | nil => exact ⟨rfl,rfl⟩
  | cons z zs ih =>
    simp only [FormulaTruth.collect,List.foldl_cons]
    split
    · exact ih (es.record z)
    · exact ih es

private theorem noEnter (pos : s.cursor = some c) (step : transition p s a = some t) :
    ∀ j, a ≠ .enter j := by
  rintro j rfl
  cases f : p.fetch c <;> simp [transition,pos,f] at step
  rename_i i
  cases h : i.op <;> simp [h,execute] at step

private theorem current_step (h : Current p cards q s m es l) (pos : s.cursor = some c)
    (step : transition p s a = some t) (stay : t.cursor.isSome) :
    Current p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  have inside : s.cursor.isSome := by simp [pos]
  obtain ⟨e,he,r,n,path⟩ := h.choices
  have path' := EventNecessity.Run.snoc path inside step stay
  have skip := SkipBypass.Play.step h.skip inside step stay
  have events := FormulaTruth.Run.step h.formula inside step stay
  refine ⟨⟨e,he,r,n,?_⟩,?_,?_⟩
  all_goals
    cases a
    case enter => exact (noEnter pos step _ rfl).elim
    all_goals try exact events
    all_goals simp only [recordChoice,pos,observe]
    all_goals repeat' split
    all_goals assumption

private theorem unchanged (pos : s.cursor = some c) (step : transition p s a = some t)
    (ns : schoolTransfer p c true = false) (nl : schoolTransfer p c false = false) :
    let h := recordChoice p m s a
    let f := FormulaTruth.record p cards s a m es
    let w := observe p q s a m l
    h.saved = m.saved ∧ f.saved = es.saved ∧ w.saved = l.saved ∧
    (zone true c → loading c = false → t.cursor.isSome → Loaded p cards q s m es l → Loaded p cards q t h f w) := by
  have b := collect_banks cards s a m es
  have inside : s.cursor.isSome := by simp [pos]
  cases a
  case enter => exact (noEnter pos step _ rfl).elim
  all_goals
    simp only [recordChoice,FormulaTruth.record,FormulaTruth.update,observe,pos,ns,nl,
      Bool.and_false,Bool.false_eq_true,if_false,b.1,b.2,true_and,Loaded]
    rintro story off stay ⟨r,xs,ok,eq,u,pc,stk,z,same,run,bank,cs,path⟩
    exact ⟨r,xs,ok,eq,u,pc,stk,z,same,.snoc run inside step stay,bank,_,
      .step path pos story off step stay⟩


variable {r : Store} {af : Bool}

private theorem bank_keep (b : Bank r s 0)
    (h : ∀ x ∈ pairs, t.regs.read (archive x) = s.regs.read (archive x)) : Bank r t 0 :=
  fun x hx => (h x hx).trans (b x hx)

private theorem exit_idle (unlock : SaveMeta.unlock p schoolClearFlags)
    (h : Idle r s m) : Idle r (title p s) m := by
  have mode : p.mode = modeSlot := by
    simp only [SaveMeta.unlock,Bool.and_eq_true,beq_iff_eq] at unlock
    exact unlock.1.1.2
  refine ⟨bank_keep h.1 (fun x hx => kept ?_),fun empty => ⟨?_,?_⟩⟩
  · rw [mode]
    exact (show ∀ y ∈ pairs, archive y ≠ modeSlot by decide) x hx
  · have entry := (Bool.and_eq_true_iff.mp unlock).2
    cases f : p.entries[1]? <;> simp [f] at entry
    have blocked := mt (SaveMeta.unlock_sound unlock s).mp (by
      rintro (on|all)
      · exact Int.not_le.mpr (h.2 empty).1 on
      · exact (h.2 empty).2 (all 1 (by decide)))
    change (title p s).regs.read ⟨.g,1007⟩ < 2
    simp [transition,title,enterTitle,f,entry.2,Expr.eval,truth,guard] at blocked
    exact Int.not_le.mp blocked
  · rw [show clearSlot = ⟨.g,1⟩ from rfl,kept (by rw [mode]; decide)]
    exact (h.2 empty).2

private def Stack (af : Bool) (s : State) := ∀ d ∈ s.stack, safe af d

private theorem ordinary (unlock : SaveMeta.unlock p schoolClearFlags) (h : Idle r s m)
    (stk : Stack af s) (op : Op) (step : execute p s c op a = some t)
    (edge : edges af c op) (wm : op.destination != some modeSlot)
    (wc : op.destination != some clearSlot)
    (wa : ∀ x ∈ pairs, op.destination != some (archive x)) :
    Idle r t m ∧ ∀ d, t.cursor = some d → Stack af t ∧ safe af d := by
  revert edge wm wc wa
  apply execute_cases (motive := fun o _ u => edges af c o →
    (o.destination != some modeSlot) → (o.destination != some clearSlot) →
    (∀ x ∈ pairs, o.destination != some (archive x)) →
    Idle r u m ∧ ∀ d, u.cursor = some d → Stack af u ∧ safe af d) step
  all_goals intros; rename_i ed md cl ar
  all_goals simp only [edges,Op.destination,Bool.and_eq_true,bne_iff_ne,ne_eq,Option.some.injEq] at ed md cl ar
  all_goals try exact ⟨exit_idle unlock h,by simp [title]⟩
  all_goals try exact ⟨h,fun _ eq => by cases eq; exact ⟨stk,ed⟩⟩
  case test =>
    split
    · exact ⟨h,fun _ eq => by cases eq; exact ⟨stk,ed.1⟩⟩
    · exact ⟨h,fun _ eq => by cases eq; exact ⟨stk,ed.2⟩⟩
  case call =>
    refine ⟨h,fun _ eq => ?_⟩
    cases eq
    exact ⟨fun d hd => (List.mem_cons.mp hd).elim (fun e => e.symm ▸ ed.1) (stk d),ed.2⟩
  case ret =>
    split
    · exact ⟨exit_idle unlock h,by simp [title]⟩
    · rename_i d ds e
      unfold Stack at stk
      rw [e] at stk
      exact ⟨h,fun _ eq => by cases eq; exact ⟨fun j hj => stk j (by simp [hj]),stk d (by simp)⟩⟩
  all_goals
    refine ⟨⟨bank_keep h.1 (fun x hx => ?_),fun no => ?_⟩,fun d eq => by cases eq; exact ⟨stk,ed⟩⟩
    · simp [Store.read_write,Ne.symm (ar x hx)]
    · simpa only [Locked,Store.read_write,if_neg (Ne.symm md),if_neg (Ne.symm cl)] using h.2 no


private theorem free_state (snap : Snapshot p cards q r m.saved es.saved l.saved)
    (idle : Idle r s m) (pos : s.cursor = some c) (cur : Current p cards q s m es l)
    (safe' : safe af c) (stk : Stack af s) (load : af → Loaded p cards q s m es l) :
    Consistent p cards q s m es l := by
  refine ⟨r,snap,?_⟩
  simp only [pos,Active]
  simp only [safe,outside,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at safe'
  rw [if_neg (by simp [safe'.1.2])]
  refine ⟨cur,af,safe'.2,stk,load,?_⟩
  split
  · rename_i on
    have pc := safe'.1.1.resolve_left (by simp [on])
    have sc := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp on).1).1
    have eq : c = ⟨6514,340⟩ := by cases c; simp_all
    exact ⟨⟨s,eq ▸ pos,cur.choices,fun _ _ => rfl⟩,by simpa [pc] using idle.1,
      fun no => by simp [pc,(idle.2 no).1]⟩
  · exact idle

private theorem plain_step (ok : audit p) (pos : s.cursor = some c) (step : transition p s a = some t)
    (off : saving c = false) (nl : loading c = false)
    (snap : Snapshot p cards q r m.saved es.saved l.saved)
    (idle : Idle r s m) (cur : Current p cards q s m es l)
    (z : zone af c) (stk : Stack af s) (load : af → Loaded p cards q s m es l) :
    Consistent p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  simp only [audit,Bool.and_eq_true] at ok
  cases f : p.fetch c <;> simp [transition,pos,f] at step
  have pass := checkProgramAt_sound (show layout p from ok.1.1.1.2) (by
    intro sc b n j hall lo hi ln ser
    have v := List.all_eq_true.mp hall j (by simp; omega)
    simpa [line,plain,marker,Op.destination,edges] using v) f
  simp only [line,off,nl,Bool.false_or,Bool.false_eq_true,if_false,plain,Bool.and_eq_true,
    List.all_eq_true,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨⟨ed,ns⟩,no⟩,wm⟩,wc⟩,wa⟩ := pass
  have edge := ed af (by cases af <;> simp)
  simp only [z,Bool.not_true,Bool.false_or] at edge
  obtain ⟨bank,more⟩ := ordinary ok.1.1.1.1.1.2 idle stk _ step edge wm wc wa
  have run : transition p s a = some t := by simpa [transition,pos,f] using step
  obtain ⟨hm,hf,hw,hl⟩ := unchanged (m := m) (cards := cards) (es := es) (q := q) (l := l)
    pos run ((markers f _).trans ns) ((markers f _).trans no)
  have snap' : Snapshot p cards q r (recordChoice p m s a).saved
      (FormulaTruth.record p cards s a m es).saved (observe p q s a m l).saved := by
    rwa [hm,hf,hw]
  have bank' : Idle r t (recordChoice p m s a) := ⟨bank.1,fun h => bank.2 (hm.symm.trans h)⟩
  cases pc : t.cursor with
  | none => exact ⟨r,snap',by simpa only [pc] using bank'⟩
  | some d =>
    have stay : t.cursor.isSome := by simp [pc]
    exact free_state snap' bank' pc (current_step cur pos run stay) (more d pc).2
      (more d pc).1 (fun on => hl (on ▸ z) nl stay (load on))


private theorem copied_all (x : Nat × Nat) (hx : x ∈ pairs) : copied 14 x :=
  (show ∀ y ∈ pairs, copied 14 y = true by decide) x hx

private theorem save_copy {n : Nat} (pass : transfer true n i) (op : execute p s c i.op a = some t)
    (bank : Bank r s n) :
    a = .advance ∧ t.cursor = some (next c) ∧ t.stack = s.stack ∧
    Same t.regs s.regs ∧ t.regs.read modeSlot = s.regs.read modeSlot ∧ Bank r t (n+1) := by
  cases eq : i.op <;> simp [transfer,eq] at pass
  cases a <;> simp [eq,execute] at op
  subst t
  obtain ⟨_,⟨md,_⟩,all⟩ := pass
  refine ⟨rfl,rfl,rfl,fun x hx => ?_,by simp [Store.read_write,Ne.symm md],fun x hx => ?_⟩
  · simp [Store.read_write,Ne.symm (all x.1 x.2 hx).1]
  · obtain ⟨off,w⟩ := all x.1 x.2 hx
    simp only [Store.read_write,if_neg (Ne.symm off)]
    split at w
    · rename_i same
      simp [same,w.1,w.2,Expr.eval]
    · rename_i ne
      rw [if_neg (Ne.symm ne),w,bank x hx]

private theorem load_copy {n : Nat} (pass : transfer false n i) (op : execute p s c i.op a = some t)
    (h : Loading r s m n) :
    a = .advance ∧ t.cursor = some (next c) ∧ Loading r t m (n+1) := by
  cases eq : i.op <;> simp [transfer,eq] at pass
  cases a <;> simp [eq,execute] at op
  subst t
  obtain ⟨_,⟨_,z⟩,all⟩ := pass
  obtain ⟨bank,has,cur,stk,zero,read⟩ := h
  refine ⟨rfl,rfl,bank_keep bank (fun x hx => ?_),has,cur,stk,?_,fun x hx mem => ?_⟩
  · simp [Store.read_write,Ne.symm (all x.1 x.2 hx).1]
  · simp [Store.read_write,Ne.symm z,zero]
  · have w := (all x.1 x.2 hx).2
    split at w
    · rename_i same
      simp [same,w.1,Expr.eval,Store.read_write,bank x hx,copied]
    · rename_i ne
      rw [Store.read_write,if_neg (Ne.symm ne)]
      exact read x hx (w ▸ mem)


private theorem restore_step (ok : audit p) {n : Nat} (lt : n < 14)
    (pos : s.cursor = some ⟨6800,n⟩) (step : transition p s a = some t)
    (snap : Snapshot p cards q r m.saved es.saved l.saved)
    (cur : Current p cards q s m es l) (h : Loading r s m n) :
    Consistent p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  have get := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    n (List.mem_range.mpr lt))).2
  cases f : p.fetch ⟨6800,n⟩ <;> simp only [f,Option.any] at get
  · contradiction
  rename_i i
  have pass := get
  obtain ⟨rfl,pc,load⟩ := load_copy pass (by simpa [transition,pos,f] using step :
    execute p s ⟨6800,n⟩ i.op a = some t) h
  have marker' := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1
  simp only [Bool.false_eq_true,if_false,Bool.not_false,Bool.not_eq_true'] at marker'
  have ns := (markers f true).trans marker'.2
  have nl := (markers f false).trans (eq_of_beq marker'.1)
  have stay : t.cursor.isSome := by simp [pc]
  have cr := current_step cur pos step stay
  have cf := collect_banks cards s .advance m es
  by_cases last : n = 13
  · subst n
    obtain ⟨bank,has,empty,stk,z,read⟩ := load
    apply free_state (r := r) (af := true) _ _ pc cr (by decide)
    · simp [Stack,stk]
    · intro _
      cases value : m.saved with
      | none => exact (has value).elim
      | some xs =>
        rw [value] at snap
        simp only [Loaded,FormulaTruth.record,FormulaTruth.update,recordChoice,observe,pos,
          ns,nl,beq_self_eq_true,Bool.true_and,Bool.false_eq_true,if_true,if_false,
          FormulaEvents.transfer,cf.1,value,empty]
        exact ⟨r,xs,snap,rfl,t,pc,stk,z,fun x hx => read x hx (copied_all x hx),.nil,bank,[],.nil⟩
    · simpa [recordChoice,FormulaTruth.record,FormulaTruth.update,observe,pos,ns,nl,
        FormulaEvents.transfer,cf.1] using snap
    · exact ⟨bank,by simp [recordChoice,pos,ns,nl,has]⟩
  · have no : schoolTransfer p ⟨6800,n⟩ false = false := by simp [nl,last]
    refine ⟨r,?_,?_⟩
    · simpa [recordChoice,FormulaTruth.record,FormulaTruth.update,observe,pos,ns,no,cf.1] using snap
    · simp only [pc,Active]
      exact ⟨cr,by simpa [loading,next,show n+1 < 14 by omega,recordChoice,pos,ns,no] using load⟩


private theorem saving_step (ok : audit p) {n : Nat} (lt : n < 14)
    (pos : s.cursor = some ⟨6514,351+n⟩) (step : transition p s a = some t)
    (snap : Snapshot p cards q r m.saved es.saved l.saved)
    (cur : Current p cards q s m es l) (stk : Stack false s)
    (h : Prep r p s m (351+n)) :
    Consistent p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  have pass := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2
    n (List.mem_range.mpr lt))).1
  cases f : p.fetch ⟨6514,351+n⟩ <;> simp only [f,Option.any] at pass
  · contradiction
  rename_i i
  obtain ⟨rfl,pc,stack,same,mode,bank⟩ := save_copy pass (by simpa [transition,pos,f] using step :
    execute p s ⟨6514,351+n⟩ i.op a = some t) (r := r) (by have b := h.2.1; rw [show 351+n-351 = n by omega] at b; exact b)
  have mark := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pass).1
  simp only [if_true,Bool.not_true,Bool.not_eq_true'] at mark
  have nl := (markers f false).trans mark.2
  have ns := (markers f true).trans (eq_of_beq mark.1)
  have stay : t.cursor.isSome := by simp [pc]
  have cr := current_step cur pos step stay
  have stk' : Stack false t := by simpa only [Stack,stack] using stk
  by_cases last : n = 13
  · subst n
    apply free_state (r := s.regs) (af := false) _ _ pc cr (by decide) stk' (by simp)
    · simp only [recordChoice,FormulaTruth.record,FormulaTruth.update,observe,pos,ns,nl,
        beq_self_eq_true,Bool.true_and,Bool.false_eq_true,if_true,if_false,FormulaEvents.transfer,Snapshot]
      exact ⟨s,m,es,l,cur,pos,ns,h.1,rfl,rfl,rfl,rfl⟩
    · refine ⟨fun x hx => ?_,by simp [recordChoice,pos,ns]⟩
      rw [bank x hx,if_pos (copied_all x hx)]
      exact same x hx
  · have no : schoolTransfer p ⟨6514,351+n⟩ true = false := by simp [ns,last]
    have origin : Origin p t.regs m.current := by
      obtain ⟨u,loc,path,eq⟩ := h.1
      exact ⟨u,loc,path,fun x hx => (same x hx).trans (eq x hx)⟩
    have cf := collect_banks cards s .advance m es
    refine ⟨r,?_,?_⟩
    · simpa [recordChoice,FormulaTruth.record,FormulaTruth.update,observe,pos,no,nl,cf.1] using snap
    · simp only [pc,Active,loading,next,show (6514 == 6800) = false by decide,
        Bool.false_and,Bool.false_eq_true,if_false]
      refine ⟨cr,false,rfl,stk',by simp,?_⟩
      have save : saving ⟨6514,351+n+1⟩ := by simp [saving]; omega
      simp only [save,if_true,recordChoice,pos,no,nl,Bool.false_eq_true,if_false]
      refine ⟨origin,by rwa [show 351+n+1-351 = n+1 by omega],fun empty => ?_⟩
      exact ⟨mode ▸ (h.2.2 empty).1,by omega,by omega,by omega⟩


private theorem setup_step {j : Nat} (lo : 340 ≤ j) (hi : j ≤ 350) (pass : setup j i.op)
    (op : execute p s ⟨6514,j⟩ i.op a = some t) (prep : Prep r p s m j) :
    (∀ k, a ≠ .choose k) ∧ t.stack = s.stack ∧
    ∃ d, t.cursor = some ⟨6514,d⟩ ∧
      ((341 ≤ d ∧ d ≤ 351 ∧ Prep r p t m d) ∨ (d = 368 ∧ Idle r t m)) := by
  obtain ⟨origin,bank,cold⟩ := prep
  rw [show j-351 = 0 by omega] at bank
  have early (d : Nat) (l : 341 ≤ d) (h : d ≤ 346) :
      Prep r p {s with cursor := some ⟨6514,d⟩} m d := by
    exact ⟨origin,by rwa [show d-351 = 0 by omega],fun no =>
      ⟨(cold no).1,by omega,by omega,by omega⟩⟩
  simp only [setup,beq_iff_eq] at pass
  split at pass
  · subst j
    cases a <;> simp [eq_of_beq pass,execute] at op
    split at op <;> subst t
    rotate_left
    · rename_i test
      exact ⟨by simp,rfl,348,rfl,.inl ⟨by decide,by decide,origin,bank,fun no => by
        have h := (cold no).1
        simp [unlocked,Expr.eval,truth,modeSlot] at test h; omega⟩⟩
    · exact ⟨by simp,rfl,350,rfl,.inl ⟨by decide,by decide,origin,bank,fun no =>
        ⟨(cold no).1,fun _ => (cold no).2.1 (.inl rfl),by decide,by decide⟩⟩⟩
  split at pass
  · subst j
    cases a <;> simp [eq_of_beq pass,execute] at op
    split at op <;> subst t
    rotate_left
    · exact ⟨by simp,rfl,351,rfl,.inl ⟨by decide,by decide,origin,bank,fun no =>
        ⟨(cold no).1,by simp,by decide,by decide⟩⟩⟩
    · rename_i test
      exact ⟨by simp,rfl,368,rfl,.inr ⟨rfl,bank,fun no => by
        simp [Expr.eval,truth,(cold no).2.1 (.inr rfl)] at test⟩⟩
  rename_i n347 n350
  cases eq : i.op <;> simp only [eq,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    bne_iff_ne,List.all_eq_true,decide_eq_true_eq] at pass <;> try contradiction
  case test =>
    cases a <;> simp [eq,execute] at op
    obtain ⟨⟨h,l⟩,u⟩ := pass
    split at op <;> subst t <;> exact ⟨by simp,rfl,_,rfl,.inl ⟨by omega,by omega,early _ (by omega) (by omega)⟩⟩
  all_goals
    cases a <;> simp [eq,execute] at op
    subst t
    obtain ⟨⟨md,off⟩,rule⟩ := pass
    obtain ⟨u,atU,run,same⟩ := origin
    refine ⟨by simp,rfl,j+1,rfl,.inl ⟨by omega,by omega,
      ⟨u,atU,run,fun x hx => ?_⟩,?_,fun no => ?_⟩⟩
    · simp [Store.read_write,Ne.symm (off x hx).2,same x hx]
    · rw [show j+1-351 = 0 by omega]
      exact bank_keep bank (fun x hx => by simp [Store.read_write,Ne.symm (off x hx).1])
    · obtain ⟨lock,_,n348,n349⟩ := cold no
      refine ⟨by simp [Store.read_write,Ne.symm md,lock],?_,by omega,by omega⟩
      intro hj
      first | omega | (have w := rule.resolve_left (by omega); simp [w.1,w.2,Expr.eval,Store.read_write])


private theorem decision_step (ok : audit p) {j : Nat} (lo : 340 ≤ j) (hi : j ≤ 350)
    (pos : s.cursor = some ⟨6514,j⟩) (step : transition p s a = some t)
    (snap : Snapshot p cards q r m.saved es.saved l.saved)
    (cur : Current p cards q s m es l) (stk : Stack false s) (h : Prep r p s m j) :
    Consistent p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
    j (by simp; omega)
  cases f : p.fetch ⟨6514,j⟩ <;> simp only [f,Option.any,Bool.and_eq_true,Bool.not_eq_true'] at pass
  · contradiction
  rename_i i
  obtain ⟨no,stack,d,pc,dest⟩ := setup_step lo hi pass.1.1 (by simpa [transition,pos,f] using step :
    execute p s ⟨6514,j⟩ i.op a = some t) h
  have ns := (markers f true).trans pass.1.2
  have nl := (markers f false).trans pass.2
  have cr := current_step cur pos step (by simp [pc])
  obtain ⟨_,hf,hw,_⟩ := unchanged (m := m) (cards := cards) (es := es) (q := q) (l := l) pos step ns nl
  have eq : recordChoice p m s a = m := by
    have ne := noEnter pos step
    cases a <;> simp only [recordChoice,pos,ns,nl,Bool.false_eq_true,if_false]
    all_goals first | exact (no _ rfl).elim | exact (ne _ rfl).elim
  rw [eq] at cr ⊢
  have old : Snapshot p cards q r m.saved (FormulaTruth.record p cards s a m es).saved
      (observe p q s a m l).saved := by rwa [hf,hw]
  have stk' : Stack false t := by simpa only [Stack,stack] using stk
  rcases dest with ⟨lower,upper,prep⟩|⟨rfl,idle⟩
  · refine ⟨r,old,?_⟩
    have on : saving ⟨6514,d⟩ := by simp [saving]; omega
    simp only [pc,Active]
    refine ⟨cr,?_⟩
    rw [if_neg (show ¬loading ⟨6514,d⟩ = true from by simp [loading])]
    exact ⟨false,rfl,stk',by simp,by rwa [if_pos on]⟩
  · exact free_state old idle pc cr (af := false) (by decide) stk' (by simp)

private theorem enter_step (ok : audit p) (pos : s.cursor = none) (step : transition p s a = some t)
    (snap : Snapshot p cards q r m.saved es.saved l.saved) (idle : Idle r s m) :
    Consistent p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  have quiet (xs : List CardSite) : FormulaTruth.collect xs s a m es.onEnter = es.onEnter := by
    induction xs with
    | nil => rfl
    | cons z zs ih =>
      simp only [FormulaTruth.collect,List.foldl_cons]
      have no : z.matches s a m = false := by simp [CardSite.matches,Observation.matches,pos]
      rw [no,if_neg (by decide)]
      exact ih
  cases a <;> simp [transition,pos,enterTitle] at step
  rename_i k
  cases entry : p.entries[k]? <;> simp [entry,guard] at step
  rename_i e
  split at step <;> try contradiction
  rename_i enabled
  simp only [Option.bind_some,Option.some_bind,Option.some.injEq] at step
  subst t
  simp only [recordChoice,FormulaTruth.record,FormulaTruth.update,pos,quiet,if_true,observe]
  have mem := Array.mem_of_getElem? entry
  let u : State := {names := s.names,cursor := some ⟨e.scene,0⟩,regs := s.regs.filter (·.1.bank == .g)}
  have cur : Current p cards q u {saved := m.saved} es.onEnter {saved := l.saved} :=
    ⟨⟨e,mem,s.regs,s.names,.nil⟩,.start e mem s.names s.regs m es,.start e mem s.regs s.names⟩
  have bank : Bank r u 0 := bank_keep idle.1 (fun x _ => Store.read_persistent _ _)
  simp only [audit,Bool.and_eq_true] at ok
  have dest := Array.all_eq_true_iff_forall_mem.mp ok.1.1.1.1.2 _ mem
  split at dest
  · rename_i sc
    have loc : u.cursor = some ⟨6800,0⟩ := by simp [u,beq_iff_eq.mp sc]
    refine ⟨r,snap,?_⟩
    change (match u.cursor with
      | none => Idle r u {saved := m.saved}
      | some c => Active r p cards q u {saved := m.saved} es.onEnter {saved := l.saved} c)
    rw [loc]
    refine ⟨cur,?_⟩
    rw [if_pos (by decide)]
    refine ⟨bank,fun empty => ?_,rfl,rfl,?_,fun x _ h => by simp [copied] at h⟩
    · have locked := (idle.2 empty).1
      simp [eq_of_beq dest,Expr.eval,truth] at enabled
      omega
    · simp only [u,Store.read,Store.lookupFilter s.regs (·.bank == .g) ⟨.f,615⟩]; rfl
  · exact free_state snap ⟨bank,fun no => by
      simpa [Locked,u,modeSlot,clearSlot,Store.read_persistent] using idle.2 no⟩
      rfl cur dest (by simp [Stack,u]) (by simp)


private theorem advance (ok : audit p) (h : Consistent p cards q s m es l)
    (step : transition p s a = some t) :
    Consistent p cards q t (recordChoice p m s a) (FormulaTruth.record p cards s a m es)
      (observe p q s a m l) := by
  obtain ⟨r,snap,h⟩ := h
  cases pos : s.cursor <;> simp only [pos,Active] at h
  · exact enter_step ok pos step snap h
  rename_i d
  obtain ⟨cur,h⟩ := h
  split at h
  · rename_i load
    obtain ⟨sc,n⟩ := d
    simp [loading] at load
    obtain ⟨rfl,lt⟩ := load
    exact restore_step ok lt pos step snap cur h
  rename_i nl
  obtain ⟨af,z,stk,suffix,h⟩ := h
  split at h
  · rename_i save
    obtain ⟨sc,j⟩ := d
    simp [saving] at save
    obtain ⟨⟨rfl,lo⟩,hi⟩ := save
    cases af
    · by_cases short : j ≤ 350
      · exact decision_step ok lo short pos step snap cur stk h
      · obtain ⟨n,rfl⟩ : ∃ n, j = 351+n := ⟨j-351,by omega⟩
        exact saving_step ok (by omega) pos step snap cur stk h
    · simp [zone] at z
  · rename_i ns
    exact plain_step ok pos step (by simpa using ns) (by simpa using nl) snap h cur z stk suffix

/-- A fresh prefix carries one accepted archive and the exact, possibly
partial, bank. The two Boolean planner registers are closed under writes
in both directions, including title transitions and subsequent sessions. -/
theorem session_sound (ok : check p school start gate)
    (run : Session p cards q s m es l) :
    Consistent p cards q s m es l ∧ FlagBits.Bits bitSlot s.regs := by
  have code := audit_ok ok
  suffices Consistent p cards q s m es l ∧ ∃ n, Reachable p {names := n} s from by
    obtain ⟨inv,n,path⟩ := this
    simp only [audit,Bool.and_eq_true] at code
    exact ⟨inv,FlagBits.binary code.1.1.1.1.1.1 path⟩
  induction run with
  | fresh n =>
    exact ⟨⟨[],⟨rfl,rfl,rfl⟩,show Idle [] {names := n} {} from
      ⟨fun x _ => rfl,fun _ => ⟨show (0 : Int) < 2 by decide,show (0 : Int) ≠ 1 by decide⟩⟩⟩,n,.refl _⟩
  | step _ move ih =>
    obtain ⟨inv,n,path⟩ := ih
    exact ⟨advance code inv move,n,reachableTrans path (.cons ⟨_,move⟩ (.refl _))⟩

theorem after_sound (inv : Consistent p cards q s m es l)
    (pos : s.cursor = some c) (inStory : after c.scene) (past : c.scene = 6800 → 14 ≤ c.pc) :
    Current p cards q s m es l ∧ Loaded p cards q s m es l := by
  obtain ⟨_,_,data⟩ := inv
  have off : loading c = false := by simp [loading]; exact past
  simp only [pos,Active,off,Bool.false_eq_true,if_false] at data
  obtain ⟨cur,af,z,_,load,_⟩ := data
  cases af
  · simp [zone,inStory] at z
  · exact ⟨cur,load rfl⟩

theorem skip_sound {g : Solver.Graph} (inv : Consistent p cards q s m es l)
    (pos : s.cursor = some c) (inStory : after c.scene) (past : c.scene = 6800 → 14 ≤ c.pc)
    (layoutOK : SkipBypass.layout p g) (ok : SkipBypass.check p g q) (all : SkipBypass.covers p q) :
    SkipBypass.valid q l.loaded := by
  obtain ⟨_,_,⟨u,h,f,w,cur,pc,save,_,_,_,_,eq⟩,_⟩ := (after_sound inv pos inStory past).2
  rw [eq]
  exact SkipBypass.save_sound layoutOK ok all cur.skip pc save

theorem importBits_iff (r : Store) :
    importBits r ↔ ∀ j ∈ [58,63], r.read ⟨.g,j⟩ = 0 ∨ r.read ⟨.g,j⟩ = 1 := by
  simp [importBits]

theorem session_bits (ok : check p school start gate) (run : Session p cards q s m es l) :
    importBits s.regs :=
  (importBits_iff _).mpr fun j hj => (session_sound ok run).2 _ (by
    simp at hj; rcases hj with rfl|rfl <;> decide)

end Clannad.Verify.SchoolArchive
