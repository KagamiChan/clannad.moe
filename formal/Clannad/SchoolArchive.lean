import Clannad.GlobalInvariants
import Clannad.Guide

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

def check (p : Program) (school : SchoolSave) (start : Cursor) (gate : Expr) : Bool :=
  let flags := fields school
  let visible := pairs.filter fun x => ![50,53,54].contains x.2
  let entry := Expr.bin .ge (.read ⟨.g,1007⟩) (.lit 2)
  flags.all (fun i => visible.any (·.2 == i)) && visible.all (fun x => flags.contains x.2) &&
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

end Clannad.Verify.SchoolArchive
