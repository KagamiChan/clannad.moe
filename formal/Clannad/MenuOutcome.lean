import Clannad.Verify.Corpus
import Clannad.Verify.EventNecessity

namespace Clannad.Verify.Outcome

open MenuOutcomeShape

def areaMenu : Cursor := ⟨6428,249⟩

private def post (m : Cursor) (stop : Nat) (c : Cursor) (op : Op) :=
  c.scene == m.scene && c.pc == stop && op != .ret && op != .returnmenu

/-- The first automatic boundary after the choice. Only a return through
the original caller ends a panel. Nested helper returns do not count. -/
inductive Finish (p : Program) (m : Cursor) (stop : Nat) (base : List Cursor) :
    State → Bool → MenuOutcomeShape → Prop where
  | retryAt {s seen} : s.cursor = some m → s.stack = base → Finish p m stop base s seen .retry
  | other {s seen c dst opts} : m = areaMenu → s.cursor = some c → c ≠ m → s.stack = base →
      menuShape p c = some (dst,opts) → Finish p m stop base s seen .advance
  | pop {s t seen c i k ks} : s.cursor = some c → c ≠ m → p.fetch c = some i → i.op = .ret →
      s.stack = base → base = k::ks → transition p s .advance = some t →
      t.cursor = some k → t.stack = ks →
      Finish p m stop base s seen (if seen then .advance else .exit)
  | more {s t seen c i result} : s.cursor = some c → c ≠ m → p.fetch c = some i →
      transition p s .advance = some t → base.length ≤ t.stack.length →
      Finish p m stop base t (seen || post m stop c i.op) result →
      Finish p m stop base s seen result

/-- Known equalities and one excluded test suffice until the first write.
Forgetting everything at a write makes later tests explore both arms. -/
private structure Facts where
  regs : Store := []
  off : Expr := .lit 0

private def Fits (f : Facts) (s : Store) :=
  (∀ k v, f.regs.lookup k = some v → s.read k = v) ∧ f.off.eval s = 0

private def follow (rec : Cursor → List Cursor → Facts → Bool)
    (pop : Bool) (m c : Cursor) (ks : List Cursor) (f : Facts) (seen : Bool) (result : MenuOutcomeShape) :
    Op → Bool
  | .nar .. | .event .. | .syscom .. => rec ⟨c.scene,c.pc+1⟩ ks f
  | .set .. => rec ⟨c.scene,c.pc+1⟩ ks {}
  | .go j => rec ⟨c.scene,j⟩ ks f
  | .call sc j => rec ⟨sc,j⟩ (⟨c.scene,c.pc+1⟩ :: ks) f
  | .ret => match ks with
    | [] => pop && result == (if seen then .advance else .exit)
    | k :: tail => rec k tail f
  | .menu .. => m == areaMenu && ks.isEmpty && result == .advance
  | .test e j =>
    let arm := fun b => rec ⟨c.scene,if b then c.pc+1 else j⟩ ks f
    if e == f.off then arm false
    else match EventNecessity.eval f.regs.lookup e with
      | some v => arm (v != 0)
      | none => arm true && arm false
  | _ => false

private def walk (p : Program) (m : Cursor) (stop : Nat) (pop : Bool) (result : MenuOutcomeShape) :
    Nat → Cursor → List Cursor → Facts → Bool → Bool
  | 0, _, _, _, _ => false
  | n+1, c, ks, f, seen =>
    if c == m then ks.isEmpty && result == .retry else
    (p.fetch c).any fun i =>
      let next := seen || post m stop c i.op
      follow (fun d us r => walk p m stop pop result n d us r next) pop m c ks f seen result i.op

variable {p : Program} {m c : Cursor} {s : State} {i : Nat}

private theorem walk_sound {stop n : Nat} {ks base : List Cursor} {f : Facts}
    {pop seen : Bool} {result : MenuOutcomeShape}
    (ok : walk p m stop pop result n c ks f seen) (cur : s.cursor = some c)
    (stack : s.stack = ks ++ base) (caller : pop = true → base ≠ [])
    (h : Fits f s.regs) : Finish p m stop base s seen result := by
  induction n generalizing s c ks f seen with
  | zero => contradiction
  | succ n ih =>
    rw [walk] at ok
    split at ok
    · simp at ok
      rw [ok.2]
      exact .retryAt (by simp_all) (by simp [stack,ok.1])
    rename_i miss
    have ne : c ≠ m := by simpa using miss
    cases fetch : p.fetch c <;> simp [fetch] at ok
    rename_i ins
    have go {d us v} (pass : walk p m stop pop result n d us v (seen || post m stop c ins.op))
        (t : State) (step : transition p s .advance = some t) (pos : t.cursor = some d)
        (stk : t.stack = us ++ base) (reg : Fits v t.regs) : Finish p m stop base s seen result :=
      .more cur ne fetch step (by simp [stk]) (ih pass pos stk reg)
    cases op : ins.op <;> simp [op,follow] at ok go
    case menu dst opts =>
      rw [ok.2]
      exact .other (dst := dst) (opts := opts) ok.1.1 cur ne (by simp [stack,ok.1.2]) (by simp [menuShape,fetch,op])
    case ret =>
      cases ks with
      | cons k tail =>
        exact go ok {s with cursor := some k,stack := tail ++ base}
          (by simp [transition,cur,fetch,op,execute,stack]) rfl rfl h
      | nil =>
        simp at ok
        obtain ⟨k,tail,hb⟩ := List.exists_cons_of_ne_nil (caller ok.1)
        rw [ok.2]
        exact .pop (t := {s with cursor := some k,stack := tail}) cur ne fetch op
          (by simpa using stack) hb (by simp [transition,cur,fetch,op,execute,stack,hb]) rfl rfl
    case test e j =>
      let d := Cursor.mk c.scene (if e.eval s.regs = 0 then j else c.pc+1)
      have pass : walk p m stop pop result n d ks f (seen || post m stop c (.test e j)) := by
        split at ok
        · rename_i eq
          simpa [d,eq,h.2] using ok
        · split at ok
          · rename_i bound
            unfold d
            rw [EventNecessity.eval_sound h.1 bound]
            exact ok
          · simp at ok
            unfold d; split <;> simp [ok]
      exact go pass {s with cursor := some d}
        (by simp [transition,cur,fetch,op,execute,d]; split <;> simp [*]) rfl stack h
    all_goals
      have step : ∃ t, transition p s .advance = some t ∧
          ∃ d us v, walk p m stop pop result n d us v (seen || post m stop c ins.op) ∧
            t.cursor = some d ∧ t.stack = us ++ base ∧ Fits v t.regs := by
        simp [transition,cur,fetch,op,execute,stack]
        first | exact ⟨_,_,_,ok,rfl,rfl,h⟩ | exact ⟨_,_,_,ok,rfl,rfl,by simp [Fits,Expr.eval]⟩
      obtain ⟨t,a,d,us,v,b,x,y,z⟩ := step
      rw [op] at b
      exact go b t a x y z

private def eqF (k : Nat) (n : Int) : Expr := .bin .eq (.read ⟨.f,k⟩) (.lit n)
def rooms := Expr.bin .and (eqF 824 1) (eqF 825 1)
def full := Expr.bin .and (.bin .and (.bin .and (eqF 822 1) (eqF 823 1)) (eqF 824 1)) (eqF 825 1)

inductive Rule where
  | fixed (result : MenuOutcomeShape)
  | level (slot : Nat) (terminal : MenuOutcomeShape)
  | area

/-- The retry condition is independent of the observed continuations.
A skill at level two retries. A completed pair of rooms retries only
while another area remains available. -/
def rule (m : Cursor) (i : Nat) (kind : String) : Option Rule :=
  if m == areaMenu then
    if i == 1 && kind == "conditional-retry" then some .area else none
  else match kind with
  | "retry" => some (.fixed .retry)
  | "exit" => some (.fixed .exit)
  | "advance" => some (.fixed .advance)
  | "conditional-retry" =>
    match m.scene,i with
    | 1006,0 | 1008,0 => some (.level 100 .exit)
    | 1006,1 => some (.level 101 .exit)
    | 1008,3 => some (.level 104 .exit)
    | 1009,0 => some (.level 100 .advance)
    | 1009,3 => some (.level 104 .advance)
    | _,_ => none
  | _ => none

def Rule.result (r : Store) : Rule → MenuOutcomeShape
  | .fixed a => a
  | .level k terminal => if r.read ⟨.f,k⟩ == 2 then .retry else terminal
  | .area => if rooms.eval r != 0 then .retry else .advance

def Rule.returns : Rule → Bool
  | .fixed .retry | .area => false
  | _ => true

private def run (p : Program) (m : Cursor) (i stop : Nat) (dst : Slot) (pop : Bool)
    (result : MenuOutcomeShape) (r : Store := []) (off : Expr := .lit 0) :=
  walk p m stop pop result 256 ⟨m.scene,m.pc+1⟩ [] ⟨(dst,i)::r,off⟩ false

private def certify (p : Program) (m : Cursor) (i stop : Nat) (dst : Slot) : Rule → Bool
  | .fixed a => run p m i stop dst (a != .retry) a
  | .level k terminal =>
    dst != ⟨.f,k⟩ && run p m i stop dst false .retry [(⟨.f,k⟩,2)] &&
      run p m i stop dst true terminal [] (eqF k 2)
  | .area =>
    dst == ⟨.f,1089⟩ &&
      run p m i stop dst false .retry [(⟨.f,824⟩,1),(⟨.f,825⟩,1)] full &&
      run p m i stop dst false .advance [] rooms

def check (p : Program) (m : Cursor) (i : Nat) (kind : String) :=
  match menuShape p m, menuDispatchEnd? p m, rule m i kind with
  | some (dst,opts), some stop, some q => i < opts.size && certify p m i stop dst q
  | _,_,_ => false

private theorem run_sound {stop : Nat} {dst : Slot} {r : Store} {off : Expr}
    {pop : Bool} {result : MenuOutcomeShape}
    (ok : run p m i stop dst pop result r off)
    (caller : pop = true → s.stack ≠ [])
    (known : ∀ k v, r.lookup k = some v → s.regs.read k = v)
    (deny : off.eval (s.regs.write dst i) = 0) :
    Finish p m stop s.stack
      {s with cursor := some ⟨m.scene,m.pc+1⟩, regs := s.regs.write dst i} false result := by
  apply walk_sound (s := {s with cursor := some ⟨m.scene,m.pc+1⟩, regs := s.regs.write dst i}) ok rfl rfl caller
  refine ⟨?_,deny⟩
  intro k v hk
  simp only [List.lookup_cons] at hk
  rw [Store.read_write]
  by_cases e : k = dst
  · simp [e] at hk ⊢; exact hk
  · simp [e,beq_false_of_ne] at hk ⊢; exact known _ _ hk

private theorem certified {q : Rule} {stop : Nat} {dst : Slot}
    (ok : certify p m i stop dst q) (caller : q.returns = true → s.stack ≠ [])
    (area : q = .area → full.eval s.regs = 0) :
    Finish p m stop s.stack
      {s with cursor := some ⟨m.scene,m.pc+1⟩, regs := s.regs.write dst i} false
      (q.result s.regs) := by
  cases q with
  | fixed a =>
    exact run_sound (r := []) (off := .lit 0) (pop := a != .retry) ok
      (by cases a <;> exact caller) (by simp) rfl
  | level k terminal =>
    simp only [certify,Bool.and_eq_true,bne_iff_ne] at ok
    simp only [Rule.result]
    split
    · rename_i hit
      apply run_sound ok.1.2 (by simp) _ rfl
      intro x v hx
      by_cases h : x = (⟨.f,k⟩ : Slot) <;> simp [List.lookup_cons,h,beq_false_of_ne] at hx
      simpa [h,← hx] using hit
    · rename_i miss
      apply run_sound ok.2 caller (by simp)
      simp [eqF,Expr.eval,Store.read_write,Ne.symm ok.1.1,truth,miss]
  | area =>
    simp only [certify,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,yes⟩,no⟩ := ok
    simp only [Rule.result]
    split
    · rename_i hit
      apply run_sound yes (by simp)
      · simp [rooms,eqF,Expr.eval,truth] at hit
        intro x v hx
        simp [List.lookup_cons] at hx
        split at hx <;> simp_all
        split at hx <;> simp_all
      · simpa [full,eqF,Expr.eval,Store.read_write] using area rfl
    · rename_i miss
      apply run_sound no (by simp) (by simp)
      simpa [rooms,eqF,Expr.eval,Store.read_write] using miss

/-- No reachability or profile hypothesis is needed for local execution.
The room selector's incoming guard and the panels' callers are audited below. -/
theorem check_sound {kind : String} (ok : check p m i kind) :
    ∃ q stop, rule m i kind = some q ∧ menuDispatchEnd? p m = some stop ∧
      ∀ s : State, s.cursor = some m → (q.returns = true → s.stack ≠ []) →
        (q = .area → full.eval s.regs = 0) →
        ∃ t, transition p s (.choose i) = some t ∧ Finish p m stop s.stack t false (q.result s.regs) := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i dst opts stop q menu boundary policy
  obtain ⟨lt,pass⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨q,stop,policy,boundary,?_⟩
  intro s cur caller area
  refine ⟨_,?_,certified pass caller area⟩
  cases fetch : p.fetch m <;> simp [menuShape,fetch] at menu
  rename_i ins
  cases op : ins.op <;> simp [op] at menu
  obtain ⟨rfl,rfl⟩ := menu
  simp [transition,cur,fetch,op,execute,guard,of_decide_eq_true lt]

/-- PCs immediately following the three calls, not script line numbers. -/
def caller : Nat → Option Cursor
  | 1006 => some ⟨1426,689⟩
  | 1008 => some ⟨1428,1095⟩
  | 1009 => some ⟨1429,384⟩
  | _ => none

private def legal (sc pc : Nat) (op : Op) :=
  let next : Cursor := ⟨sc,pc+1⟩
  match op with
  | .test e j => next != areaMenu && (Cursor.mk sc j != areaMenu || e == full)
  | .go j => Cursor.mk sc j != areaMenu
  | .jump id j => Cursor.mk id j != areaMenu && (caller id).isNone
  | .call id j => next != areaMenu && Cursor.mk id j != areaMenu &&
      (caller id).all (· == next)
  | .ret | .returnmenu => true
  | _ => next != areaMenu

def context (p : Program) :=
  p.entries.all (fun e => (caller e.scene).isNone) &&
    GlobalInvariants.checkProgramAt p (fun sc pc ins => legal sc pc ins.op)
      (fun sc b n => sc != 6428 || b+n ≤ 248 || 248 < b)

private def Frames : List Cursor → Prop
  | [] => True
  | k::ks => k ≠ areaMenu ∧ (∀ d, caller k.scene = some d → ks.head? = some d) ∧ Frames ks

private def Safe (s : State) :=
  Frames s.stack ∧ ∀ k, s.cursor = some k →
    (∀ d, caller k.scene = some d → s.stack.head? = some d) ∧
    (k = areaMenu → full.eval s.regs = 0)

private theorem move {a : Action} {op : Op} {t : State} (ok : legal c.scene c.pc op)
    (act : execute p s c op a = some t) (h : Safe s) (pos : s.cursor = some c) : Safe t := by
  obtain ⟨stk,here⟩ := h
  have prev := (here c pos).1
  have titleOK : Safe (title p s) := by simp [Safe,title,Frames]
  revert ok
  apply execute_cases act
  case ret =>
    intro _
    cases eq : s.stack with
    | nil => exact titleOK
    | cons k ks =>
      rw [eq,Frames] at stk
      exact ⟨stk.2.2,by simpa using And.intro stk.2.1 (show k = areaMenu → full.eval s.regs = 0 from
        fun bad => (stk.1 bad).elim)⟩
  case test =>
    intro e j pass
    simp [legal] at pass
    split
    · exact ⟨stk,by simpa [pass.1] using prev⟩
    · rename_i off
      refine ⟨stk,?_⟩
      simp only [Option.some.injEq,forall_eq',prev,true_and]
      refine ⟨prev,?_⟩
      intro target
      have eq := pass.2.resolve_left (fun ne => ne target)
      simpa [eq] using off
  case call =>
    intro id j pass
    simp [legal,Option.all] at pass
    refine ⟨⟨pass.1.1,prev,stk⟩,?_⟩
    simp only [Option.some.injEq,forall_eq']
    exact ⟨fun d hd => by rw [hd] at pass; simp at pass; simp [pass.2],fun e => (pass.1.2 e).elim⟩
  case jump =>
    intro id j pass
    simp [legal] at pass
    exact ⟨stk,by simp [pass.1,pass.2]⟩
  all_goals
    intros
    first | exact titleOK | (rename_i pass; simp [legal] at pass; exact ⟨stk,by simpa [pass] using prev⟩)

theorem context_sound {names : NameMode} (ok : context p) (reach : Reachable p {names} s)
    (pos : s.cursor = some m) :
    (∀ d, caller m.scene = some d → s.stack.head? = some d) ∧
    (m = ⟨6428,249⟩ → full.eval s.regs = 0) := by
  obtain ⟨entries,code⟩ := Bool.and_eq_true_iff.mp ok
  suffices h : Safe s from h.2 m pos
  refine reach.invariant (P := Safe) ?_ (by simp [Safe,Frames])
  rintro u t ⟨a,step⟩ h
  cases cur : u.cursor with
  | none =>
    cases a <;> simp [transition,cur,enterTitle] at step
    rename_i i
    cases e : p.entries[i]? <;> simp [e,guard] at step
    split at step <;> cases step
    have off := Array.all_eq_true_iff_forall_mem.mp entries _ (Array.mem_of_getElem? e)
    simp at off
    simp [Safe,Frames,off,areaMenu]
  | some k =>
    cases fetch : p.fetch k <;> simp [transition,cur,fetch] at step
    apply move (p := p) _ step h cur
    apply GlobalInvariants.checkProgramAt_sound code _ fetch
    intro sc b n pc range lo hi _ _
    simp [legal,areaMenu] at range ⊢
    omega

/-- Combine the global entry audit and the local choice certificate. For
the three panels and the room selector no store or stack hypothesis remains. -/
theorem reachable_sound {names : NameMode} {kind : String}
    (ctx : context p) (ok : check p m i kind)
    (site : (caller m.scene).isSome ∨ m = areaMenu)
    (reach : Reachable p {names} s) (pos : s.cursor = some m) :
    ∃ q stop t, rule m i kind = some q ∧ menuDispatchEnd? p m = some stop ∧
      transition p s (.choose i) = some t ∧ Finish p m stop s.stack t false (q.result s.regs) := by
  obtain ⟨q,stop,policy,boundary,run⟩ := check_sound ok
  obtain ⟨head,guard⟩ := context_sound ctx reach pos
  have only : m = areaMenu ↔ q = .area := by
    unfold rule at policy
    split at policy
    · split at policy <;> simp_all
    · rename_i ne
      simp at ne
      simp [ne]
      rintro rfl
      split at policy <;> try cases policy
      split at policy <;> cases policy
  have callerOK : q.returns = true → s.stack ≠ [] := by
    intro returns empty
    rcases site with has | room
    · obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp has
      simpa [empty] using head d hd
    · rw [only.mp room] at returns
      contradiction
  obtain ⟨t,step,done⟩ := run s pos callerOK (fun h => guard (only.mpr h))
  exact ⟨q,stop,t,policy,boundary,step,done⟩

end Clannad.Verify.Outcome
