import Clannad.MenuPath
import Clannad.FreshFlag
import Clannad.Verify.EventNecessity
import Clannad.SavePoints

namespace Clannad.Verify.Planner.Save.Twins
open MenuPath EventNecessity

inductive Target where
  | ryou | kyou | orb
  deriving DecidableEq, Repr

def menu : Cursor := ⟨3428,269⟩

def goal : Target → Cursor
  | .ryou => ⟨3505,606⟩
  | .kyou => ⟨3514,1804⟩
  | .orb => ⟨3514,1798⟩

def option (d : Target) : Nat := if d == .ryou then 1 else 0

-- The two answers diverge again at the May 4 menu.
def policy (d : Target) (c : Cursor) : Nat :=
  if c == menu then option d else if c == ⟨3504,64⟩ && d != .ryou then 1 else 0

def fresh : FreshFlag where
  index := 308
  writer := (· == ⟨3428,298⟩)
  jumps := true
  terminal c := (c.scene == 3428 && c.pc > 298) || c.scene == 3429 || c.scene == 3430 ||
    (3501 ≤ c.scene && c.scene ≤ 3514) || c.scene == 444
  helper sc := [9072,9078,9079,9999].contains sc

/-- Only the stack above the checkpoint is visible. Omitted registers
are unknown, including all earlier choices, names and the orb count. -/
structure Slice where
  pc : Cursor
  stack : List Cursor := []
  regs : Store
  deriving DecidableEq, Hashable

def start (d : Target) : Slice :=
  {pc := menu, regs := (⟨.f,308⟩,0) :: if d == .orb then [(⟨.g,4⟩,0)] else []}

def children (d : Target) (x : Slice) (o : Op) : List Slice :=
  let c := x.pc
  let n := {x with pc := ⟨c.scene,c.pc+1⟩}
  let write := fun k e => [{n with regs := update x.regs k e}]
  match o with
  | .nar .. | .event .. | .syscom .. => [n]
  | .set k e => write k e
  | .test e j =>
    let dst := {x with pc := ⟨c.scene,j⟩}
    match eval x.regs.lookup e with
    | none => [n,dst]
    | some v => [if v != 0 then n else dst]
  | .go j => [{x with pc := ⟨c.scene,j⟩}]
  | .jump sc j => [{x with pc := ⟨sc,j⟩}]
  | .call sc j => [{x with pc := ⟨sc,j⟩,stack := n.pc :: x.stack}]
  | .ret => match x.stack with
    | [] => []
    | k::ks => [{x with pc := k,stack := ks}]
  | .menu k os => if policy d c < os.size then write k (.lit (policy d c)) else []
  | _ => []

def finish (d : Target) (x : Slice) (o : Op) : Bool :=
  match d with
  | .ryou => o == .call 9999 0
  | .kyou => o == .returnmenu
  | .orb => x.regs.lookup ⟨.g,4⟩ == some 1 &&
      o == .set ⟨.g,0⟩ (.bin .add (.read ⟨.g,0⟩) (.lit 1))

def walk (p : Program) (d : Target) : Nat → List Slice → Std.HashSet Slice → Bool
  | 0, _, _ => false
  | _+1, [], done => done.contains (start d)
  | n+1, x::xs, done =>
    match p.fetch x.pc with
    | none => false
    | some i =>
      if x.pc == goal d then finish d x i.op && walk p d n xs (done.insert x) else
      let ys := children d x i.op
      if ys.isEmpty then false else
      let pending := ys.filter (!done.contains ·)
      if pending.isEmpty then walk p d n xs (done.insert x)
      else walk p d n (pending ++ x::xs) done

def certify (p : Program) (d : Target) := walk p d 80000 [start d] {}

def act (d : Target) (c : Cursor) : Op → Action
  | .menu .. => .choose (policy d c)
  | _ => .advance

inductive Run (p : Program) (d : Target) : State → Prop
  | hit {s t} : s.cursor = some (goal d) → transition p s .advance = some t →
      (d = .orb → t.regs.read ⟨.g,4⟩ = 1 ∧ t.regs.read ⟨.g,0⟩ = s.regs.read ⟨.g,0⟩ + 1) →
      Run p d s
  | step {s c i t} : s.cursor = some c → p.fetch c = some i →
      transition p s (act d c i.op) = some t → Run p d t → Run p d s

def Wins (p : Program) (d : Target) (x : Slice) :=
  ∀ (s : State) (base : List Cursor), s.cursor = some x.pc → s.stack = x.stack ++ base →
    Knows x.regs s.regs → Run p d s

variable {p : Program} {d : Target} {x : Slice} {i : Instr}

private theorem known {r regs : Store} (h : Knows r regs) :
    ∀ k v, r.lookup k = some v → regs.read k = v :=
  fun k v e => (h k (by simp [e])).symm.trans (by simp [Store.read,e])

private theorem lift (fetch : p.fetch x.pc = some i)
    (nonempty : children d x i.op ≠ [])
    (won : ∀ y ∈ children d x i.op, Wins p d y) : Wins p d x := by
  intro s base cur stk h
  have go (y : Slice) (m : y ∈ children d x i.op) (r : Store) (sys : Bool)
      (ok : transition p s (act d x.pc i.op) =
        some {s with cursor := some y.pc,stack := y.stack ++ base,regs := r,syscomEnabled := sys})
      (ag : Knows y.regs r) :
      Run p d s :=
    .step cur fetch ok (won y m _ base rfl rfl ag)
  cases op : i.op <;> simp [op,children,act,-Bool.forall_bool] at nonempty go
  case ret =>
    cases eq : x.stack <;> simp [eq,-Bool.forall_bool] at nonempty go
    exact go _ s.syscomEnabled (by simp [op,transition,cur,fetch,act,execute,stk,eq]) h
  case test e j =>
    cases ev : eval x.regs.lookup e with
    | none =>
      simp [ev,-Bool.forall_bool] at go
      by_cases b : e.eval s.regs = 0
      · exact go.2 _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,b]) h
      · exact go.1 _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,b]) h
    | some v =>
      have eq := eval_sound (known h) ev
      by_cases b : v = 0 <;> simp [ev,b,-Bool.forall_bool] at go <;>
        exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,eq,b]) h
  case menu k os =>
    simp [nonempty,-Bool.forall_bool] at go
    exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk,nonempty,guard,Expr.eval])
      (updated h k (.lit (policy d x.pc)))
  case set k e =>
    exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk]) (updated h k e)
  case syscom b => exact go _ b (by simp [transition,cur,fetch,op,execute,stk]) h
  all_goals exact go _ s.syscomEnabled (by simp [transition,cur,fetch,op,execute,stk]) h

private theorem terminal (pos : x.pc = goal d) (fetch : p.fetch x.pc = some i)
    (ok : finish d x i.op) : Wins p d x := by
  intro s _ cur _ h
  suffices ∃ t, transition p s .advance = some t ∧
      (d = .orb → t.regs.read ⟨.g,4⟩ = 1 ∧ t.regs.read ⟨.g,0⟩ = s.regs.read ⟨.g,0⟩ + 1) from
    .hit (cur.trans (congrArg some pos)) this.choose_spec.1 this.choose_spec.2
  cases d <;> simp [finish] at ok <;> simp [transition,cur,fetch,ok,execute,Expr.eval,Store.read_write]
  exact known h _ _ ok.1

private theorem walk_ok {fuel todo done}
    (ok : walk p d fuel todo done) (inv : ∀ x ∈ done, Wins p d x) :
    Wins p d (start d) := by
  induction fuel generalizing todo done with
  | zero => contradiction
  | succ n ih =>
    cases todo with
    | nil => exact inv _ (by simpa [walk] using ok)
    | cons x xs =>
      have add (win : Wins p d x) (pass : walk p d n xs (done.insert x)) :
          Wins p d (start d) := by
        apply ih pass
        intro y hy
        simp at hy
        rcases hy with rfl | mem
        · exact win
        exact inv y mem
      rw [walk] at ok
      cases fetch : p.fetch x.pc <;> simp only [fetch] at ok
      · contradiction
      split at ok
      · rename_i pos
        obtain ⟨hit,pass⟩ := Bool.and_eq_true_iff.mp ok
        exact add (terminal (eq_of_beq pos) fetch hit) pass
      split at ok
      · contradiction
      rename_i ne
      split at ok
      · rename_i all
        refine add (lift fetch (by simpa using ne) ?_) ok
        intro y mem
        apply inv
        simp at all
        simpa using all _ mem
      exact ih ok inv

variable {s : State} {names : NameMode}

def Awarded (d : Target) (u v : State) :=
  d = .orb → v.regs.read ⟨.g,4⟩ = 1 ∧ v.regs.read ⟨.g,0⟩ = u.regs.read ⟨.g,0⟩ + 1

private theorem replay_run (h : Run p d s) :
    ∃ xs u v, Epoch.sameRun.permits xs ∧ replay p s xs = some u ∧
      u.cursor = some (goal d) ∧ transition p u .advance = some v ∧ Awarded d u v := by
  induction h with
  | hit pos step grant => exact ⟨[],_,_,rfl,rfl,pos,step,grant⟩
  | @step s c i t cur fetch step _ ih =>
    obtain ⟨xs,u,v,stay,run,rest⟩ := ih
    exact ⟨act d c i.op :: xs,u,v,by cases i.op <;> simpa [Epoch.permits,act] using stay,
      by simp [replay,step,run],rest⟩

/-- A repeat clear cannot claim a new orb. No restrictions on the
checkpoint's balance, call stack, visit number or earlier answers. -/
def Win (p : Program) (s : State) (d : Target) :=
  (d = .orb → s.regs.read ⟨.g,4⟩ = 0) ∧
  ∃ xs u v, Epoch.sameRun.permits xs ∧ replay p s (.choose (option d) :: xs) = some u ∧
    u.cursor = some (goal d) ∧ transition p u .advance = some v ∧ Awarded d u v

def check (p : Program) :=
  fresh.check p && ((p.fetch menu).map Instr.op).any (fun o => o matches .menu ..) &&
    [Target.ryou,.kyou,.orb].all (certify p)

def cleared (s : State) := s.regs.read ⟨.g,4⟩ != 0

theorem win_iff (ok : check p) (reach : Reachable p {names} s) (pos : s.cursor = some menu) :
    Win p s d ↔ d = .orb → cleared s = false := by
  obtain ⟨⟨f,m⟩,all⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  simp only [Win,cleared,bne_eq_false_iff_eq]
  refine ⟨And.left,fun live => ⟨live,?_⟩⟩
  have zero : s.regs.read ⟨.f,308⟩ = 0 := fresh.zero f reach pos rfl rfl
  have cert := List.all_eq_true.mp all d (by cases d <;> simp)
  have agree : Knows (start d).regs s.regs := by
    intro k hit
    cases d <;> simp [start,List.lookup_cons] at hit
    all_goals split at hit <;> simp_all [start,Store.read,List.lookup_cons]
    split at hit <;> simp_all
    rfl
  have h := walk_ok (p := p) (d := d) (fuel := 80000) (todo := [start d]) (done := {})
    cert (by simp) s s.stack pos rfl agree
  cases h with
  | hit cur => cases d <;> simp [goal,menu] at pos cur <;> simp [pos] at cur
  | @step _ c i t cur fetch step rest =>
    cases Option.some.inj (cur.symm.trans pos)
    cases op : i.op <;> simp [fetch,op] at m
    obtain ⟨xs,u,v,stay,run,hit⟩ := replay_run rest
    simp [act,policy,op] at step
    exact ⟨xs,u,v,stay,by simp [replay,step,run],hit⟩

theorem congruent {t : State} {other : NameMode} (ok : check p)
    (a : Reachable p {names} s) (b : Reachable p {names := other} t)
    (u : s.cursor = some menu) (v : t.cursor = some menu) (eq : cleared s = cleared t) :
    Win p s d ↔ Win p t d := by rw [win_iff ok a u, win_iff ok b v, eq]

def binding (ts : Array Test) (root : Nat) (d : Target) : Bool :=
  match ts.toList with
  | [t] => t.gate.kind == "clear" && t.gate.flag == some 4 && t.gate.matches == some true &&
      t.yes == 0 && t.no == 1 && root == if d == .orb then 2 else 1
  | _ => false

/-- Completion, grouping and the selected arm may remove any destinations.
All remaining roots must win on this very occurrence, even on borrowed paths. -/
theorem displayed {ts : Array Test} {root : Nat} {frame : Planner.Frame} {keep : Target → Bool}
    (ok : check p) (bound : binding ts root d)
    (reach : Reachable p {names} s) (pos : s.cursor = some menu)
    (obs : (frame.g 4 != 0) = cleared s)
    (shown : keep d && ((evaluate ts frame)[root]? == some true)) : Win p s d := by
  apply (win_iff ok reach pos).mpr
  rintro rfl
  unfold binding at bound
  split at bound <;> simp at bound
  rename_i t h
  have e : ts = #[t] := by simpa using congrArg List.toArray h
  rw [e,bound.2] at shown
  have gate : permits frame t.gate = (frame.g 4 != 0) := by simp [permits,bound,Id.run]
  have yes := bound.1.1.2
  cases bad : cleared s with
  | false => rfl
  | true =>
    have b : permits frame t.gate = true := gate.trans (obs.trans bad)
    have q : evaluate #[t] frame = #[false,true,false] := by
      change #[false,true,(#[false,true][if permits frame t.gate then t.yes else t.no]?.getD false)] = _
      rw [b,yes]
      rfl
    rw [q] at shown
    simp at shown

end Clannad.Verify.Planner.Save.Twins
