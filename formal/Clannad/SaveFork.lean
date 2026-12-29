import Clannad.RoutePartition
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

def options (d : Target) (c : Cursor) : List Nat :=
  policy d c :: (if c == ⟨3505,265⟩ then [1,2]
    else if c == ⟨3501,193⟩ || (d == .ryou && c == ⟨3503,438⟩) then [1] else [])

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
  | .menu k os => if (options d c).all (· < os.size) then
      (options d c).map fun (j : Nat) => {n with regs := update x.regs k (.lit j)}
    else []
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

def act (j : Nat) : Op → Action
  | .menu .. => .choose j
  | _ => .advance

inductive Run (p : Program) (d : Target) : State → Prop
  | hit {s t} : s.cursor = some (goal d) → transition p s .advance = some t →
      (d = .orb → t.regs.read ⟨.g,4⟩ = 1 ∧ t.regs.read ⟨.g,0⟩ = s.regs.read ⟨.g,0⟩ + 1) →
      Run p d s
  | step {s c i} (pos : s.cursor = some c) (fetch : p.fetch c = some i)
      (next : ∀ j, j ∈ options d c → State)
      (legal : ∀ j h, transition p s (act j i.op) = some (next j h))
      (rest : ∀ j h, Run p d (next j h)) : Run p d s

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
  suffices all : ∀ j ∈ options d x.pc, ∃ t, transition p s (act j i.op) = some t ∧ Run p d t from
    .step cur fetch (fun j h => (all j h).choose)
      (fun j h => (all j h).choose_spec.1) (fun j h => (all j h).choose_spec.2)
  intro j allowed
  have go (y : Slice) (m : y ∈ children d x i.op) (r : Store) (sys : Bool)
      (ok : transition p s (act j i.op) =
        some {s with cursor := some y.pc,stack := y.stack ++ base,regs := r,syscomEnabled := sys})
      (ag : Knows y.regs r) :
      ∃ t, transition p s (act j i.op) = some t ∧ Run p d t :=
    ⟨_,ok,won y m _ base rfl rfl ag⟩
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
    exact go _ nonempty.1 j allowed rfl _ s.syscomEnabled
      (by simp [transition,cur,fetch,op,execute,stk,nonempty.1 j allowed,guard,Expr.eval])
      (updated h k (.lit j))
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
  | @step s c i cur fetch next legal _ ih =>
    obtain ⟨xs,u,v,stay,run,rest⟩ := ih (policy d c) (List.mem_cons_self ..)
    exact ⟨act (policy d c) i.op :: xs,u,v,by cases i.op <;> simpa [Epoch.permits,act] using stay,
      by simp [replay,legal _ (List.mem_cons_self ..),run],rest⟩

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

private theorem checkpoint (ok : check p) (reach : Reachable p {names} s)
    (pos : s.cursor = some menu) (live : d = .orb → s.regs.read ⟨.g,4⟩ = 0) : Run p d s := by
  obtain ⟨⟨f,_⟩,all⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  have zero : s.regs.read ⟨.f,308⟩ = 0 := fresh.zero f reach pos rfl rfl
  have cert := List.all_eq_true.mp all d (by cases d <;> simp)
  have agree : Knows (start d).regs s.regs := by
    intro k hit
    cases d <;> simp [start,List.lookup_cons] at hit
    all_goals split at hit <;> simp_all [start,Store.read,List.lookup_cons]
    split at hit <;> simp_all
    rfl
  exact walk_ok (p := p) (d := d) (fuel := 80000) (todo := [start d]) (done := {})
    cert (by simp) s s.stack pos rfl agree

theorem win_iff (ok : check p) (reach : Reachable p {names} s) (pos : s.cursor = some menu) :
    Win p s d ↔ d = .orb → cleared s = false := by
  obtain ⟨⟨_,m⟩,_⟩ := (Bool.and_eq_true_iff.mp ok).imp_left Bool.and_eq_true_iff.mp
  simp only [Win,cleared,bne_eq_false_iff_eq]
  refine ⟨And.left,fun live => ⟨live,?_⟩⟩
  have h := checkpoint ok reach pos live
  cases h with
  | hit cur => cases d <;> simp [goal,menu] at pos cur <;> simp [pos] at cur
  | @step _ c i cur fetch next legal rest =>
    cases Option.some.inj (cur.symm.trans pos)
    cases op : i.op <;> simp [fetch,op] at m
    obtain ⟨xs,u,v,stay,run,hit⟩ := replay_run (rest (policy d menu) (List.mem_cons_self ..))
    have step := legal (policy d menu) (List.mem_cons_self ..)
    simp [act,policy,op] at step run
    exact ⟨xs,u,v,stay,by simp [replay,step,run],hit⟩

private theorem cone (h : Run p d s) (id : String) (mem : Choices) :
    RoutePartition.Win p #[{id,site := {cursor := goal d}}] (s,mem) := by
  induction h generalizing mem with
  | hit pos step grant =>
    refine .finish (a := .advance) (y := (_,recordChoice p mem _ .advance))
      ⟨by simp [pos],step,rfl⟩ ?_
    simp [RoutePartition.hit,CardSite.matches,Observation.matches,allowsHistory,pos]
  | @step s c i pos fetch next legal rest ih =>
    exact .back (a := act (policy d c) i.op)
      ⟨by simp [pos],legal _ (List.mem_cons_self ..),rfl⟩
      (ih (policy d c) (List.mem_cons_self ..) (recordChoice p mem s _))

/-- A retained prefix ends before the edit. It can contain any mixture of
free answers. Rewinding drops the old suffix, never the checkpoint store. -/
inductive Prefix (p : Program) (d : Target) : State → Prop
  | root {s names} : Reachable p {names} s → s.cursor = some menu →
      (d = .orb → s.regs.read ⟨.g,4⟩ = 0) → Prefix p d s
  | snoc {s c i j t} : Prefix p d s → s.cursor = some c → c ≠ goal d →
      p.fetch c = some i → j ∈ options d c →
      transition p s (act j i.op) = some t → Prefix p d t

private theorem closed (ok : check p) (path : Prefix p d s) : Run p d s := by
  induction path with
  | root reach pos live => exact checkpoint ok reach pos live
  | snoc path pos before fetch allowed step ih =>
    cases ih with
    | hit last => exact False.elim (before (Option.some.inj (pos.symm.trans last)))
    | step cur ins next legal rest =>
      cases Option.some.inj (cur.symm.trans pos)
      cases Option.some.inj (ins.symm.trans fetch)
      exact Option.some.inj ((legal _ allowed).symm.trans step) ▸ rest _ allowed

/-- Compare canonical preimage roots before eliminating any earlier answer
or clear bit. Zero denotes the empty set. -/
def boundRoot (d : Target) (c : Cursor) (j prior actual : Nat) :=
  prior != 0 && actual == if j ∈ options d c then prior else 0

/-- The very same derivative covers a free pick and an accepted replacement
at an earlier menu. The successor carries the actual recorded action and
admits a finite uninterrupted replay, including the first-award write. -/
theorem free_or_rewind {c : Cursor} {k os j} (ok : check p) (path : Prefix p d s)
    (pos : s.cursor = some c) (before : c ≠ goal d) (fetch : p.fetch c = some i)
    (op : i.op = .menu k os) {prior actual : Nat}
    (bound : boundRoot d c j prior actual) (shown : actual ≠ 0) (id : String) (mem : Choices) :
    ∃ t, RoutePartition.Edge p (s,mem) (.choose j) (t,recordChoice p mem s (.choose j)) ∧
      Prefix p d t ∧ RoutePartition.Win p #[{id,site := {cursor := goal d}}]
        (t,recordChoice p mem s (.choose j)) ∧
      ∃ xs u v, Epoch.sameRun.permits xs ∧ replay p t xs = some u ∧
        u.cursor = some (goal d) ∧ transition p u .advance = some v ∧ Awarded d u v := by
  have allowed : j ∈ options d c := by
    exact Classical.byContradiction fun no => shown (by simpa [boundRoot,no] using (Bool.and_eq_true_iff.mp bound).2)
  cases closed ok path with
  | hit last => exact False.elim (before (Option.some.inj (pos.symm.trans last)))
  | step cur ins next legal rest =>
    cases Option.some.inj (cur.symm.trans pos)
    cases Option.some.inj (ins.symm.trans fetch)
    exact ⟨_,⟨by simp [pos],by simpa [act,op] using legal j allowed,rfl⟩,
      .snoc path pos before fetch allowed (legal j allowed),
      cone (rest j allowed) id _,replay_run (rest j allowed)⟩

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
