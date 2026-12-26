import Clannad.Verify.Corpus
import Clannad.Persistent

namespace Clannad.Verify.EventNecessity

/-- Only completion sites count. The scene containing 64 HIT can be visited
without writing the achievement flag. Graduation here concerns the school
recruitment saved for Tomoyo, not the ceremony as a whole. -/
def targets : String → Array String
  | "64HIT" => #["tomoyo_0520"]
  | "Master" => #["fuuko_0850"]
  | "Baseball" => eventTargets "Baseball"
  | "Graduation" => #["nagisa_0520"]
  | _ => #[]

def sites (p : Program) (c : Catalog) (event : String) : Array Observation :=
  (targets event).flatMap fun id =>
    if event == "64HIT" then writeOnlySites p c id else c.goals[id]?.getD #[]

/-- The analysis projects onto a few volatile registers. Every omitted
register is unknown, including all persistent flags and name checks.
These slices only improve precision. Removing one can cause a gap, never
a proof of exclusion. F1089 holds the answer to a Steam menu. -/
private def slices : String → Array (List Nat)
  | "Baseball" => #[[201,203,204,208,214,839], [17,215,218,410,839]]
  | "Master" => #[[3,9,11,20,128,130], [9,11,100,101,103,104,124,125,136]]
  | "64HIT" => #[[]]
  | "Graduation" => #[[201]]
  | "schoolTransfer" => #[[2,3,6,9,11]]
  | _ => #[]

abbrev Values := Array (Option Int)

def read (keys : List Nat) (regs : Values) (r : Slot) : Option Int :=
  if r.bank == .f then (regs[keys.indexOf r.index]?).join else none

def write (keys : List Nat) (regs : Values) (r : Slot) (v : Option Int) : Values :=
  let i := keys.indexOf r.index
  if r.bank == .f then if h : i < regs.size then regs.set i v h else regs else regs

/-- Evaluate a guard only when its truth is forced by known operands. -/
def eval (get : Slot → Option Int) : Expr → Option Int
  | .lit i => some i
  | .read r => get r
  | .bin op l r =>
    match eval get l, eval get r with
    | some a, some b => some ((Expr.bin op (.lit a) (.lit b)).eval [])
    | some a, none | none, some a =>
      match op with
      | .and => if a == 0 then some 0 else none
      | .or => if a != 0 then some 1 else none
      | _ => none
    | none, none => none

theorem eval_sound {get : Slot → Option Int} {s : Store}
    (agree : ∀ r v, get r = some v → s.read r = v)
    {e : Expr} {v : Int} (h : eval get e = some v) : e.eval s = v := by
  induction e generalizing v with
  | lit n => simpa [eval, Expr.eval] using h
  | read r => exact agree r v h
  | bin op l r il ir =>
    simp only [eval] at h
    cases hl : eval get l <;> cases hr : eval get r <;> simp only [hl, hr] at h
    · contradiction
    · cases op <;> simp [ir hr, Expr.eval, truth] at h ⊢ <;> simp [h.1, ← h.2]
    · cases op <;> simp [il hl, Expr.eval, truth] at h ⊢ <;> simp [h.1, ← h.2]
    · simpa [Expr.eval, il hl, ir hr] using h

structure Frame where
  pc : Nat
  stack : List Nat := []
  regs : Values
  matched : Nat := 0
  visited : Bool := false
  ready : Bool := false
  blocker : Option Nat := none
  deriving DecidableEq, Hashable, Inhabited

/-- Include the continuation of every call, even calls that never return.
A point outside this set is irrelevant only if its whole stack is outside too. -/
def predecessors (g : Solver.Graph) (goals : Array Nat) : Array Bool := Id.run do
  let mut live := Array.mkArray (g.nodes.size + 1) false
  let mut todo := goals.toList
  while !todo.isEmpty do
    let i :: rest := todo | break
    todo := rest
    if (live[i]?).getD true then continue
    live := live.set! i true
    todo := (g.pred[i]?).getD [] ++ todo
  return live

abbrev MenuStep := Array Observation

private def scopeKeys (o : Observation) : List Nat :=
  (o.scope.toList ++ o.branch.toList).flatMap fun (guard, _) =>
    (Solver.readSlots guard).filterMap fun r => if r.bank == .f then some r.index else none

private def holds (keys : List Nat) (f : Frame) (unknown : Bool) (guard : Expr × Bool) :=
  match eval (read keys f.regs) guard.1 with
  | some v => (v != 0) == guard.2
  | none => unknown

/-- Unknown scope can trigger the obligation but cannot discharge it. -/
private def inScope (keys : List Nat) (s : Frame) (pos : Cursor) (unknown : Bool)
    (o : Observation) : Bool :=
  o.cursor == pos && o.scope.all (holds keys s unknown) && o.branch.all (holds keys s unknown)

open Solver

def next (c : Cursor) : Cursor := {c with pc := c.pc+1}

def dest (g : Graph) (c : Cursor) : Op → Nat
  | .call id j | .jump id j => g.vertex ⟨id,j⟩
  | .go j | .test _ j => g.vertex ⟨c.scene,j⟩
  | _ => g.nodes.size

def hot (live : Array Bool) (i : Nat) := live[i]?.getD false

def edges (g : Graph) (live : Array Bool) (c : Cursor) (o : Op) : Bool :=
  match o with
  | .call .. | .test .. => !hot live (g.vertex (next c)) && !hot live (dest g c o)
  | .go .. | .jump .. => !hot live (dest g c o)
  | .ret | .returnmenu => true
  | _ => !hot live (g.vertex (next c))

/-- Packed narration and cues may be folded into the following vertex.
Every other instruction must decode at its own PC with exact successors. -/
def normalize : Op → Op
  | .nar .. => .nar none
  | op => op

def stutter (g : Graph) (c : Cursor) (o : Op) :=
  (o matches .nar .. | .event ..) && g.vertex c == g.vertex (next c)

def lineOK (g : Graph) (live : Array Bool) (c : Cursor) (o : Op) :=
  (hot live (g.vertex c) || edges g live c o) && (stutter g c o ||
    g.nodes[g.vertex c]?.any fun n =>
      n.pos == c && normalize n.ins.op == normalize o &&
      n.next == g.vertex (next c) && n.dest == dest g c o)

def checkLive (p : Program) (g : Graph) (goals : Array Nat) (live : Array Bool) :=
  goals.all (hot live) &&
    GlobalInvariants.checkProgramAt p (fun sc pc i => lineOK g live ⟨sc,pc⟩ i.op)
      (fun sc b n => (List.range' b n).all fun pc => lineOK g live ⟨sc,pc⟩ (.nar none))

variable {p : Program} {g : Graph} {goals : Array Nat} {live : Array Bool}
  {s t : State} {a : Action} {c : Cursor}

theorem checked (ok : checkLive p g goals live = true) {i : Instr}
    (f : p.fetch c = some i) : lineOK g live c i.op = true := by
  apply GlobalInvariants.checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2 _ f
  intro sc b n pc all lo hi _ _
  exact List.all_eq_true.mp all pc (by simp; omega)

def Dead (g : Graph) (live : Array Bool) (s : State) :=
  (∀ d, s.cursor = some d → hot live (g.vertex d) = false) ∧
  (∀ d ∈ s.stack, hot live (g.vertex d) = false)

theorem dead_of_edges (ok : ∀ {c i}, p.fetch c = some i →
    (hot live (g.vertex c) || edges g live c i.op) = true) (dead : Dead g live s)
    (inside : s.cursor.isSome = true) (run : transition p s a = some t) :
    Dead g live t := by
  cases pos : s.cursor <;> simp [pos] at inside
  rename_i c
  cases f : p.fetch c <;> simp [transition,pos,f] at run
  rename_i i
  have e := ok f
  have back := dead.2
  rw [dead.1 c pos,Bool.false_or] at e
  revert e
  apply execute_cases (motive := fun o _ u => edges g live c o = true → Dead g live u) run
  all_goals intros; rename_i edge
  all_goals simp [edges,dest,next] at edge
  all_goals try exact ⟨by simpa using edge,back⟩
  all_goals try solve | simp [Dead,title]
  · split
    · exact ⟨by simpa using edge.1,back⟩
    · exact ⟨by simpa using edge.2,back⟩
  · exact ⟨by simpa using edge.2,by simp; exact ⟨edge.1,back⟩⟩
  · split
    · simp [Dead,title]
    · rename_i d ds eq
      rw [eq] at back
      simp at back
      exact ⟨by simpa using back.1,back.2⟩

theorem dead_step (ok : checkLive p g goals live = true) (dead : Dead g live s)
    (inside : s.cursor.isSome = true) (run : transition p s a = some t) :
    Dead g live t :=
  dead_of_edges (fun f => (Bool.and_eq_true_iff.mp (checked ok f)).1) dead inside run

/-- Menu inputs in reverse chronological order. A run cannot leave title
again, so interrupts cannot join evidence from different plays. -/
abbrev History := List (State × Nat)

private def record (s : State) (xs : History) : Action → History
  | .choose i => (s,i)::xs
  | _ => xs

inductive Run (p : Program) (start : State) : History → State → Prop where
  | nil : Run p start [] start
  | snoc {xs u v a} : Run p start xs u → u.cursor.isSome = true →
      transition p u a = some v → v.cursor.isSome = true → Run p start (record u xs a) v

theorem checkLive_sound {xs : History} (ok : checkLive p g goals live = true)
    (dead : Dead g live s) (run : Run p s xs t) (pos : t.cursor = some c) :
    g.vertex c ∉ goals := by
  have h : Dead g live t := by
    clear pos
    induction run with
    | nil => exact dead
    | snoc _ inside step _ ih => exact dead_step ok ih inside step
  intro mem
  have on := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp ok).1 _ mem
  simp [h.1 c pos] at on

def Agree (keys : List Nat) (vs : Values) (r : Store) :=
  vs.size = keys.length ∧ ∀ k v, read keys vs k = some v → r.read k = v

private theorem uniqueIndex {keys : List Nat} {i j : Nat}
    (lt : keys.indexOf i < keys.length) (eq : keys.indexOf i = keys.indexOf j) : i = j := by
  have a : keys[keys.indexOf i]? = some i := by
    rw [List.getElem?_eq_getElem lt,Option.some.injEq]
    exact beq_iff_eq.mp (List.findIdx_getElem (w := lt) (p := (· == i)))
  rw [eq] at a
  exact beq_iff_eq.mp (List.findIdx_of_getElem?_eq_some (p := (· == j)) a)

theorem write_ok {keys : List Nat} {vs : Values} {r : Store} {v : Option Int}
    {n : Int} (h : Agree keys vs r) (k : Slot) (val : ∀ w, v = some w → n = w) :
    Agree keys (write keys vs k v) (r.write k n) := by
  constructor
  · unfold write
    dsimp only [write]
    split <;> try split
    all_goals simp [h.1]
  intro j w hw
  by_cases jf : j.bank = .f
  · simp only [read,write,jf,beq_self_eq_true,if_true] at hw
    by_cases same : j = k
    · subst j
      simp only [jf,beq_self_eq_true,if_true] at hw
      split at hw
      · simp [Array.getElem?_set] at hw
        simpa [Store.read_write] using val w hw
      · rename_i outside
        simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at hw
    rw [Store.read_write,if_neg same]
    apply h.2
    simp only [read,jf,beq_self_eq_true,if_true]
    split at hw <;> try exact hw
    rename_i bank
    split at hw <;> try exact hw
    rename_i lt
    have ne : keys.indexOf k.index ≠ keys.indexOf j.index := by
      intro eq
      have index := uniqueIndex (by rw [← h.1]; exact lt) eq
      cases k; cases j; simp_all
    simpa [Array.getElem?_set,ne] using hw
  · simp [read,jf] at hw

structure Query where
  steps : Array MenuStep
  bypass : MenuStep := #[]
  ifVisited : Bool := false
  keys : List Nat := []
  prior : MenuStep := #[]
  excluded : Array MenuStep := #[]
  skipped : Bool := false
  /-- Optional physical answers that also trigger the obligation. -/
  triggers : List (Cursor × Nat) := []

def atStep (steps : Array MenuStep) (n : Nat) := steps[n]?.getD #[]

def Picked (os : MenuStep) (s : State) (i : Nat) :=
  ∃ o ∈ os, o.action = some (.choose i) ∧ o.matches s (.choose i) = true

def Visited (q : Query) (xs : History) :=
  ∃ s i, (s,i) ∈ xs ∧
    ((∃ o ∈ atStep q.steps 0, ({o with action := none} : Observation).matches s (.choose i) = true) ∨
      (s.cursor.getD default,i) ∈ q.triggers)

def Avoids (q : Query) (xs : History) := ∀ s i, (s,i) ∈ xs → ¬Picked q.bypass s i

/-- An actual ordered subsequence, with a distinct concrete input for
each step. The newest input can extend the prefix by at most one. -/
inductive Ordered (steps : Array MenuStep) : History → Nat → Prop where
  | nil : Ordered steps [] 0
  | skip {xs n s i} : Ordered steps xs n → Ordered steps ((s,i)::xs) n
  | hit {xs n s i} : Ordered steps xs n → Picked (atStep steps n) s i → Ordered steps ((s,i)::xs) (n+1)

private def certain (q : Query) (f : Frame) (pos : Cursor) (i : Nat) (o : Observation) :=
  o.action == some (.choose i) && inScope q.keys f pos false o

private def visit (q : Query) (f : Frame) (pos : Cursor) (i : Nat) :=
  f.visited || ((atStep q.steps 0).any (inScope q.keys f pos true) || q.triggers.contains (pos,i))

private def count (q : Query) (f : Frame) (pos : Cursor) (i : Nat) :=
  if (atStep q.steps f.matched).any (certain q f pos i) then f.matched+1 else f.matched

/-- The most recent scoped visit supersedes the previous answer. An
uncertain visit invalidates certainty, even if the old answer matched. -/
private def updatePrior (q : Query) (f : Frame) (pos : Cursor) (i : Nat) :=
  q.prior.any (certain q f pos i) || (f.ready && !q.prior.any (inScope q.keys f pos true))

/-- Remember which excluded menu supplied the witness. An unrelated
menu cannot supersede its last answer. One witness suffices, even when
several exclusions hold simultaneously. -/
private def blocker (q : Query) (f : Frame) (pos : Cursor) (i : Nat) :=
  (List.range q.excluded.size).find? fun j => q.excluded[j]?.any fun os =>
    os.any (certain q f pos i) || (f.blocker == some j && !os.any (inScope q.keys f pos true))

private def pick (q : Query) (f : Frame) (pos : Cursor) (pc : Nat) (k : Slot) (i : Nat) :
    Option Frame :=
  if q.bypass.any (certain q f pos i) || count q f pos i == q.steps.size then none
  else some {f with
    pc, regs := write q.keys f.regs k (some i),
    matched := count q f pos i, visited := visit q f pos i, ready := updatePrior q f pos i,
    blocker := blocker q f pos i}

private def successors (q : Query) (f : Frame) (pos : Cursor) (pc dst : Nat) (o : Op) :
    List Frame :=
  let more := {f with pc}
  match o with
  | .set k e => [{more with regs := write q.keys f.regs k (eval (read q.keys f.regs) e)}]
  | .test e _ =>
    match eval (read q.keys f.regs) e with
    | none => [more,{f with pc := dst}]
    | some v => [if v == 0 then {f with pc := dst} else more]
  | .go _ | .jump .. => [{f with pc := dst}]
  | .call .. => [{f with pc := dst, stack := pc::f.stack}]
  | .ret => match f.stack with
    | [] => []
    | d::ds => [{f with pc := d,stack := ds}]
  | .returnmenu => []
  | .dialog k | .nameCheck k .. => [{more with regs := write q.keys f.regs k none}]
  | .menu k os => (List.range os.size).filterMap (pick q f pos pc k)
  | .nar _ | .event _ | .syscom _ => [more]

private def expand (g : Graph) (q : Query) (f : Frame) :=
  match g.nodes[f.pc]? with
  | some n => successors q f n.pos n.next n.dest (normalize n.ins.op)
  | none => []

private def active (live : Array Bool) (f : Frame) :=
  hot live f.pc || f.stack.any (hot live)

private def roots (p : Program) (g : Graph) (q : Query) : List Frame :=
  p.entries.toList.map fun e => {pc := g.vertex ⟨e.scene,0⟩, ready := q.skipped, regs := Array.mkArray q.keys.length (some 0)}

abbrev Frames := Std.HashSet Frame

private def safe (q : Query) (goals : Array Nat) (f : Frame) :=
  !(goals.contains f.pc && (!q.ifVisited || f.visited))

/-- Untrusted candidate generation. Even a successful search must
re-establish entry coverage and closure from its final table. -/
def candidate (p : Program) (g : Graph) (goals : Array Nat) (q : Query) (live : Array Bool)
    (stop : Frame → Bool := fun _ => false) (permit : Frame → Bool := fun _ => false) :
    Option Frames := Id.run do
  let mut todo := roots p g q
  let mut seen : Frames := {}
  while !todo.isEmpty do
    let f::rest := todo | break
    todo := rest
    unless active live f do continue
    let (old,updated) := seen.containsThenInsert f
    seen := updated
    if old then continue
    if seen.size > 1000000 || (!safe q goals f && !permit f) then return none
    if stop f then continue
    todo := expand g q f ++ todo
  return some seen

private def covered (live : Array Bool) (fs : Frames) (f : Frame) :=
  !active live f || fs.contains f

def checkFrames (p : Program) (g : Graph) (goals : Array Nat) (q : Query)
    (live : Array Bool) (fs : Frames) :=
  (roots p g q).all (covered live fs) &&
    fs.toList.all fun f => safe q goals f && (expand g q f).all (covered live fs)

def checkExclusion (p : Program) (g : Graph) (goals : Array Nat) (q : Query)
    (live : Array Bool) (fs : Frames) :=
  checkLive p g goals live && checkFrames p g goals q live fs

variable {q : Query} {f : Frame} {xs : History} {fs : Frames}

private def Last (q : Query) (xs : History) :=
  (match lastVisit q.prior xs with
    | none => q.skipped
    | some (s,i) => q.prior.any fun o => o.matches s (.choose i)) = true

private def Models (g : Graph) (q : Query) (f : Frame) (xs : History) (s : State) :=
  f.pc = g.vertex (s.cursor.getD default) ∧ f.stack = s.stack.map g.vertex ∧
  Agree q.keys f.regs s.regs ∧ Ordered q.steps xs f.matched ∧ (Visited q xs → f.visited = true) ∧
    (f.ready = true → Last q xs) ∧
    (∀ j, f.blocker = some j → ∃ os, q.excluded[j]? = some os ∧
      (lastVisit os xs).any (fun (v,i) => os.any fun o => o.matches v (.choose i)) = true)

private def Inv (g : Graph) (q : Query) (live : Array Bool) (fs : Frames) (xs : History) (s : State) :=
  Dead g live s ∨ Ordered q.steps xs q.steps.size ∨ ∃ f ∈ fs, Models g q f xs s

private theorem admitFrame (h : covered live fs f = true) (m : Models g q f xs s) :
    Inv g q live fs xs s := by
  simp only [covered,active,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    ← Std.HashSet.mem_iff_contains] at h
  rcases h with ⟨off,back⟩ | mem
  · left
    rw [m.1] at off
    rw [m.2.1] at back
    constructor
    · intro d pos; simpa [pos] using off
    · intro d hd
      exact Bool.eq_false_iff.mpr fun on => Bool.eq_false_iff.mp back
        (List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨d,hd,rfl⟩,on⟩)
  exact .inr (.inr ⟨_,mem,m⟩)

private def actual (s : State) (x : Expr × Bool) :=
  (x.1.eval s.regs != 0) == x.2

private theorem bounds (m : Models g q f xs s) (x : Option (Expr × Bool)) :
    (x.all (holds q.keys f false) = true → x.all (actual s) = true) ∧
    (x.all (actual s) = true → x.all (holds q.keys f true) = true) := by
  cases x with
  | none => simp
  | some pair =>
    cases h : eval (read q.keys f.regs) pair.1 with
    | none => simp [holds,h]
    | some v => simp [holds,h,actual,eval_sound m.2.2.1.2 h]

private theorem picked (m : Models g q f xs s) (pos : s.cursor = some c)
    {os : MenuStep} {i : Nat} (h : os.any (certain q f c i) = true) : Picked os s i := by
  obtain ⟨o,mem,ok⟩ := Array.any_eq_true'.mp h
  simp only [certain,inScope,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨act,⟨loc,sc⟩,br⟩ := ok
  refine ⟨o,mem,act,?_⟩
  have a := (bounds m o.scope).1 sc
  have b := (bounds m o.branch).1 br
  simp [Observation.matches,pos,loc,act]
  exact ⟨b,a⟩

private theorem visited (m : Models g q f xs s) (pos : s.cursor = some c)
    {i : Nat} (h : Visited q ((s,i)::xs)) : visit q f c i = true := by
  obtain ⟨u,j,mem,trigger⟩ := h
  rw [visit,Bool.or_eq_true]
  rcases List.mem_cons.mp mem with eq | past
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    right
    rw [Bool.or_eq_true]
    rcases trigger with ⟨o,member,hit⟩ | h
    case inr => exact .inr (by simpa [pos] using h)
    simp only [Observation.matches,Bool.and_eq_true,pos,beq_iff_eq,Option.some.injEq] at hit
    obtain ⟨⟨⟨⟨loc,_⟩,_⟩,br⟩,sc⟩ := hit
    left
    exact Array.any_eq_true'.mpr ⟨o,member,by
      simp only [inScope,Bool.and_eq_true,beq_iff_eq]
      exact ⟨⟨loc.symm,(bounds m o.scope).2 sc⟩,(bounds m o.branch).2 br⟩⟩
  exact .inl (m.2.2.2.2.1 ⟨u,j,past,trigger⟩)

private theorem fresh (m : Models g q f xs s) (pos : s.cursor = some c)
    {os : MenuStep} {i : Nat} (hit : os.any (certain q f c i)) :
    lastVisit os ((s,i)::xs) = some (s,i) ∧ os.any (fun o => o.matches s (.choose i)) = true := by
  obtain ⟨o,mem,act,yes⟩ := picked m pos hit
  have scope : ({o with action := none} : Observation).matches s (.choose i) = true := by
    simpa [Observation.matches,act] using yes
  have seen : os.any (fun a => ({a with action := none} : Observation).matches s (.choose i)) :=
    Array.any_eq_true'.mpr ⟨o,mem,scope⟩
  exact ⟨by simp [lastVisit,List.find?_cons,seen],
    Array.any_eq_true'.mpr ⟨o,mem,yes⟩⟩

private theorem stale (m : Models g q f xs s) (pos : s.cursor = some c)
    {os : MenuStep} (off : os.any (inScope q.keys f c true) = false) (i : Nat) :
    lastVisit os ((s,i)::xs) = lastVisit os xs := by
  have no : os.any (fun o => ({o with action := none} : Observation).matches s (.choose i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨o,mem,h⟩ := Array.any_eq_true'.mp hit
    simp [Observation.matches,pos] at h
    exact Bool.eq_false_iff.mp off (Array.any_eq_true'.mpr ⟨o,mem,by
      simp [inScope,h.1.1,(bounds m o.branch).2 h.1.2,(bounds m o.scope).2 h.2]⟩)
  simp [lastVisit,List.find?_cons,no]

private theorem prior_ok (m : Models g q f xs s) (pos : s.cursor = some c)
    {i : Nat} (ok : updatePrior q f c i = true) : Last q ((s,i)::xs) := by
  unfold Last
  simp only [updatePrior,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with ans|⟨ready,away⟩
  · obtain ⟨eq,hit⟩ := fresh m pos ans
    rw [eq]; exact hit
  · rw [stale m pos away i]
    exact m.2.2.2.2.2.1 ready

private theorem blocker_ok (m : Models g q f xs s) (pos : s.cursor = some c)
    {i : Nat} (j : Nat) (ok : blocker q f c i = some j) :
    ∃ os, q.excluded[j]? = some os ∧
      (lastVisit os ((s,i)::xs)).any (fun (v,k) => os.any fun o => o.matches v (.choose k)) = true := by
  have h := List.find?_some ok
  cases get : q.excluded[j]? with
  | none => simp [get] at h
  | some os =>
    refine ⟨os,rfl,?_⟩
    simp only [get,Option.any,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
    rcases h with hit | ⟨prev,away⟩
    · obtain ⟨eq,yes⟩ := fresh m pos hit
      simp [eq,yes]
    · obtain ⟨xs',mem,last⟩ := m.2.2.2.2.2.2 j prev
      rw [get] at mem
      cases mem
      rw [stale m pos away i]
      exact last

private theorem pick_sound (m : Models g q f xs s) (pos : s.cursor = some c)
    {i : Nat} {k : Slot} (avoid : Avoids q ((s,i)::xs))
    (closed : ∀ z, pick q f c (g.vertex (next c)) k i = some z → covered live fs z = true) :
    Inv g q live fs ((s,i)::xs)
      {s with cursor := some (next c), regs := s.regs.write k i} := by
  have ordered : Ordered q.steps ((s,i)::xs) (count q f c i) := by
    unfold count
    split
    · exact .hit m.2.2.2.1 (picked m pos (by assumption))
    · exact .skip m.2.2.2.1
  by_cases done : count q f c i = q.steps.size
  · exact .inr (.inl (done ▸ ordered))
  have miss : q.bypass.any (certain q f c i) = false :=
    Bool.eq_false_iff.mpr fun hit => avoid s i (by simp) (picked m pos hit)
  unfold pick at closed
  simp only [miss,Bool.false_or,beq_iff_eq,if_neg done] at closed
  exact admitFrame (closed _ rfl) ⟨rfl,m.2.1,write_ok m.2.2.1 k (by simp),ordered,visited m pos,prior_ok m pos,blocker_ok m pos⟩

private def Closed (g : Graph) (q : Query) (live : Array Bool) (fs : Frames) (f : Frame)
    (c : Cursor) (o : Op) :=
  ∀ z ∈ successors q f c (g.vertex (next c)) (dest g c o) (normalize o), covered live fs z = true

private theorem branch_mem {e : Expr} {d : Nat} (m : Models g q f xs s) :
    {f with pc := if e.eval s.regs != 0 then g.vertex (next c) else d} ∈
      successors q f c (g.vertex (next c)) d (.test e 0) := by
  cases h : eval (read q.keys f.regs) e with
  | none => by_cases b : e.eval s.regs = 0 <;> simp [successors,h,b]
  | some v =>
    have eq := eval_sound m.2.2.1.2 h
    by_cases b : v = 0 <;> simp [successors,h,eq,b]

private theorem concrete {o : Op} (m : Models g q f xs s) (pos : s.cursor = some c)
    (run : execute p s c o a = some t) (closed : Closed g q live fs f c o)
    (stay : t.cursor.isSome = true) (avoid : Avoids q (record s xs a)) :
    Inv g q live fs (record s xs a) t := by
  obtain ⟨stack,agree,ord,seen⟩ := m.2
  revert closed stay avoid
  apply execute_cases (motive := fun op act v => Closed g q live fs f c op →
    v.cursor.isSome = true → Avoids q (record s xs act) →
    Inv g q live fs (record s xs act) v) run
  all_goals intros; rename_i cl st av
  all_goals try contradiction
  all_goals try exact admitFrame (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,agree,ord,seen⟩
  case set k e =>
    exact admitFrame (cl _ (List.mem_singleton_self _))
      ⟨rfl,stack,write_ok agree k (fun _ => eval_sound agree.2),ord,seen⟩
  case test e j =>
    have h := cl _ (branch_mem (c := c) (d := g.vertex ⟨c.scene,j⟩) (e := e) m)
    split <;> rename_i b <;> simp only [b,if_true,if_false] at h
    · exact admitFrame h ⟨rfl,stack,agree,ord,seen⟩
    · exact admitFrame h ⟨rfl,stack,agree,ord,seen⟩
  case call =>
    exact admitFrame (cl _ (List.mem_singleton_self _))
      ⟨rfl,by simp [stack,next],agree,ord,seen⟩
  case ret =>
    split at st <;> try contradiction
    rename_i d ds eq
    rw [eq,List.map_cons] at stack
    simp only [Closed,normalize,successors,stack] at cl
    exact admitFrame (cl _ (List.mem_singleton_self _)) ⟨rfl,rfl,agree,ord,seen⟩
  case menuChoose k os i lt =>
    exact pick_sound m pos av fun z hz => cl z (List.mem_filterMap.mpr
      ⟨i,List.mem_range.mpr lt,hz⟩)
  all_goals exact admitFrame (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,write_ok agree _ (by simp),ord,seen⟩

private theorem move (ok : checkLive p g goals live = true)
    (inSet : f ∈ fs) (m : Models g q f xs s)
    (cl : ∀ n, g.nodes[f.pc]? = some n → s.cursor = some n.pos →
      ∀ z ∈ expand g q f, covered live fs z = true)
    (inside : s.cursor.isSome = true) (step : transition p s a = some t)
    (stay : t.cursor.isSome = true) (avoid : Avoids q (record s xs a)) :
    Inv g q live fs (record s xs a) t := by
  cases pos : s.cursor <;> simp [pos] at inside
  rename_i c
  cases fetch : p.fetch c <;> simp [transition,pos,fetch] at step
  rename_i i
  have pc : f.pc = g.vertex c := by simpa [pos] using m.1
  have line := checked ok fetch
  simp only [lineOK,Bool.and_eq_true,Bool.or_eq_true] at line
  rcases line.2 with quiet | node
  · have same : Inv g q live fs xs {s with cursor := some (next c)} := by
      exact .inr (.inr ⟨f,inSet,pc.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp quiet).2),m.2⟩)
    cases op : i.op <;> simp [stutter,op] at quiet
    all_goals cases a <;> simp [op,execute] at step <;> try (cases step; exact same)
    simp [guard] at step
    split at step <;> cases step
    contradiction
  · apply concrete m pos step _ stay avoid
    cases get : g.nodes[g.vertex c]? <;> simp [get] at node
    obtain ⟨⟨⟨loc,op⟩,nx⟩,dst⟩ := node
    have atNode := cl _ (pc.symm ▸ get) (by rw [loc,pos])
    simpa only [expand,pc,get,loc,op,nx,dst,Closed] using atNode

private theorem init {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (base : ∀ z ∈ roots p g q, covered live fs z = true) :
    Inv g q live fs [] {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} := by
  apply admitFrame (base _ (List.mem_map.mpr ⟨e,by simpa using entry,rfl⟩))
  refine ⟨rfl,rfl,⟨by simp,?_⟩,.nil,?_,?_,by simp⟩
  · intro k v hit
    simp only [read,Array.getElem?_mkArray] at hit
    split at hit <;> try contradiction
    rename_i bank
    split at hit <;> simp at hit
    subst v
    rw [Store.read,Store.lookupFilter r (·.bank == .g)]
    simp [beq_iff_eq.mp bank]
  · simp [Visited]
  · intro h; simpa [lastVisit] using h

private theorem invariant {u : State} (ok : checkExclusion p g goals q live fs = true)
    (run : Run p u xs s) (start : Inv g q live fs [] u) (avoid : Avoids q xs) :
    Inv g q live fs xs s := by
  simp only [checkExclusion,checkFrames,← Bool.and_assoc,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  induction run with
  | nil => exact start
  | @snoc ys v w act _ inside step stay ih =>
    have before : Avoids q ys := by
      intro r i mem
      apply avoid
      cases act <;> simp [record,mem]
    rcases ih before with dead | done | ⟨z,mem,m⟩
    · exact .inl (dead_step ok.1.1 dead inside step)
    · right; left
      cases act <;> first | exact done | exact .skip done
    · exact move ok.1.1 mem m (fun _ _ _ => (ok.2 z mem).2) inside step stay avoid

/-- The starting G bank and name mode are arbitrary. Entry guards can
only remove runs. No graph correctness hypothesis is needed. -/
def Necessary (p : Program) (g : Graph) (goals : Array Nat) (q : Query) : Prop :=
  ∀ e ∈ p.entries, ∀ (r : Store) (names : NameMode) {xs : History} {s : State} {c : Cursor},
    Run p {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s →
    s.cursor = some c → g.vertex c ∈ goals → Avoids q xs →
    (q.ifVisited = true → Visited q xs) → Ordered q.steps xs q.steps.size

theorem checkExclusion_sound (ok : checkExclusion p g goals q live fs = true) :
    Necessary p g goals q := by
  intro e entry r names ys u d run pos goal avoid visit
  have cert := ok
  simp only [checkExclusion,checkFrames,← Bool.and_assoc,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at cert
  rcases invariant ok run (init entry r names cert.1.2) avoid with dead | done | ⟨z,mem,m⟩
  · have on := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp cert.1.1).1 _ goal
    simp [dead.1 d pos] at on
  · exact done
  · have safe := (cert.2 z mem).1
    have atGoal : z.pc ∈ goals := by simpa [m.1,pos] using goal
    have hit : !q.ifVisited || z.visited := by
      cases eq : q.ifVisited <;> simp
      exact m.2.2.2.2.1 (visit eq)
    simp [EventNecessity.safe,atGoal,hit] at safe

/-- Reject choice cards whose interpretation depends on an additional
history predicate that is not in this abstract domain. -/
private def eligible (c : Catalog) (id : String) :=
  let cards := sitesFor c id
  !cards.isEmpty && cards.all fun z =>
    (z.site.action matches some (.choose _)) && z.prior.isNone && z.excludedChoices.isEmpty

def query (c : Catalog) (choices : Array String) (ifVisited : Bool)
    (unlessPicked : Option String) : Query :=
  let menus := fun id => (sitesFor c id).map (·.site)
  {steps := choices.map menus, bypass := unlessPicked.toArray.flatMap menus, ifVisited}

def requiresSequence (p : Program) (g : Graph) (c : Catalog)
    (choices : Array String) (goals : Array Nat) (ifVisited : Bool)
    (registers : Array (List Nat)) (unlessPicked : Option String := none) : Bool :=
  !choices.isEmpty && !goals.isEmpty && goals.all (· < g.nodes.size) &&
  choices.all (eligible c) && unlessPicked.all (eligible c) &&
  let base := query c choices ifVisited unlessPicked
  let scopeSlots := (base.steps.flatMap id ++ base.bypass).toList.flatMap scopeKeys
  let live := predecessors g goals
  registers.any fun slice =>
    let spec := {base with keys := (1089 :: slice ++ scopeSlots).eraseDups}
    (candidate p g goals spec live).any (checkExclusion p g goals spec live)

private theorem accepted {c : Catalog} {choices : Array String} {conditional : Bool}
    {registers : Array (List Nat)} {unlessPicked : Option String}
    (ok : requiresSequence p g c choices goals conditional registers unlessPicked = true) :
    ∃ keys fs, checkExclusion p g goals
      {query c choices conditional unlessPicked with keys} (predecessors g goals) fs = true := by
  simp only [requiresSequence,Bool.and_eq_true] at ok
  obtain ⟨slice,_,hit⟩ := Array.any_eq_true'.mp ok.2
  have someCert : ∀ (x : Option Frames) (f : Frames → Bool), x.any f = true → ∃ y, f y = true := by
    intro x f h; cases x <;> simp at h; exact ⟨_,h⟩
  obtain ⟨fs,cert⟩ := someCert _ _ hit
  exact ⟨_,fs,cert⟩

theorem requiresSequence_sound {c : Catalog} {choices : Array String} {conditional : Bool}
    {registers : Array (List Nat)} {unlessPicked : Option String}
    (ok : requiresSequence p g c choices goals conditional registers unlessPicked = true) :
    Necessary p g goals (query c choices conditional unlessPicked) := by
  obtain ⟨_,_,cert⟩ := accepted ok
  have h := checkExclusion_sound cert
  exact h

def eventGoals (p : Program) (g : Graph) (c : Catalog) (event : String) :=
  if event == "schoolTransfer" then
    g.nodes.filterMap fun n => if schoolTransfer p n.pos true then some (g.vertex n.pos) else none
  else (sites p c event).map fun o => g.vertex o.cursor

def check (p : Program) (g : Graph) (c : Catalog)
    (choices : Array Guide.GroupChoice) (event : String) (ifVisited : Bool) : Bool :=
  requiresSequence p g c (choices.map (·.choiceRef.nodeId)) (eventGoals p g c event) ifVisited (slices event)

def Goal (p : Program) (catalog : Catalog) (event : String) (c : Cursor) : Prop :=
  if event = "schoolTransfer" then schoolTransfer p c true = true
  else ∃ o ∈ sites p catalog event, o.cursor = c

private theorem goal_mem {catalog : Catalog} {event : String}
    (ok : checkLive p g (eventGoals p g catalog event) live = true)
    (goal : Goal p catalog event c) : g.vertex c ∈ eventGoals p g catalog event := by
  simp only [Goal,eventGoals,beq_iff_eq] at goal ⊢
  split at goal <;> rename_i h
  · rw [if_pos h]
    have transfer := goal
    cases f : p.fetch c <;> simp [schoolTransfer,f] at goal
    have line := (Bool.and_eq_true_iff.mp (checked ok f)).2
    simp only [stutter,goal.2.2,Bool.false_and,Bool.false_or] at line
    cases get : g.nodes[g.vertex c]? <;> simp [get] at line
    exact Array.mem_filterMap.mpr ⟨_,Array.mem_of_getElem? get,by simp [line.1.1.1,transfer]⟩
  · rw [if_neg h]
    obtain ⟨o,mem,rfl⟩ := goal
    exact Array.mem_map.mpr ⟨o,mem,rfl⟩

/-- In particular even school transfers are tied to actual VM writes,
rather than assuming that the solver enumerated every transfer. -/
theorem check_sound {catalog : Catalog} {choices : Array Guide.GroupChoice} {event : String}
    {conditional : Bool} (ok : check p g catalog choices event conditional = true)
    {e : Entry} (entry : e ∈ p.entries) {r : Store} {names : NameMode}
    (run : Run p {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some c) (goal : Goal p catalog event c) :
    let q := query catalog (choices.map (·.choiceRef.nodeId)) conditional none
    (conditional = true → Visited q xs) → Ordered q.steps xs q.steps.size := by
  unfold check at ok
  obtain ⟨_,_,cert⟩ := accepted ok
  have mem := goal_mem (Bool.and_eq_true_iff.mp cert).1 goal
  exact requiresSequence_sound ok e entry r names run pos mem
    (by rintro _ _ _ ⟨o,mem,_⟩; change o ∈ (#[] : MenuStep) at mem; simp at mem)

namespace Entrance

/-- A disjunction of actual menu choices and guard observations. The
observations can depend on the last answer at one earlier scoped menu. -/
structure Spec where
  observations : Array CardSite
  picks : Array Observation
  prior : Option Observation
  skipped : Bool
  keys : List Nat
  scope : Option (Expr × Bool)

def Spec.query (d : Spec) : Query :=
  {steps := #[d.picks],keys := d.keys,prior := d.prior.toList.toArray,skipped := d.skipped}

private def certainCard (d : Spec) (f : Frame) (pos : Cursor) (z : CardSite) :=
  z.site.action.isNone && z.excludedChoices.isEmpty && inScope d.keys f pos false z.site &&
  (z.prior.isNone || (f.ready && !z.fromSave && z.skipped == d.skipped &&
    d.prior.any fun o => decide (z.prior = some #[o])))

private def stop (g : Graph) (d : Spec) (f : Frame) :=
  g.nodes[f.pc]?.any fun n => d.observations.any (certainCard d f n.pos)

private def outside (d : Spec) (f : Frame) := !d.scope.all (holds d.keys f true)

def search (p : Program) (g : Graph) (goals : Array Nat) (d : Spec) (live : Array Bool) :=
  candidate p g goals d.query live (stop g d) (outside d)

def check (p : Program) (g : Graph) (goals : Array Nat) (d : Spec)
    (live : Array Bool) (fs : Frames) :=
  checkLive p g goals live && (roots p g d.query).all (covered live fs) &&
    fs.toList.all fun f => (safe d.query goals f || outside d f) &&
      (stop g d f || (expand g d.query f).all (covered live fs))


variable {d : Spec}

private theorem observed (m : Models g d.query f xs s) (pos : s.cursor = some c)
    (act : a ≠ .interrupt) {z : CardSite} (hit : certainCard d f c z = true)
    (mem : Choices) (cur : mem.current = xs) : z.matches s a mem = true := by
  simp only [certainCard,inScope,Bool.and_eq_true,Bool.or_eq_true,Option.isNone_iff_eq_none,
    Array.isEmpty_iff,beq_iff_eq,Bool.not_eq_true'] at hit
  obtain ⟨⟨⟨action,ex⟩,⟨loc,sc⟩,br⟩,last⟩ := hit
  have site : z.site.matches s a = true := by
    simp [Observation.matches,action,pos,loc,act]
    exact ⟨(bounds m z.site.branch).1 br,(bounds m z.site.scope).1 sc⟩
  rcases last with no | ⟨⟨⟨ready,localOnly⟩,skip⟩,h⟩
  · rw [CardSite.matches,ex,no,site]; simp [allowsHistory]
  cases prior : d.prior <;> simp [prior] at h
  have prev := m.2.2.2.2.2.1 ready
  rw [CardSite.matches,ex,site,h]
  rename_i o
  cases visit : lastVisit #[o] xs <;> simpa [localOnly,cur,skip,allowsHistory,Last,Spec.query,prior,visit] using prev

/-- A prefix within a single entry, with no declared observed entrance.
The last scoped visit is interpreted using the actual preceding choices. -/
inductive Miss (p : Program) (d : Spec) (start : State) : History → State → Prop where
  | nil : Miss p d start [] start
  | snoc {xs s t a} (mem : Choices) : Miss p d start xs s → s.cursor.isSome = true →
      transition p s a = some t → t.cursor.isSome = true → mem.current = xs →
      (∀ z ∈ d.observations, z.matches s a mem = false) → Miss p d start (record s xs a) t

private theorem noInterrupt (inside : s.cursor.isSome = true)
    (step : transition p s a = some t) (stay : t.cursor.isSome = true) : a ≠ .interrupt := by
  rintro rfl
  cases pos : s.cursor <;> simp [pos] at inside
  rename_i x
  cases f : p.fetch x <;> simp [transition,pos,f] at step
  rename_i i
  cases op : i.op <;> simp [op,execute,guard] at step <;> split at step <;> cases step <;> contradiction

private theorem preserved {u : State} (ok : check p g goals d live fs = true)
    (run : Miss p d u xs s) (start : Inv g d.query live fs [] u) :
    Inv g d.query live fs xs s := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  induction run with
  | nil => exact start
  | @snoc ys v w act mem _ inside step stay cur miss ih =>
    rcases ih with dead | done | ⟨z,hz,m⟩
    · exact .inl (dead_step ok.1.1 dead inside step)
    · right; left
      cases act <;> first | exact done | exact .skip done
    · refine move ok.1.1 hz m ?_ inside step stay ?_
      · intro n get pos
        rcases Bool.or_eq_true_iff.mp (ok.2 z hz).2 with cut | cl
        · simp [stop,get,Array.any_eq_true'] at cut
          obtain ⟨i,hi,hit⟩ := cut
          exact Bool.noConfusion ((observed m pos (noInterrupt inside step stay) hit mem cur).symm.trans
            (miss _ (Array.getElem_mem hi)))
        · exact List.all_eq_true.mp cl
      · simp [Avoids,Picked,Spec.query]

/-- If no observed card fired, a matching target requires a declared
choice in this entry. With no such choices the target is unreachable. -/
theorem check_sound (ok : check p g goals d live fs = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Miss p d {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some c) (goal : g.vertex c ∈ goals)
    (scope : d.scope.all (fun x => (x.1.eval s.regs != 0) == x.2) = true) :
    ∃ v i, (v,i) ∈ xs ∧ Picked d.picks v i := by
  have cert := ok
  simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at cert
  rcases preserved ok run (init entry r names cert.1.2) with dead | done | ⟨z,mem,m⟩
  · have on := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp cert.1.1).1 _ goal
    simp [dead.1 c pos] at on
  · suffices ∀ {ys n}, Ordered #[d.picks] ys n → n = 1 → ∃ v i, (v,i) ∈ ys ∧ Picked d.picks v i from
      this done rfl
    intro ys n ord
    induction ord <;> simp [atStep]
    · rename_i ih
      exact fun h => (ih h).elim fun v hv => hv.elim fun i hi => ⟨v,i,.inr hi.1,hi.2⟩
    · rename_i pick _
      rintro rfl
      exact ⟨_,_,.inl ⟨rfl,rfl⟩,pick⟩
  · have atGoal : z.pc ∈ goals := by simpa [m.1,pos] using goal
    have active := (bounds m d.scope).2 scope
    have safeAt := (cert.2 z mem).1
    simp [safe,atGoal,outside,show d.query.ifVisited = false from rfl,show d.scope.all (holds d.keys z true) = true from active] at safeAt

private def vertices (g : Graph) (targets : List CardSite) :=
  (targets.map fun z => g.vertex z.site.cursor).toArray

def certify (p : Program) (g : Graph) (targets : List CardSite) (d : Spec) :=
  let goals := vertices g targets
  let live := predecessors g goals
  targets.all (fun z => z.site.scope == d.scope &&
    ((p.fetch z.site.cursor).map Instr.op matches some (.menu ..))) &&
    (search p g goals d live).any (check p g goals d live)

theorem certify_sound {targets : List CardSite} (ok : certify p g targets d = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Miss p d {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    {target : CardSite} (mem : target ∈ targets) {choices : Choices}
    (hit : target.matches s a choices = true) :
    ∃ v i, (v,i) ∈ xs ∧ Picked d.picks v i := by
  simp only [certify,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at ok
  obtain ⟨all,proof⟩ := ok
  cases h : search p g (vertices g targets) d (predecessors g (vertices g targets)) <;>
    simp [h] at proof
  simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
  exact check_sound proof entry r names run hit.1.1.1.1.1.1
    (by simpa [vertices] using (List.mem_map_of_mem (f := fun z : CardSite => g.vertex z.site.cursor) mem))
    (by rw [← (all target mem).1]; exact hit.1.1.2)

end Entrance

/-- Expose the last-visit component of the checked invariant at any live
point. The action-free monitor observes visits but cannot consume a pick. -/
theorem monitor_sound {os : MenuStep} {ex : Array MenuStep} {skip : Bool} {keys : List Nat}
    (ok : checkExclusion p g #[]
      {steps := #[os.map fun o => {o with action := none}], prior := os, excluded := ex, skipped := skip, keys} live fs = true)
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some c) (onPath : live[g.vertex c]?.getD false = true) :
    ∃ z ∈ fs, z.pc = g.vertex c ∧
      (∀ k v, read keys z.regs k = some v → s.regs.read k = v) ∧
      ((z.ready || z.blocker.isSome) = true → allowsHistory ex {current := xs} → (match lastVisit os xs with
        | none => skip
        | some (u,i) => os.any fun o => o.matches u (.choose i)) = true) := by
  have cert := ok
  simp only [checkExclusion,checkFrames,Bool.and_eq_true,List.all_eq_true] at cert
  rcases invariant ok run (init entry r names cert.2.1) (by simp [Avoids,Picked]) with dead | ord | ⟨z,hz,m⟩
  · exact absurd onPath (Bool.eq_false_iff.mp (dead.1 c pos))
  · suffices ∀ {ys n}, Ordered #[os.map fun o => {o with action := none}] ys n → n = 0 from Nat.one_ne_zero (this ord) |>.elim
    intro ys n h
    induction h <;> simp_all [atStep,Picked]
    rename_i choice _
    obtain ⟨_,⟨_,_,rfl⟩,bad,_⟩ := choice
    contradiction
  refine ⟨z,hz,by simpa [pos] using m.1,m.2.2.1.2,?_⟩
  intro h valid
  rcases Bool.or_eq_true_iff.mp h with yes | no
  · exact m.2.2.2.2.2.1 yes
  · obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp no
    obtain ⟨opts,get,last⟩ := m.2.2.2.2.2.2 j hj
    have allowed := Array.all_eq_true_iff_forall_mem.mp valid opts (Array.mem_of_getElem? get)
    simp [last] at allowed
end Clannad.Verify.EventNecessity
