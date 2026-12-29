import Clannad.TrueEndCells
import Clannad.NameEquiv
import Clannad.EdgeFlow
import Std

namespace Clannad.TrueEndStrategy
open GlobalInvariants Generated

/-!
A title policy for Steam build 6751983. The first missing milestone selects a
script. School clears and the wish precede AFTER STORY. If necessary, replay
the Nagisa route and accept the update at 6514:348 to restore G55 and G56.
These enable the side stories that supply G8 and G11. Delay G7 until the other
sources guarantee twelve orbs. At thirteen, establish G43 first. An interrupted
player can already have G43 but lack G34, so take the repeat menu back to 6802
before the final pass.

The abstract interpreter follows the same menu function as the player.
An unknown test must succeed on both successors. Name predicates are unknown
even independently of each other, so the proof covers every valid profile
without aligning narration offsets or enumerating name masks. Only completed
subtrees enter the cache. Fuel exhaustion rejects the certificate.
-/

abbrev g (i : Nat) : Slot := ⟨.g,i⟩

/-- Each script chooses zero except at these binary decisions. -/
def picks : Nat → List (Nat × Nat)
  | 1 | 32 | 55 => [(415,587),(7100,25),(6421,49),(6423,347),(6424,249),(6428,251),(6430,1757),(6514,348)]
  | 2 => [(415,587),(1417,31),(1418,136),(6421,49),(1511,31)]
  | 3 | 31 => [(415,587),(2415,15),(416,481),(2422,113),(2423,625),(2505,19),(2506,483)]
  | 4 => [(7500,232),(3422,288),(3423,110),(3425,166),(3504,64)]
  | 5 => [(3415,43),(415,587),(4420,196),(4430,358),(4503,109),(4504,200),
      (4505,350),(4510,113),(4511,207),(4511,373)]
  | 6 => [(5418,140),(5430,883),(5430,1537)]
  | 9 => [(7500,232),(424,339)]
  | 12 => [(7100,25),(421,26),(422,322),(424,487),(7600,1166)]
  | 13 => []
  | 15 => [(415,587),(6421,49),(6423,347),(6424,249),(6428,251)]
  | 7 => [(6800,4224)]
  | 34 => [(6800,4467),(6800,4785),(6803,26)]
  | 43 | 45 => [(6800,4467),(6800,4785)]
  | _ => [(7100,626),(7100,939),(6800,4467),(6800,4785)]

def action (goal : Nat) (c : Cursor) (op : Op) : Action :=
  let pick := (picks goal).contains (c.scene,c.pc)
  match op with
  | .menu .. => .choose (if pick then 1 else 0)
  | .dialog .. => .answer pick
  | _ => .advance

/-- A partial store. Unlisted locals start at zero, unlisted globals are arbitrary.
Only the requested globals are tracked across writes. -/
structure Node where
  pc : Cursor
  stack : List Cursor := []
  regs : List (Slot × Option Int) := []
  deriving DecidableEq, Hashable, Inhabited

def Node.get (x : Node) (r : Slot) : Option Int :=
  (x.regs.lookup r).getD (if r.bank == .g then none else some 0)

def Node.put (x : Node) (r : Slot) (v : Option Int) : Node :=
  {x with regs := if r.bank == .g && (x.regs.lookup r).isNone then x.regs
    else (r,v) :: x.regs.filter (·.1 != r)}

def Node.eval (x : Node) : Expr → Option Int
  | .lit i => some i
  | .read r => x.get r
  | .bin op a b => do
    let i ← x.eval a
    if op == .or && i != 0 then return 1
    if op == .and && i == 0 then return 0
    let j ← x.eval b
    return (Expr.bin op (.lit i) (.lit j)).eval []

inductive Edges where
  | fail | finish | one (x : Node) | both (x y : Node)
  deriving Inhabited

def next (x : Node) (op : Op) (a : Action) : Edges :=
  let n := {x.pc with pc := x.pc.pc + 1}
  let y := {x with pc := n}
  match op, a with
  | .set r e, .advance => .one (y.put r (x.eval e))
  | .test e j, .advance =>
    let z := {x with pc := {x.pc with pc := j}}
    match x.eval e with
    | none => .both y z
    | some v => .one (if v != 0 then y else z)
  | .go j, .advance => .one {x with pc := {x.pc with pc := j}}
  | .jump s j, .advance => .one {x with pc := ⟨s,j⟩}
  | .call s j, .advance => .one {x with pc := ⟨s,j⟩, stack := n :: x.stack}
  | .ret, .advance =>
    match x.stack with
    | [] => .finish
    | c :: cs => .one {x with pc := c, stack := cs}
  | .returnmenu, .advance => .finish
  | .menu r opts, .choose i => if i < opts.size then .one (y.put r (some i)) else .fail
  | .dialog r, .answer b => .one (y.put r (some (truth b)))
  | .nameCheck r .., .advance => .one (y.put r none)
  | .syscom .., .advance | .nar .., .advance | .event .., .advance => .one y
  | _, _ => .fail

def targets (k : Nat) := if k == 55 then [55,56] else [k]

def edges (p : Program) (k : Nat) (x : Node) :=
  match p.fetch x.pc with
  | none => Edges.fail
  | some i => next x i.op (action k x.pc i.op)

abbrev Cache := Std.HashSet Node

def visit (p : Program) (k : Nat) : Nat → Node → Cache → Option Cache
  | 0, _, _ => none
  | n+1, x, seen =>
    if x ∈ seen then some seen else
    match edges p k x with
    | .fail => none
    | .finish => if (targets k).all (fun j => x.get (g j) == some 1 && g j != p.mode) then some seen else none
    | .one y => visit p k n y seen
    | .both y z => do
      let a ← visit p k n y seen
      let b ← visit p k n z a
      return b.insert x

def after (k : Nat) := [8,11,14,33,10,7,43,34,45].contains k

def root (k : Nat) (input : List (Nat × Int)) : Node :=
  ⟨⟨if after k then 6800 else 414,0⟩,[],input.map fun (j,v) => (g j,some v)⟩

def inputs (k : Nat) (count : Int) : List (Nat × Int) :=
  let base := [(k,0)]
  match k with
  | 55 => []
  | 3 | 31 => (13,1) :: base
  | 32 => (2,1) :: (0,count) :: base
  | 8 | 11 => (55,1) :: (56,1) :: base
  | 14 | 33 | 10 => (55,1) :: (56,1) :: (32,1) :: (8,1) :: (11,1) :: (0,count) :: base
  | 7 => (0,12) :: base
  | 43 => [(0,13),(8,1),(11,1)]
  | 34 => [(0,13),(43,1),(32,1)]
  | 45 => [(0,13),(34,1),(8,1),(11,1)]
  | _ => base

def start (k : Nat) (count : Int) :=
  let x := root k (inputs k count)
  {x with regs := x.regs ++ (targets k).map fun j => (g j,none)}

def certify (p : Program) (k : Nat) (count : Int) :=
  (visit p k 60000 (start k count) {}).isSome

variable {p : Program} {k : Nat} {x : Node} {s : State}

def Models (x : Node) (r : Store) := ∀ d v, x.get d = some v → r.read d = v

theorem Models.put {r : Store} {d : Slot} {o : Option Int} {v : Int}
    (h : Models x r) (w : ∀ i, o = some i → v = i) :
    Models (x.put d o) (r.write d v) := by
  intro a i hi
  by_cases e : a = d <;> simp only [Store.read_write,e,↓reduceIte] <;>
    unfold Node.put at hi <;> split at hi <;> rename_i cond
  · simp only [Bool.and_eq_true,Option.isNone_iff_eq_none] at cond
    simp [Node.get,e,cond.1,cond.2] at hi
  · exact w i (by simpa [Node.get,e] using hi)
  · exact h _ _ hi
  · apply h
    have keep (xs : List (Slot × Option Int)) :
        (xs.filter (·.1 != d)).lookup a = xs.lookup a := by
      induction xs with
      | nil => rfl
      | cons pair xs ih =>
        rcases pair with ⟨b,u⟩
        by_cases eq : b = d
        · simp [List.filter,List.lookup_cons,eq,beq_false_of_ne e,ih]
        · simp [List.filter,List.lookup_cons,bne_iff_ne.mpr eq,ih]
    simpa [Node.get,beq_false_of_ne e,List.lookup_cons,keep] using hi

theorem Models.eval {r : Store} (h : Models x r) (e : Expr) (v : Int)
    (hv : x.eval e = some v) : e.eval r = v := by
  induction e generalizing v with
  | lit => exact Option.some.inj hv
  | read => exact h _ _ hv
  | bin op a b ha hb =>
    simp only [Node.eval,Option.bind_eq_bind,Option.bind,Option.pure_def] at hv
    split at hv <;> try contradiction

    rename_i i hi
    simp only [Expr.eval,ha i hi]

    simp only at hv
    split at hv
    · rename_i c
      simp only [Bool.and_eq_true,beq_iff_eq] at c
      simp [c.1,c.2,truth,← Option.some.inj hv]
    split at hv
    · rename_i c
      simp only [Bool.and_eq_true,beq_iff_eq] at c
      simp [c.1,c.2,truth,← Option.some.inj hv]
    split at hv <;> try contradiction
    rename_i j hj
    rw [hb j hj]
    exact Option.some.inj hv

/-- Exactly one return. Every live step follows the executable menu policy. -/
inductive Run (p : Program) (k : Nat) : State → State → Prop where
  | stop {s : State} (idle : s.cursor = none) : Run p k s s
  | step {s t u : State} {c : Cursor} {i : Instr} (live : s.cursor = some c)
      (fetch : p.fetch c = some i) (exec : execute p s c i.op (action k c i.op) = some t)
      (tail : Run p k t u) : Run p k s u

def Node.state (x : Node) (r : Store) (b : Bool) (m : NameMode) : State :=
  ⟨some x.pc,x.stack,r,b,m⟩

def Win (p : Program) (k : Nat) (x : Node) :=
  ∀ r b m, Models x r → validProfile p m →
    ∃ u, Run p k (x.state r b m) u ∧ u.cursor = none ∧
      ∀ j ∈ targets k, u.regs.read (g j) = 1

def Ready (p : Program) (k : Nat) (x : Node) : Edges → Prop
  | .fail => False
  | .finish => ∀ j ∈ targets k, x.get (g j) = some 1 ∧ g j ≠ p.mode
  | .one y => Win p k y
  | .both y z => Win p k y ∧ Win p k z

theorem liftStep {op : Op} {a : Action} (ok : Ready p k x (next x op a))
    {r : Store} {b : Bool} {m : NameMode} (h : Models x r) (v : validProfile p m) :
    ∃ t u, execute p (x.state r b m) x.pc op a = some t ∧ Run p k t u ∧ u.cursor = none ∧
      ∀ j ∈ targets k, u.regs.read (g j) = 1 := by


  have finish (ok : Ready p k x .finish) :
      ∀ j ∈ targets k, (title p (x.state r b m)).regs.read (g j) = 1 := fun j hj => by
    simp only [title,Node.state,titleUpdate_read_ne (ok j hj).2,g,Store.read_persistent]
    exact h _ _ (ok j hj).1
  cases op <;> cases a <;> simp only [next] at ok <;> try exact False.elim (show False from ok)
  case ret.advance =>
    cases hs : x.stack <;> simp only [hs] at ok

    · exact ⟨_,_,by simp [execute,Node.state,hs],.stop rfl,rfl,finish ok⟩
    · simp only [Ready] at ok
      obtain ⟨u,hu⟩ := ok r b m h v
      exact ⟨_,u,by simp [execute,Node.state,hs],hu⟩
  case returnmenu.advance => exact ⟨_,_,rfl,.stop rfl,rfl,finish ok⟩
  case test.advance e j =>
    cases he : x.eval e <;> simp only [he,Ready] at ok
    · by_cases cond : e.eval r != 0
      · obtain ⟨u,hu⟩ := ok.1 r b m h v
        exact ⟨_,u,by simp only [execute,Node.state,cond,↓reduceIte]; rfl,hu⟩
      · obtain ⟨u,hu⟩ := ok.2 r b m h v
        exact ⟨_,u,by simp only [execute,Node.state,cond,↓reduceIte]; rfl,hu⟩
    · split at ok <;> rename_i cond <;> obtain ⟨u,hu⟩ := ok r b m h v <;>
        exact ⟨_,u,by simp only [execute,Node.state,h.eval _ _ he,cond,↓reduceIte]; rfl,hu⟩
  case menu.choose d opts i =>
    split at ok
    · rename_i hi
      simp only [Ready] at ok
      obtain ⟨u,hu⟩ := ok (r.write d i) b m (h.put (fun _ => Option.some.inj)) v
      exact ⟨_,u,by simp [execute,hi,Node.state,guard,Node.put],hu⟩
    · exact False.elim (show False from ok)
  all_goals simp only [Ready] at ok
  all_goals try
    obtain ⟨u,hu⟩ := ok r b m h v
    exact ⟨_,u,rfl,hu⟩

  case set.advance d e =>
    obtain ⟨u,hu⟩ := ok (r.write d (e.eval r)) b m (h.put (h.eval e)) v
    exact ⟨_,u,rfl,hu⟩
  case dialog.answer d yes =>
    obtain ⟨u,hu⟩ := ok (r.write d (truth yes)) b m (h.put (fun _ => Option.some.inj)) v
    exact ⟨_,u,rfl,hu⟩
  case nameCheck.advance d i defaultBit =>
    cases m with
    | steamDefault =>
      obtain ⟨u,hu⟩ := ok (r.write d (truth defaultBit)) b _ (h.put (by simp)) v
      exact ⟨_,u,rfl,hu⟩
    | custom j =>
      have hj : j < p.nameProfiles.size := of_decide_eq_true v
      obtain ⟨u,hu⟩ := ok (r.write d (truth (p.nameProfiles[j].testBit i))) b _ (h.put (by simp)) v
      exact ⟨_,u,by simp [execute,Node.state,hj,Node.put],hu⟩
  case syscom.advance on =>
    obtain ⟨u,hu⟩ := ok r on m h v
    exact ⟨_,u,rfl,hu⟩

theorem win (ok : Ready p k x (edges p k x)) : Win p k x := by
  intro r b m h v
  unfold edges at ok
  split at ok
  · exact False.elim (show False from ok)
  · rename_i i f
    obtain ⟨t,u,e,hu⟩ := liftStep (b := b) ok h v
    exact ⟨u,.step rfl f e hu.1,hu.2⟩

def Safe (p : Program) (k : Nat) (seen : Cache) := ∀ x ∈ seen, Win p k x

theorem visit_sound {n : Nat} {a b : Cache} (ok : visit p k n x a = some b)
    (safe : Safe p k a) : Win p k x ∧ Safe p k b := by
  induction n generalizing x a b with
  | zero => contradiction
  | succ n ih =>
    rw [visit] at ok
    split at ok
    · cases ok
      exact ⟨safe _ ‹_›,safe⟩
    split at ok <;> rename_i he
    · contradiction
    · split at ok <;> cases ok
      rename_i post
      exact ⟨win (by simpa only [he,Ready,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,
        bne_iff_ne] using post),safe⟩
    · exact ⟨win (by rw [he]; exact (ih ok safe).1),(ih ok safe).2⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at ok
      obtain ⟨a',h₁,b',h₂,rfl⟩ := ok
      obtain ⟨wy,sa⟩ := ih h₁ safe
      obtain ⟨wz,sb⟩ := ih h₂ sa
      have wx : Win p k x := win (by rw [he,Ready]; exact ⟨wy,wz⟩)
      refine ⟨wx,fun y mem => ?_⟩
      rcases Std.HashSet.mem_insert.mp mem with eq|mem
      · exact (eq_of_beq eq) ▸ wx
      · exact sb y mem

def Have (r : Store) (xs : List Nat) := ∀ i ∈ xs, r.read (g i) = 1

def promote (e : Expr) (v : Int) (r : Store) :=
  if e.eval r != 0 then r.write (g 1007) v else r

theorem keep {xs : List Nat} (small : ∀ j ∈ xs, j ≠ 1007)
    (e : Expr) (v : Int) (r : Store) : Have (promote e v r) xs ↔ Have r xs := by
  have eq (j : Nat) (m : j ∈ xs) : (promote e v r).read (g j) = r.read (g j) := by
    simp [promote,apply_ite (fun z => Store.read z (g j)),Store.read_write,g,small j m]
  exact ⟨fun h j m => (eq j m).symm.trans (h j m),fun h j m => (eq j m).trans (h j m)⟩

theorem unlock (r : Store) (h : Have r schoolClearFlags) :
    2 ≤ (promote promo2Guard 2 r).read (g 1007) := by
  simp [Have,schoolClearFlags,g] at h
  simp [promote,promo2Guard,Expr.eval,truth,h,g]
  split
  · simp [Store.read_write]
  · omega

def Promoted (r : Store) := Have r schoolClearFlags →
  2 ≤ r.read (g 1007) ∧ (r.read (g 45) = 1 → 3 ≤ r.read (g 1007))

theorem redraw (r : Store) : Promoted (titleUpdate program r) := by
  let a := promote (program.promotions[0].guard) 1 r
  let b := promote promo2Guard 2 a
  change Promoted (promote promo3Guard 3 b)
  intro h
  have ha := (keep (xs := schoolClearFlags) (by decide) _ _ _).mp h
  have hb : 2 ≤ b.read (g 1007) := unlock a ((keep (xs := schoolClearFlags) (by decide) _ _ _).mp ha)
  simp [promote,promo3Guard,Expr.eval,truth,g] at hb ⊢
  split
  · simp [Store.read_write]
  · omega

variable {m : NameMode}

theorem title_facts (reach : Reachable program {names := m} s) :
    s.names = m ∧ (s.cursor = none → Promoted s.regs) := by
  apply reach.invariant (P := fun t => t.names = m ∧ (t.cursor = none → Promoted t.regs))
  · intro a b step prev
    rcases splitStep step with ⟨_,_,_,rfl⟩ | ⟨c,i,u,_,_,e⟩
    · exact ⟨prev.1,by simp⟩
    apply execute_cases (motive := fun _ _ z => z.names = m ∧ (z.cursor = none → Promoted z.regs)) e <;>
      intros <;> try split
    all_goals simp [title,prev.1,redraw]
  · exact ⟨rfl,fun _ h => by have := h 1 (by decide); simp [Store.read] at this⟩

/-- G6 implies G30 by Domain.school, so the displayed unlock checklist
does not require a separate VM leg for that award. -/
def schoolOrder := [13,31,3,5,4,6,30,12,9,2,15,1]
def school := schoolOrder.erase 30
def early := [8,11,14,33,10]
def orbOrder := early ++ [7]
def order := school ++ [32] ++ orbOrder ++ [43,34,45]

def counts (k : Nat) : List Int :=
  if k == 32 then [8,9,10,11,12,13]
  else if [14,33,10].contains k then [9,10,11,12] else [0]

def check (p : Program) :=
  EdgeFlow.Progress.audit p && Verify.TrueEnd.closed p &&
    (55 :: order).all fun k => (counts k).all (certify p k)

def Fits (r : Store) (input : List (Nat × Int)) :=
  ∀ pair ∈ input, r.read (g pair.1) = pair.2

theorem start_models {r : Store} {n : Int} (h : Fits r (inputs k n)) :
    Models (start k n) (r.filter (·.1.bank == .g)) := by
  intro d v hv
  simp only [start,root,Node.get] at hv

  change (Segment.persistent r).read d = v
  rw [Segment.persistent_read]
  generalize he : List.lookup d _ = o at hv
  cases o with
  | none => cases e : d.bank <;> simp [e] at hv ⊢ <;> exact hv
  | some u =>
    have mem : (d,u) ∈ (inputs k n).map (fun x => (g x.1,some x.2)) ++
        (targets k).map (fun j => (g j,none)) := by
      obtain ⟨l,l',eq,_⟩ := List.lookup_eq_some_iff.mp he
      rw [eq]
      simp
    simp only [Option.getD_some] at hv
    subst u
    simp at mem

    obtain ⟨i,hi,rfl⟩ := mem
    exact h _ hi

inductive Leg (k : Nat) (s t : State) : Prop where
  | play {u : State} (entry : transition program s (.enter (if after k then 1 else 0)) = some u)
      (run : Run program k u t) (idle : t.cursor = none) : Leg k s t

theorem Run.reach {t : State} (h : Run p k s t) : Reachable p s t := by
  induction h with
  | stop => exact .refl _
  | step live fetch exec _ ih =>
    exact .cons (.act _ (by simp only [transition,live,fetch,Option.bind_eq_bind,Option.bind]; exact exec)) ih

theorem Leg.reach {t : State} (h : Leg k s t) : Reachable program s t := by
  cases h with
  | play e r _ => exact .cons (.act _ e) r.reach

def Enabled (k : Nat) (r : Store) := after k → 2 ≤ r.read (g 1007)

theorem leg (ok : check program) (valid : validProfile program s.names) (idle : s.cursor = none)
    (key : k ∈ 55 :: order) (en : Enabled k s.regs) {n : Int} (num : n ∈ counts k)
    (fits : Fits s.regs (inputs k n)) : ∃ t, Leg k s t ∧ Have t.regs (targets k) := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 k key) n num
  obtain ⟨_,h⟩ := Option.isSome_iff_exists.mp cert
  obtain ⟨t,run,pos,post⟩ := (visit_sound h (by simp [Safe])).1 _ true _ (start_models fits) valid
  refine ⟨t,.play ?_ run pos,post⟩

  have e₀ : program.entries[0]? = some ⟨552,414,.lit 1⟩ := rfl
  have e₁ : program.entries[1]? = some ⟨580,6800,.bin .ge (.read (g 1007)) (.lit 2)⟩ := rfl
  cases e : after k
  · simp [transition,idle,enterTitle,e₀,Expr.eval,guard,Node.state,start,root,e]
  · simp [transition,idle,enterTitle,e₁,Expr.eval,guard,Node.state,start,root,e,truth,en e]

/-- The prefix is a certificate of prerequisites, not an enumeration of histories. -/
abbrev Ordered (pre : List Nat) (k : Nat) :=
  (∀ j ∈ pre, j = 34 ∨ isMonotoneSlot (g j) = true) ∧
  (34 ∈ pre → k = 45) ∧
  (k = 34 ∨ isMonotoneSlot (g k) = true) ∧
  (k = 3 ∨ k = 31 → 13 ∈ pre) ∧
  (k = 32 ∨ after k = true → ∀ j ∈ school, j ∈ pre) ∧
  (after k = true → 32 ∈ pre) ∧
  (k ∈ [14,33,10,7,43,34,45] → 8 ∈ pre ∧ 11 ∈ pre) ∧
  (k ∈ [7,43,34,45] → ∀ j ∈ early, j ∈ pre) ∧
  (k ∈ [43,34,45] → 7 ∈ pre) ∧ (k = 34 → 43 ∈ pre) ∧ (k = 45 → 34 ∈ pre)

set_option maxRecDepth 4096 in
set_option synthInstance.maxSize 4096 in
theorem ordered {pre rest : List Nat} (eq : order = pre ++ k :: rest) : Ordered pre k := by
  have table : ∀ i ∈ List.range order.length, Ordered (order.take i) order[i]! := by
    unfold Ordered
    decide +kernel
  have lt : pre.length < order.length := by rw [eq]; simp
  have h := table _ (List.mem_range.mpr lt)
  rw [getElem!_pos order _ lt] at h
  simp only [eq,List.take_left,List.getElem_append_right (Nat.le_refl _),Nat.sub_self,List.getElem_cons_zero] at h
  exact h


structure Domain (m : NameMode) (s : State) : Prop where
  fresh : Reachable program {names := m} s
  idle : s.cursor = none
  valid : validProfile program m

theorem Domain.school (d : Domain m s) (ok : check program)
    (h : Have s.regs school) : Have s.regs schoolClearFlags := by
  have paid := EdgeFlow.Progress.clear_requires_light
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1 d.fresh
  have light := (progress_binary d.fresh (r := g 30) rfl).resolve_left
    (paid (by rw [show s.regs.read ⟨.g,6⟩ = 1 from h 6 (by decide)]; decide))
  simp [Have,TrueEndStrategy.school,schoolOrder,schoolClearFlags] at h ⊢
  simp [h,light]

theorem balance (d : Domain m s) (h : Have s.regs schoolClearFlags) :
    s.regs.read (g 0) = 8 + s.regs.read (g 7) + s.regs.read (g 8) + s.regs.read (g 10) +
      s.regs.read (g 11) + s.regs.read (g 14) + s.regs.read (g 33) - s.regs.read (g 32) := by
  have eq := (lightOrbs_conservation d.fresh d.idle).1
  simp [Have,schoolClearFlags,g] at h
  simp [orbFlags,flagSum,h] at eq
  unfold g
  omega

theorem funding (d : Domain m s) (h : Have s.regs schoolClearFlags) :
    (s.regs.read (g 32) = 0 → s.regs.read (g 0) ∈ counts 32) ∧
    (s.regs.read (g 8) = 1 → s.regs.read (g 11) = 1 →
      s.regs.read (g 0) ≠ 13 → s.regs.read (g 0) ∈ counts 14) := by
  have eq := balance d h
  have nonneg (j : Nat) (hj : isMonotoneSlot (g j)) : 0 ≤ s.regs.read (g j) := by
    have := progress_binary d.fresh hj
    omega
  have a := nonneg 7 rfl
  have b := nonneg 8 rfl
  have c := nonneg 10 rfl
  have e := nonneg 11 rfl
  have f := nonneg 14 rfl
  have i := nonneg 33 rfl
  have spend := progress_binary d.fresh (r := g 32) rfl
  have upper : s.regs.read (g 0) ≤ 13 := (lightOrbs_conservation d.fresh d.idle).2.2
  simp [counts]
  omega

theorem schema (d : Domain m s) (ok : check program) {pre rest : List Nat}
    (eq : order = pre ++ k :: rest) (held : Have s.regs pre) (missing : s.regs.read (g k) ≠ 1)
    (prepared : k ∈ early → Have s.regs [55,56]) :
    Enabled k s.regs ∧ ∃ n ∈ counts k, Fits s.regs (inputs k n) := by
  obtain ⟨_,_,bit,req,sch,spent,both,prior,seven,repeatBit,extra⟩ := ordered eq
  have clear (hk : k = 32 ∨ after k) :=
    d.school ok (fun j hj => held j (sch hk j hj))
  refine ⟨fun hk => ((title_facts d.fresh).2 d.idle (clear (.inr hk))).1,?_⟩
  have zero (ne : k ≠ 34) := (progress_binary d.fresh (bit.resolve_left ne)).resolve_right missing
  by_cases late : k ∈ [7,43,34,45]
  · have prev : Have s.regs early := fun i hi => held i (prior late i hi)
    have a : after k := by simp [after]; simp at late; omega
    have w := held 32 (spent a)
    have bal := balance d (clear (.inr a))
    simp [Have,early] at prev
    rw [w,prev.1,prev.2.1,prev.2.2.1,prev.2.2.2.1,prev.2.2.2.2] at bal
    by_cases hk : k = 7
    · subst k
      have z := zero (by decide)
      refine ⟨0,by decide,?_⟩
      simp [Fits,inputs,z]

      omega
    have tail : k ∈ [43,34,45] := (List.mem_cons.mp late).resolve_left hk
    have full : s.regs.read (g 0) = 13 := by have := held 7 (seven tail); omega
    have repeat' := fun e => held 43 (repeatBit e)
    have extra' := fun e => held 34 (extra e)
    simp at tail
    rcases tail with rfl|rfl|rfl <;> refine ⟨0,by decide,?_⟩
    · simp [Fits,inputs,prev,full]
    · simp [Fits,inputs,repeat' rfl,w,full]
    · simp [Fits,inputs,extra' rfl,prev,full]
  have z := zero (by simp at late; omega)
  by_cases wish : k = 32
  · subst k
    have c := clear (.inl rfl)
    refine ⟨_,(funding d c).1 z,?_⟩
    simp [Fits,inputs,z,c 2 (by decide)]
  by_cases as : k ∈ early
  · have prep := prepared as
    simp [Have] at prep
    have a : after k := by simp [after]; simp [early] at as; omega
    have w := held 32 (spent a)
    by_cases mid : k ∈ [14,33,10]
    · have pair := both (by simp; simp at mid; omega)
      have x := held 8 pair.1
      have y := held 11 pair.2
      have lt : s.regs.read (g 0) ≠ 13 := fun full =>
        missing ((lightOrbs_at_13_gen generated_checkLightOrbs d.fresh full).2.2 k
          (by simp [orbFlags]; simp at mid; omega))
      have n := (funding d (clear (.inr a))).2 x y lt
      simp at mid
      rcases mid with rfl|rfl|rfl <;> refine ⟨_,n,?_⟩ <;> simp [Fits,inputs,prep,w,x,y,z]
    have pair : k = 8 ∨ k = 11 := by simp [early] at as; simp at mid; omega
    rcases pair with rfl|rfl <;> refine ⟨0,by decide,?_⟩ <;> simp [Fits,inputs,prep,z]
  have mem : k ∈ order := by rw [eq]; simp
  have not55 : k ≠ 55 := by rintro rfl; exact (by decide : 55 ∉ order) mem
  refine ⟨0,by simp [early] at as; simp [counts,wish,as],?_⟩
  simp [early] at as
  simp at late
  unfold inputs
  split <;> try omega
  all_goals simp [Fits,z] <;> apply held <;> apply req <;> simp


def held (s : State) (j : Nat) := s.regs.read (g j) == 1
def remaining (s : State) := order.dropWhile (held s)
def setup (s : State) := !(held s 55 && held s 56)
def won (s : State) := held s 45 && s.regs.read (g 1007) == 3

/-- The copied school history is mutable. It only breaks ties between runs
with the same permanent prefix, and can be restored in one school run. -/
def rank (s : State) :=
  if won s then 0 else 2 * (remaining s).length + (setup s).toNat

def policy (s : State) : Option Nat :=
  if won s then none else
    (remaining s).head?.map fun j => if early.contains j && setup s then 55 else j

theorem prefixHeld (s : State) (xs : List Nat) : Have s.regs (xs.takeWhile (held s)) := by
  induction xs with
  | nil => simp [Have]
  | cons a xs ih =>
    simp only [List.takeWhile_cons]
    cases ha : held s a <;> simp [Have] at *
    exact ⟨eq_of_beq ha,ih⟩

theorem complete (d : Domain m s) (ok : check program) (h : Have s.regs order) : won s := by
  have clear := d.school ok (fun j hj => h j (by simp [order,hj]))
  have final := h 45 (by decide)
  have lo := ((title_facts d.fresh).2 d.idle clear).2 final
  have hi : s.regs.read (g 1007) ≤ 3 := (titleMode_prerequisites d.fresh).2.1
  simp [won,held,final,show s.regs.read (g 1007) = 3 by omega]

theorem advanceRank {t : State} {pre rest : List Nat}
    (eq : order = pre ++ k :: rest) (rem : remaining s = k :: rest)
    (keepPre : Have t.regs pre) (progress : t.regs.read (g k) = 1 ∨
      setup s = true ∧ setup t = false) (notWon : won s = false) : rank t < rank s := by
  have bound : remaining t = (k :: rest).dropWhile (held t) := by
    rw [remaining,eq,List.dropWhile_append_of_pos]
    exact fun j hj => beq_iff_eq.mpr (keepPre j hj)
  rw [rank,rank,rem,notWon,bound]
  have le := (List.dropWhile_sublist (l := rest) (held t)).length_le
  rcases progress with got|⟨a,b⟩
  · have pos : held t k := beq_iff_eq.mpr got
    rw [List.dropWhile_cons_of_pos pos]
    cases won t <;> cases setup s <;> cases setup t <;> simp [Bool.toNat] <;> omega
  · have le' := (List.dropWhile_sublist (l := k :: rest) (held t)).length_le
    rw [a,b]
    cases won t <;> simp [Bool.toNat] at * <;> omega

theorem Domain.next {t : State} (d : Domain m s) (run : Leg k s t) : Domain m t :=
  ⟨reachableTrans d.fresh run.reach,by cases run; assumption,d.valid⟩

theorem decrease (ok : check program) (d : Domain m s) (notWon : won s = false) :
    ∃ k t, policy s = some k ∧ Leg k s t ∧ rank t < rank s := by
  have prefixEq : order = order.takeWhile (held s) ++ remaining s :=
    (List.takeWhile_append_dropWhile _ _).symm
  have pre := prefixHeld s order
  have valid : validProfile program s.names := (title_facts d.fresh).1.symm ▸ d.valid
  cases rem : remaining s with
  | nil =>
    rw [rem,List.append_nil] at prefixEq
    have := complete d ok (prefixEq.symm ▸ pre)
    exact False.elim (Bool.noConfusion (notWon.symm.trans this))
  | cons j rest =>
    have miss := List.head_dropWhile_not (held s) order (by change remaining s ≠ []; rw [rem]; simp)
    rw [rem] at prefixEq
    have missing : s.regs.read (g j) ≠ 1 := by
      unfold remaining at rem
      simp only [rem,List.head_cons] at miss
      exact beq_eq_false_iff_ne.mp miss
    obtain ⟨mono,last,_⟩ := ordered prefixEq
    have advance {t : State} {goal : Nat} (run : Leg goal s t)
        (progress : t.regs.read (g j) = 1 ∨ setup s ∧ setup t = false)
        (final : j = 45 → t.regs.read (g 45) = 1) : rank t < rank s := by
      refine advanceRank prefixEq rem ?_ progress notWon
      intro i hi
      rcases mono i hi with rfl|stable
      · have cells := Verify.TrueEnd.title_cells
          (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 m
          (d.next run).fresh (d.next run).idle
        have lo : t.regs.read (g 45) ≤ t.regs.read (g 34) := cells.2.1
        have hi' : t.regs.read (g 34) ≤ 1 := cells.2.2.1
        rw [final (last hi)] at lo
        omega
      · exact progress_monotone run.reach stable (pre i hi)
    by_cases need : early.contains j && setup s
    · obtain ⟨t,run,h⟩ := leg (k := 55) ok valid d.idle (by simp) (by simp [Enabled,after])
        (n := 0) (by decide) (by simp [Fits,inputs])
      refine ⟨55,t,by
        simp only [policy,notWon,rem,List.head?_cons,Option.map,need,↓reduceIte,Bool.false_eq_true],
        run,advance run (.inr ?_) ?_⟩
      · simp [targets,Have] at h
        exact ⟨(Bool.and_eq_true_iff.mp need).2,by simp [setup,held,h]⟩
      · rintro rfl
        simp [early] at need
    · obtain ⟨en,n,num,fit⟩ := schema d ok prefixEq pre missing (by
        intro he
        simp [he,setup,held] at need
        simp [Have,need])
      have key : j ∈ 55 :: order := by rw [prefixEq]; simp
      obtain ⟨t,run,h⟩ := leg ok valid d.idle key en num fit
      have got := h j (by simp [targets,show j ≠ 55 by
        have mem : j ∈ order := by rw [prefixEq]; simp
        rintro rfl
        exact (by decide : 55 ∉ order) mem])
      exact ⟨j,t,by
        simp only [policy,notWon,rem,List.head?_cons,Option.map,need,↓reduceIte,Bool.false_eq_true],
        run,advance run (.inl got) (fun e => e ▸ got)⟩

/-- A play of the feedback policy, indexed by the exact number of title returns. -/
inductive Campaign : State → Nat → State → Prop where
  | stop {s : State} (endGame : won s) : Campaign s 0 s
  | play {s t u : State} {k n : Nat} (choose : policy s = some k)
      (leg : Leg k s t) (tail : Campaign t n u) : Campaign s (n+1) u

theorem bounded {s : State} (ok : check program) (d : Domain m s) :
    ∃ n t, Campaign s n t ∧ n ≤ rank s ∧ Reachable program s t ∧
      t.cursor = none ∧ t.regs.read (g 45) = 1 ∧ t.regs.read (g 1007) = 3 := by
  cases h : won s with
  | true =>
    exact ⟨0,s,.stop h,Nat.zero_le _,.refl _,d.idle,by simpa [won,held] using h⟩
  | false =>
    obtain ⟨j,t,choice,run,lt⟩ := decrease ok d h
    obtain ⟨n,u,tail,le,reach,post⟩ := bounded ok (d.next run)
    exact ⟨n+1,u,.play choice run tail,by omega,reachableTrans run.reach reach,post⟩
termination_by rank s

/-- Any fresh-reachable title, including the result of any legal interruption.
The bound counts returns after the last external interruption. The verifier
discharges the executable certificate premise on the generated program. -/
theorem strategy (ok : check program) (valid : validProfile program m)
    (fresh : Reachable program {names := m} s) (idle : s.cursor = none) :
    ∃ n t, Campaign s n t ∧ n ≤ 43 ∧ Reachable program s t ∧
      t.cursor = none ∧ t.regs.read (g 45) = 1 ∧ t.regs.read (g 1007) = 3 := by
  obtain ⟨n,t,run,le,post⟩ := bounded ok ⟨fresh,idle,valid⟩
  have len : (remaining s).length ≤ 21 := (List.dropWhile_sublist (l := order) (held s)).length_le
  refine ⟨n,t,run,Nat.le_trans le ?_,post⟩
  unfold rank
  cases won s <;> cases setup s <;> simp [Bool.toNat] <;> omega

abbrev achievementFlag := 116

/-- At a fresh-reachable title the final VM flag entails the Steam
achievement observation. The converse is not required for planner completion. -/
theorem achievement (ok : check program) (fresh : Reachable program {names := m} s)
    (idle : s.cursor = none) (finalFlag : s.regs.read (g 45) = 1) :
    s.regs.read (g achievementFlag) = 1 := by
  have stable := Verify.TrueEnd.title_cells
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 m fresh idle
  simp only [Verify.TrueEnd.Stable, Verify.TrueEnd.read, Verify.TrueEnd.g, g, achievementFlag] at stable finalFlag ⊢
  omega

end Clannad.TrueEndStrategy
