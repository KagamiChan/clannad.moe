import Lean.Data.Json

/-! A requirement is relative to one entry and one exit in a reduced choice graph.
We compute the complement of the greatest fixed point of mandatory labels.
One bit per label propagates finite avoiding paths backwards, alongside
an unrestricted reachability bit to rule out vacuous requirements. -/
namespace Steam.Required

structure Row where
  site : String
  children : Array Nat
  deriving Inhabited, Lean.FromJson

abbrev Pick := String × Nat

def permits (skipLabel : Option Pick) (label : Pick) : Prop :=
  match skipLabel with
  | none => True
  | some p => label ≠ p

inductive Path (rows : Array Row) (goal : String) (skipLabel : Option Pick) : Nat → Prop where
  | done {i} (bound : i < rows.size) (hit : rows[i].site = goal)
      (leaf : rows[i].children.size = 0) : Path rows goal skipLabel i
  | step {i j} (bound : i < rows.size) (option : j < rows[i].children.size)
      (other : permits skipLabel (rows[i].site, j))
      (rest : Path rows goal skipLabel rows[i].children[j]) : Path rows goal skipLabel i

abbrev Avoids (rows : Array Row) (goal : String) (pick : Pick) :=
  Path rows goal (some pick)

/-- Pointwise intersection of edge labels union successor requirements.
Goal leaves contribute the empty set, other leaves the universe. -/
def transfer (rows : Array Row) (goal : String) (X : Nat → Pick → Prop)
    (i : Nat) (p : Pick) : Prop :=
  (∀ h : i < rows.size, rows[i].site = goal → rows[i].children.size ≠ 0) ∧
  ∀ (h : i < rows.size) (j : Nat) (opt : j < rows[i].children.size),
    (rows[i].site,j) = p ∨ X rows[i].children[j] p

def mandatoryAt (rows : Array Row) (goal : String) (i : Nat) (p : Pick) :=
  ¬ Avoids rows goal p i

theorem greatest_fixed_point (rows : Array Row) (goal : String) :
    (∀ i p, mandatoryAt rows goal i p ↔ transfer rows goal (mandatoryAt rows goal) i p) ∧
    ∀ X, (∀ i p, X i p → transfer rows goal X i p) →
      ∀ i p, X i p → mandatoryAt rows goal i p := by
  constructor
  · intro i p
    constructor
    · intro m
      refine ⟨fun h hit leaf => m (.done h hit leaf), ?_⟩
      intro h j opt
      by_cases same : (rows[i].site,j) = p
      · exact .inl same
      · exact .inr fun path => m (.step h opt same path)
    · intro t path
      cases path with
      | done h hit leaf => exact t.1 h hit leaf
      | step h opt other rest => exact ((t.2 h _ opt).resolve_left other) rest
  · intro X post i p hi path
    induction path with
    | done h hit leaf => exact (post _ _ hi).1 h hit leaf
    | step h opt other _ ih => exact ih (((post _ _ hi).2 h _ opt).resolve_left other)

def allLt (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat := 0) : Bool :=
  if h : i < n then
    if p i h then allLt n p (i + 1) else false
  else true
termination_by n - i

theorem allLt_true {n : Nat} {p : (i : Nat) → i < n → Bool} {k : Nat}
    (ok : allLt n p k = true) : ∀ i (h : i < n), k ≤ i → p i h = true := by
  intro i h hk
  unfold allLt at ok
  rw [dif_pos (Nat.lt_of_le_of_lt hk h)] at ok
  split at ok
  · rcases Nat.eq_or_lt_of_le hk with rfl | lt
    · assumption
    · exact allLt_true ok i h lt
  · contradiction
termination_by n - k

/-- Each lane represents paths avoiding one label everywhere it occurs.
Lane zero records ordinary reachability. A lookup must round-trip through
the witness, so even an incorrect index cannot alias two distinct picks. -/
structure Lanes where
  labels : Array Pick
  index : Std.HashMap Pick Nat
  top : Nat
  top_eq : top = 2 ^ (labels.size + 1) - 1

def lanes (labels : Array Pick) : Lanes := Id.run do
  let mut index := {}
  for h : i in [:labels.size] do
    index := Std.HashMap.insert index labels[i] i
  return ⟨labels,index,2 ^ (labels.size + 1) - 1,rfl⟩

namespace Lanes
variable (l : Lanes)

def lane (p : Pick) : Nat :=
  let i := l.index.getD p l.labels.size
  if l.labels[i]? == some p then i+1 else 0

def mask (p : Pick) : Nat :=
  let k := l.lane p
  if k = 0 then l.top else l.top ^^^ (2 ^ k)

def Represents (k : Nat) (skipLabel : Option Pick) : Prop :=
  k < l.labels.size + 1 ∧ ∀ p, (l.mask p).testBit k = true ↔ permits skipLabel p

theorem ordinary : l.Represents 0 none := by
  refine ⟨by omega, fun p => ?_⟩
  simp only [mask, l.top_eq, permits]
  split <;> simp_all [Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]

theorem selected (p : Pick) (ok : l.lane p ≠ 0) : l.Represents (l.lane p) (some p) := by
  have back (q : Pick) (h : l.lane q ≠ 0) : l.labels[l.lane q - 1]? = some q := by
    simp only [lane] at h ⊢
    split <;> simp_all
  have lt : l.lane p < l.labels.size + 1 := by
    obtain ⟨_,_⟩ := Array.getElem?_eq_some_iff.mp (back p ok)
    omega
  refine ⟨lt, fun q => ?_⟩
  have same : l.lane q = l.lane p ↔ q = p := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    have b := back q (by omega)
    rw [h, back p ok] at b
    exact (Option.some.inj b).symm
  simp only [mask, l.top_eq, permits]
  split
  · simp [Nat.testBit_two_pow_sub_one,lt, show q ≠ p from fun h => by subst q; contradiction]
  · simp [Nat.testBit_two_pow_sub_one,lt,Nat.testBit_two_pow,same]

end Lanes

def bits (a : Array Nat) (i : Nat) := a[i]?.getD 0

private def seed (rows : Array Row) (goal : String) (l : Lanes) :=
  rows.map fun r => if r.site = goal ∧ r.children.size = 0 then l.top else 0

private def relax (rows : Array Row) (l : Lanes) (a : Array Nat) (edge : Nat × Nat) :=
  let (i,j) := edge
  if h : i < rows.size then
    let r := rows[i]
    if v : j < r.children.size then
      a.setIfInBounds i (bits a i ||| (bits a r.children[j] &&& l.mask (r.site,j)))
    else a
  else a

private def Supported (rows : Array Row) (goal : String) (skipLabel : Option Pick)
    (k : Nat) (a : Array Nat) :=
  ∀ i, (bits a i).testBit k = true → Path rows goal skipLabel i

/-- Each newly set bit points to a successor bit from a strictly earlier
prefix of the schedule. Cycles cannot support themselves. -/
private theorem relax_sound {rows goal l skipLabel k a} (rep : Lanes.Represents l k skipLabel)
    (old : Supported rows goal skipLabel k a) (e : Nat × Nat) :
    Supported rows goal skipLabel k (relax rows l a e) := by
  obtain ⟨i,j⟩ := e
  unfold relax
  dsimp only
  split <;> try exact old
  split <;> try exact old
  rename_i h v
  intro u hu
  simp only [bits, Array.getElem?_setIfInBounds] at hu
  split at hu
  · subst u
    split at hu
    · simp only [Option.getD_some, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true,
        Bool.and_eq_true] at hu
      exact hu.elim (old _) fun pair => .step h v ((rep.2 _).mp pair.2) (old _ pair.1)
    · simp at hu
  · exact old _ hu

def replayMasks (rows : Array Row) (goal : String) (l : Lanes)
    (order : Array (Nat × Nat)) :=
  order.foldl (relax rows l) (seed rows goal l)

/-- In the complement of the mandatory masks, intersection becomes union
and inserting an edge label becomes deleting its avoidance lane. -/
def closed (rows : Array Row) (goal : String) (l : Lanes) (a : Array Nat) : Bool :=
  allLt rows.size fun i h =>
    let r := rows[i]
    let here := bits a i
    here == l.top || ((r.site != goal || !r.children.isEmpty) &&
      allLt r.children.size fun j opt =>
        let next := bits a r.children[j]
        next == 0 || (here ||| (next &&& l.mask (r.site,j))) == here)

/-- An arbitrary update schedule suffices if the final masks are closed.
Completeness uses earlier prefixes as shared decreasing ranks. Soundness
of every reported necessity follows by induction on an avoiding path. -/
theorem meet_paths {rows : Array Row} {goal : String} {l : Lanes} {k : Nat}
    {skipLabel : Option Pick} (rep : l.Represents k skipLabel) (order : Array (Nat × Nat))
    (ok : closed rows goal l (replayMasks rows goal l order) = true) (i : Nat) :
    (bits (replayMasks rows goal l order) i).testBit k = true ↔ Path rows goal skipLabel i := by
  have full : l.top.testBit k = true := by
    simp [l.top_eq,Nat.testBit_two_pow_sub_one,rep.1]
  constructor
  · suffices Supported rows goal skipLabel k (replayMasks rows goal l order) from this i
    have init : Supported rows goal skipLabel k (seed rows goal l) := by
      intro u hu
      by_cases h : u < rows.size
      · simp only [seed, bits, Array.getElem?_map, Array.getElem?_eq_getElem h,
          Option.map_some', Option.getD_some] at hu
        split at hu
        · rename_i yes; exact .done h yes.1 yes.2
        · simp at hu
      · simp [seed, bits, Array.getElem?_eq_none (Nat.le_of_not_lt h)] at hu
    exact Array.foldl_induction (as := order) (fun _ => Supported rows goal skipLabel k)
      init (f := relax rows l) fun _ _ before => relax_sound rep before _
  · generalize replayMasks rows goal l order = a at ok ⊢
    intro path
    induction path with
    | @done u h hit leaf =>
      have row := allLt_true ok u h (Nat.zero_le _)
      have eq : bits a u = l.top := by simpa [hit,Array.isEmpty,leaf] using row
      rwa [eq]
    | @step u j h opt other _ ih =>
      have row := (Bool.or_eq_true _ _).mp (allLt_true ok u h (Nat.zero_le _))
      rcases row with yes | rest
      · rw [eq_of_beq yes]; exact full
      have edge := allLt_true ((Bool.and_eq_true _ _).mp rest).2 j opt (Nat.zero_le _)
      rcases (Bool.or_eq_true _ _).mp edge with empty | eq
      · rw [eq_of_beq empty, Nat.zero_testBit] at ih; contradiction
      replace eq := eq_of_beq eq
      have he := congrArg (fun n : Nat => n.testBit k) eq
      simp only [Nat.testBit_or,Nat.testBit_and,ih,(rep.2 _).mpr other,
        Bool.and_true,Bool.or_true] at he
      exact he.symm

/-- One-based BFS levels up to the given limit, with zero for unseen rows.
Forward shortest paths and backward route reachability independently
check these candidate labels against their respective edge inequalities. -/
def levels (size : Nat) (edges : Nat → Array Nat) (seeds : Array Nat) (limit : Nat) : Array Nat := Id.run do
  let mut d := Array.mkArray size 0
  if limit == 0 then return d
  let mut queue := #[]
  for i in seeds do
    if d[i]? == some 0 then
      d := d.set! i 1
      queue := queue.push i
  let mut head := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    let next := d[i]! + 1
    if next > limit then continue
    for j in edges i do
      if d[j]? == some 0 then
        d := d.set! j next
        queue := queue.push j
  return d

/-- Reverse adjacency is shared by all goals in a chapter bundle. The
kernel theorem does not assume the scheduler or this index is correct. -/
abbrev Parents := Array (Array (Nat × Nat))

def parents (rows : Array Row) : Parents := Id.run do
  let mut back := Array.mkArray rows.size #[]
  for h : i in [:rows.size] do
    let children := rows[i].children
    for o : j in [:children.size] do
      let child := children[j]
      back := back.modify child (·.push (i,j))
  return back

-- Each intermediate array is the result of a legal sequence of relaxations.
-- Erase that sequence instead of allocating it and replaying every update.
private abbrev ReachableMasks (rows : Array Row) (goal : String) (l : Lanes) :=
  { a : Array Nat // ∃ order, replayMasks rows goal l order = a }

private def update {rows goal l} (a : ReachableMasks rows goal l) (e : Nat × Nat) :
    ReachableMasks rows goal l :=
  ⟨relax rows l a.val e, by
    obtain ⟨order, eq⟩ := a.property
    refine ⟨order.push e, ?_⟩
    simp only [← eq, replayMasks, ← Array.foldl_toList, Array.push_toList,
      List.foldl_append, List.foldl_cons, List.foldl_nil]⟩

private def schedule (rows : Array Row) (back : Parents) (goal : String) (l : Lanes) :
    ReachableMasks rows goal l := Id.run do
  let mut a : ReachableMasks rows goal l := ⟨seed rows goal l, ⟨#[],rfl⟩⟩
  let mut todo := #[]
  for h : i in [:a.val.size] do
    if a.val[i] != 0 then todo := todo.push i
  let mut head := 0
  while head < todo.size do
    let child := todo[head]!
    head := head + 1
    for e in back[child]?.getD #[] do
      let old := bits a.val e.1
      if (old ||| bits a.val child) == old then continue
      a := update a e
      if bits a.val e.1 != old then
        todo := todo.push e.1
  return a

/-- One certified result for all picks at a fixed exit. A missing path to
the exit rejects the batch even if all avoidance bits are clear. -/
def batch (rows : Array Row) (back : Parents) (start : Nat) (goal : String)
    (labels mandatory : Array Pick) : Bool :=
  let l := lanes labels
  let a := (schedule rows back goal l).val
  let atRoot := bits a start
  closed rows goal l a && atRoot.testBit 0 &&
    labels.all fun p => l.lane p != 0 && atRoot.testBit (l.lane p) != mandatory.contains p

theorem batch_sound {rows back start goal labels mandatory}
    (ok : batch rows back start goal labels mandatory = true) :
    Path rows goal none start ∧ ∀ p ∈ labels,
      (mandatory.contains p = false ↔ Avoids rows goal p start) := by
  simp only [batch, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, bne_iff_ne] at ok
  let l := lanes labels
  obtain ⟨order,eq⟩ := (schedule rows back goal l).property
  rw [← eq] at ok
  refine ⟨(meet_paths l.ordinary order ok.1.1 start).mp ok.1.2, ?_⟩
  intro p hp
  obtain ⟨present,eq⟩ := ok.2 p hp
  have iff := meet_paths (l.selected p present) order ok.1.1 start
  rw [Bool.eq_not_of_ne eq] at iff
  simpa using iff

end Steam.Required
