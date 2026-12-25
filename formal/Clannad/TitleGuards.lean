import Std

/-! A joint image certificate for ordered Boolean decision diagrams.
Levels count remaining input bits down to zero. A smaller level ignores
the current bit. The result describes simultaneous truth of availability
predicates at one title, not simultaneous visits during one play. -/

namespace Clannad.TitleGuards

structure Node where
  level : Nat
  low : Nat
  high : Nat

abbrev Table := Nat → Node

def branch (t : Table) (n : Nat) (b : Bool) (i : Nat) : Nat :=
  let u := t i
  if u.level == n then if b then u.high else u.low else i

def ordered (t : Table) (size width i : Nat) : Bool :=
  let u := t i
  u.level ≤ width && (if u.level == 0 then true else
    u.low < size && u.high < size && (t u.low).level < u.level && (t u.high).level < u.level)

/-- Original bit 520 comes first, bit 710 last. The terminal IDs are 0 and 1. -/
def eval (t : Table) : List Bool → Nat → Nat
  | [], i => i
  | b :: xs, i => eval t xs (branch t (xs.length+1) b i)

def signature (t : Table) (xs : List Bool) (roots : List Nat) : Nat :=
  roots.foldr (fun i tail => eval t xs i + 2 * tail) 0

/-- One pair of residual IDs, two successor rows and the possible outputs
as a bit set. No concrete title stores are listed. -/
structure Row where
  title : Nat
  guards : Nat
  low : Nat
  high : Nat
  mask : Nat

structure Diagram where
  width : Nat
  size : Nat
  nodes : Table
  groups : Nat
  residual : Table
  roots : Nat → List Nat
  count : Nat
  rows : Nat → Row

namespace Diagram
variable (d : Diagram)

def nodeOk (i : Nat) : Bool :=
  ordered d.nodes d.size d.width i && (((d.nodes i).level == 0) == (i < 2 : Bool))

def groupOk (i : Nat) : Bool :=
  let u := d.residual i
  let rs := d.roots i
  ordered d.residual d.groups d.width i &&
    rs.all (fun r => r < d.size && (d.nodes r).level ≤ u.level) &&
    (u.level == 0 ||
     (d.roots u.low == rs.map (branch d.nodes u.level false) &&
      d.roots u.high == rs.map (branch d.nodes u.level true)))

def level (a g : Nat) := max (d.nodes a).level (d.residual g).level

def link (a g j : Nat) : Bool :=
  let child := d.rows j
  if a == 0 then child.mask == 0
  else j < d.count && child.title == a && child.guards == g

def rowOk (j : Nat) : Bool :=
  let r := d.rows j
  let a := r.title
  let g := r.guards
  let n := d.level a g
  let edge := fun b k => d.link (branch d.nodes n b a) (branch d.residual n b g) k
  a < d.size && g < d.groups &&
    (if a == 0 then r.mask == 0
     else if n == 0 then r.mask == 2 ^ signature d.nodes [] (d.roots g)
     else edge false r.low && edge true r.high &&
       r.mask == ((d.rows r.low).mask ||| (d.rows r.high).mask))

structure Valid : Prop where
  terminals : 2 ≤ d.size
  nodes : ∀ i, i < d.size → d.nodeOk i = true
  groups : ∀ i, i < d.groups → d.groupOk i = true
  rows : ∀ i, i < d.count → d.rowOk i = true

def feasible (a g n v : Nat) : Prop :=
  ∃ xs : List Bool, xs.length = n ∧ eval d.nodes xs a = 1 ∧
    signature d.nodes xs (d.roots g) = v

private theorem branch_skip {t : Table} {n i : Nat} (lt : (t i).level < n) (b : Bool) :
    branch t n b i = i := by
  simp [branch, Nat.ne_of_lt lt]

private theorem branch_level {t : Table} {n i size width : Nat}
    (ok : ordered t size width i = true) (le : (t i).level ≤ n+1) (b : Bool) :
    (t (branch t (n+1) b i)).level ≤ n := by
  by_cases e : (t i).level = n+1
  · simp [ordered,e] at ok
    cases b <;> simp [branch,e] <;> omega
  rw [branch_skip (by omega)]
  omega

private theorem terminal_zero (ok : d.Valid) (xs : List Bool) : eval d.nodes xs 0 = 0 := by
  have h := ok.nodes 0 (by have := ok.terminals; omega)
  simp [nodeOk] at h
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [eval,branch,h.2,ih]

private theorem vector_step (ok : d.Valid) {g : Nat} (hg : g < d.groups)
    (xs : List Bool) (b : Bool) (le : (d.residual g).level ≤ xs.length + 1) :
    signature d.nodes (b :: xs) (d.roots g) =
    signature d.nodes xs (d.roots (branch d.residual (xs.length+1) b g)) := by
  have h := ok.groups g hg
  simp only [groupOk,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  suffices d.roots (branch d.residual (xs.length+1) b g) =
      (d.roots g).map (branch d.nodes (xs.length+1) b) by
    rw [this]
    simp [signature, List.foldr_map, eval, Function.comp_def]
  by_cases eq : (d.residual g).level = xs.length+1
  · have sides := h.2.resolve_left (by omega)
    cases b <;> simp [branch,eq] at sides ⊢
    · exact sides.1
    · exact sides.2
  rw [branch_skip (by omega)]
  symm
  conv => rhs; rw [← List.map_id (d.roots g)]
  apply List.map_congr_left
  intro i hi
  have bound := (List.all_eq_true.mp h.1.2 i hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bound
  exact branch_skip (by omega) b

private theorem feasible_step (ok : d.Valid) {a g n v : Nat} (hg : g < d.groups)
    (le : (d.residual g).level ≤ n+1) :
    d.feasible a g (n+1) v ↔ ∃ b : Bool,
      d.feasible (branch d.nodes (n+1) b a) (branch d.residual (n+1) b g) n v := by
  constructor
  · rintro ⟨_|⟨b,xs⟩,len,ev,sig⟩
    · contradiction
    simp only [List.length_cons,Nat.succ.injEq] at len
    subst n
    exact ⟨b,xs,rfl,ev,(d.vector_step ok hg xs b le).symm.trans sig⟩
  · rintro ⟨b,xs,rfl,ev,sig⟩
    exact ⟨b::xs,rfl,ev,(d.vector_step ok hg xs b le).trans sig⟩

private theorem zero_empty (ok : d.Valid) (g n v : Nat) : ¬d.feasible 0 g n v := by
  rintro ⟨xs,_,h,_⟩
  rw [d.terminal_zero ok] at h
  contradiction

private theorem at_level (ok : d.Valid) (n v j : Nat) (hj : j < d.count)
    (le : d.level (d.rows j).title (d.rows j).guards ≤ n) :
    (d.rows j).mask.testBit v = true ↔
      d.feasible (d.rows j).title (d.rows j).guards n v := by
  induction n generalizing j with
  | zero =>
    have h := ok.rows j hj
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at h
    have ht := ok.nodes _ h.1.1
    have lv := Nat.max_le.mp le
    have l0 : d.level (d.rows j).title (d.rows j).guards = 0 := by omega
    have z : (d.nodes (d.rows j).title).level = 0 := by omega
    simp [nodeOk,z] at ht
    by_cases e : (d.rows j).title = 0
    · simp [e] at h
      simp [h.2,e,d.zero_empty ok]
    · have one : (d.rows j).title = 1 := by omega
      simp [e,l0] at h
      simp [h.2,Nat.testBit_two_pow,feasible,eval,one]
  | succ n ih =>
    have h := ok.rows j hj
    simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at h
    have lv := Nat.max_le.mp le
    rw [d.feasible_step ok h.1.2 lv.2]
    by_cases skip : d.level (d.rows j).title (d.rows j).guards ≤ n
    · have bounds := Nat.max_le.mp skip
      simp only [branch_skip (Nat.lt_succ_of_le bounds.1),branch_skip (Nat.lt_succ_of_le bounds.2)]
      simp [ih j hj skip]
    by_cases e : (d.rows j).title = 0
    · simp [e] at h
      have term := ok.nodes 0 (by have := ok.terminals; omega)
      simp [nodeOk] at term
      simp [h.2,e,branch,term.2,d.zero_empty ok]
    have eq : d.level (d.rows j).title (d.rows j).guards = n+1 := by omega
    have node := ok.nodes _ h.1.1
    have group := ok.groups _ h.1.2
    simp only [nodeOk,groupOk,Bool.and_eq_true] at node group
    have child (b : Bool) (k : Nat)
        (lk : d.link (branch d.nodes (n+1) b (d.rows j).title)
          (branch d.residual (n+1) b (d.rows j).guards) k = true) :
        (d.rows k).mask.testBit v = true ↔
          d.feasible (branch d.nodes (n+1) b (d.rows j).title)
            (branch d.residual (n+1) b (d.rows j).guards) n v := by
      unfold link at lk
      split at lk
      · rename_i dead
        simp [eq_of_beq dead,eq_of_beq lk,d.zero_empty ok]
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at lk
      have bound := Nat.max_le.mpr
        (And.intro (branch_level node.1 lv.1 b) (branch_level group.1.1 lv.2 b))
      rw [← lk.1.2,← lk.2]
      apply ih k lk.1.1
      rw [lk.1.2,lk.2]
      exact bound
    have row := h.2
    simp [eq,e] at row
    rw [row.2,Nat.testBit_or,Bool.or_eq_true,child false _ row.1.1,child true _ row.1.2]
    simp

theorem joint_eval_iff (ok : d.Valid) {j : Nat} (hj : j < d.count) (v : Nat) :
    (d.rows j).mask.testBit v = true ↔
      d.feasible (d.rows j).title (d.rows j).guards d.width v := by
  have h := ok.rows j hj
  simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at h
  have a := ok.nodes _ h.1.1
  have b := ok.groups _ h.1.2
  simp only [nodeOk,groupOk,ordered,Bool.and_eq_true,decide_eq_true_eq] at a b
  exact d.at_level ok _ _ j hj (Nat.max_le.mpr ⟨a.1.1,b.1.1.1⟩)

end Diagram
end Clannad.TitleGuards
