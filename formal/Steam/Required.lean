import Lean.Data.Json

/-! A requirement is relative to one entry and one exit in a reduced choice graph.
A closed set of vertices, containing the start but excluding the goal, certifies
that deleting a particular answer disconnects the two. -/
namespace Steam.Required

structure Row where
  site : String
  children : Array Nat
  deriving Inhabited, Lean.FromJson

abbrev Pick := String × Nat

inductive Avoids (rows : Array Row) (goal : String) (pick : Pick) : Nat → Prop where
  | done {i} (bound : i < rows.size) (hit : rows[i].site = goal)
      (leaf : rows[i].children.size = 0) : Avoids rows goal pick i
  | step {i j} (bound : i < rows.size) (option : j < rows[i].children.size)
      (other : (rows[i].site, j) ≠ pick)
      (rest : Avoids rows goal pick rows[i].children[j]) : Avoids rows goal pick i

private def explore (rows : Array Row) (start : Nat) (pick : Option Pick) : Array Bool := Id.run do
  let mut seen := mkArray rows.size false
  let mut todo := [start]
  while !todo.isEmpty do
    let i :: more := todo | break
    todo := more
    if seen[i]? != some false then continue
    seen := seen.set! i true
    let row := rows[i]!
    for h : j in [:row.children.size] do
      unless some (row.site, j) == pick do todo := row.children[j] :: todo
  return seen

private def allLt (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat := 0) : Bool :=
  if h : i < n then
    if p i h then allLt n p (i + 1) else false
  else true
termination_by n - i

private theorem allLt_true {n : Nat} {p : (i : Nat) → i < n → Bool} {k : Nat}
    (ok : allLt n p k = true) : ∀ i (h : i < n), k ≤ i → p i h = true := by
  intro i h hk
  unfold allLt at ok
  split at ok
  · rename_i hk'
    split at ok
    · rename_i hp
      by_cases heq : i = k
      · subst heq; exact hp
      · exact allLt_true ok i h (by omega)
    · contradiction
  · omega
termination_by n - k

private def anyLt (n : Nat) (p : (i : Nat) → i < n → Bool) (i : Nat := 0) : Bool :=
  if h : i < n then
    if p i h then true else anyLt n p (i + 1)
  else false
termination_by n - i

private def closed (rows : Array Row) (goal : String) (pick : Pick) (seen : Array Bool) : Bool :=
  allLt rows.size fun i h =>
    seen[i]? != some true ||
    ((rows[i]'h).site != goal && allLt (rows[i]'h).children.size fun j hj =>
      ((rows[i]'h).site, j) == pick || seen[(rows[i]'h).children[j]'hj]? == some true)

def disconnects (rows : Array Row) (start : Nat) (goal : String) (pick : Pick) : Bool :=
  let seen := explore rows start (some pick)
  seen[start]? == some true && closed rows goal pick seen

theorem disconnects_sound {rows start goal pick}
    (ok : disconnects rows start goal pick = true) :
    ¬ Avoids rows goal pick start := by
  unfold disconnects at ok
  generalize explore rows start (some pick) = seen at ok
  obtain ⟨hstart, hclosed⟩ := Bool.and_eq_true _ _ |>.mp ok
  replace hstart : seen[start]? = some true := beq_iff_eq.mp hstart
  clear ok
  intro path
  induction path with
  | done bound hit _ =>
    have row := allLt_true hclosed _ bound (Nat.zero_le _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at row
    exact (row.resolve_left (fun h => h hstart)).1 hit
  | step bound option other _ ih =>
    have row := allLt_true hclosed _ bound (Nat.zero_le _)
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne] at row
    have edges := (row.resolve_left (fun h => h hstart)).2
    have edge := allLt_true edges _ option (Nat.zero_le _)
    simp only [Bool.or_eq_true, beq_iff_eq] at edge
    exact ih (edge.resolve_left other)

def check (rows : Array Row) (start : Nat) (goal : String) (pick : Pick) : Bool :=
  let reachable := explore rows start none
  anyLt rows.size (fun i h => (rows[i]'h).site == goal && reachable[i]? == some true) &&
    disconnects rows start goal pick

theorem check_sound {rows start goal pick} (ok : check rows start goal pick = true) :
    ¬ Avoids rows goal pick start :=
  disconnects_sound (Bool.and_eq_true _ _ |>.mp ok).2

/-- Search for a concrete counterexample to necessity, allowing later picks
and even the sequence of visited menus to change. -/
private def detour (rows : Array Row) (start : Nat) (goal : String) (pick : Pick) :
    Option (List Nat) := Id.run do
  let mut visited := mkArray rows.size false
  let mut todo := [(start, ([] : List Nat))]
  while !todo.isEmpty do
    let (i, path) :: rest := todo | break
    todo := rest
    if visited[i]? != some false then continue
    visited := visited.set! i true
    let row := rows[i]!
    if row.site == goal && row.children.isEmpty then return some path.reverse
    for h : j in [:row.children.size] do
      unless (row.site, j) == pick do
        todo := (row.children[j], j :: path) :: todo
  return none

private def replay (rows : Array Row) (goal : String) (pick : Pick) (i : Nat) :
    List Nat → Bool
  | [] => if h : i < rows.size then rows[i].site == goal && rows[i].children.isEmpty else false
  | j :: tail =>
    if h : i < rows.size then
      if opt : j < rows[i].children.size then
        (rows[i].site, j) != pick && replay rows goal pick rows[i].children[j] tail
      else false
    else false

def optional (rows : Array Row) (start : Nat) (goal : String) (pick : Pick) :=
  (detour rows start goal pick).any (replay rows goal pick start)

theorem optional_sound {rows start goal pick} (ok : optional rows start goal pick = true) :
    Avoids rows goal pick start := by
  unfold optional at ok
  generalize detour rows start goal pick = route at ok
  cases route with
  | none => contradiction
  | some path =>
    have pass : replay rows goal pick start path = true := ok
    clear ok
    induction path generalizing start with
    | nil =>
      rw [replay] at pass
      split at pass
      · have pair := (Bool.and_eq_true _ _ |>.mp pass)
        exact .done (by assumption) (eq_of_beq pair.1) (by simpa [Array.isEmpty] using pair.2)
      · contradiction
    | cons j tail ih =>
      rw [replay] at pass
      split at pass <;> try contradiction
      split at pass <;> try contradiction
      rename_i h o
      have pair := Bool.and_eq_true _ _ |>.mp pass
      exact .step h o (bne_iff_ne.mp pair.1) (ih pair.2)

def terminals (rows : Array Row) (root : Nat) : List String := Id.run do
  let seen := explore rows root none
  let mut out : Array String := #[]
  for h : i in [:rows.size] do
    if seen[i]? == some true && rows[i].children.isEmpty then
      out := out.push rows[i].site
  return out.toList
end Steam.Required
