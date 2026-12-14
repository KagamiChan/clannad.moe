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

private def closed (rows : Array Row) (goal : String) (pick : Pick) (seen : Array Bool) :=
  (List.finRange rows.size).all fun i =>
    seen[i.val]? != some true ||
    (rows[i].site != goal && (List.finRange rows[i].children.size).all fun j =>
      (rows[i].site, j.val) == pick || seen[rows[i].children[j]]? == some true)

def check (rows : Array Row) (start : Nat) (goal : String) (pick : Pick) :=
  let reachable := explore rows start none
  let seen := explore rows start (some pick)
  (List.finRange rows.size).any (fun i => rows[i].site == goal && reachable[i.val]? == some true) && (
    seen[start]? == some true && closed rows goal pick seen)

theorem check_sound {rows start goal pick} (ok : check rows start goal pick = true) :
    ¬ Avoids rows goal pick start := by
  replace ok := (Bool.and_eq_true _ _ |>.mp ok).2
  simp only [closed, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, beq_iff_eq] at ok
  generalize explore rows start (some pick) = seen at ok
  rintro path
  have mem {n} (i : Fin n) : i ∈ List.finRange n := by
    exact List.mem_iff_getElem.mpr ⟨i.val, by simp, by simp [Fin.ext_iff]⟩
  induction path
  case done bound hit _ => exact ((ok.2 ⟨_, bound⟩ (mem _)).resolve_left (· ok.1)).1 hit
  case step bound option other _ ih =>
    have next := ((ok.2 ⟨_, bound⟩ (mem _)).resolve_left (· ok.1)).2 ⟨_, option⟩ (mem _)
    exact ih ⟨next.resolve_left other, ok.2⟩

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

def terminals (rows : Array Row) (root : Nat) : List String :=
  let seen := explore rows root none
  (List.finRange rows.size).filterMap fun i =>
    if seen[i.val]? == some true && rows[i].children.isEmpty then some rows[i].site else none
end Steam.Required
