import Steam.Reduction

/-! Classify a loss relative to each occurrence of a menu before combining
histories. Chapter exits are leaves even when a later chapter can be started. -/
namespace Steam.Opportunities
open Lean Reduction

inductive Reaches (rows : Rows) (goal : String → Bool) : Nat → Prop where
  | done {i} (bound : i < rows.size) (leaf : rows[i].children.isEmpty = true)
      (hit : goal rows[i].site = true) : Reaches rows goal i
  | step {i j} (bound : i < rows.size) (valid : j < rows[i].children.size)
      (next : Reaches rows goal rows[i].children[j]) : Reaches rows goal i

/-- Zero labels are closed under all answers. A positive label must lead
to a target or admit a strictly decreasing positive continuation. -/
def certified (rows : Rows) (goal : String → Bool) (rank : Nat → Nat) : Bool :=
  (List.finRange rows.size).all fun i =>
    let row := rows[i]
    if row.children.isEmpty then (rank i > 0) == goal row.site
    else if rank i = 0 then row.children.all fun j => rank j == 0
    else row.children.any fun j => j < rows.size && 0 < rank j && rank j < rank i

theorem certified_iff {rows : Rows} {goal : String → Bool} {rank : Nat → Nat}
    (ok : certified rows goal rank = true) {i : Nat} (b : i < rows.size) :
    0 < rank i ↔ Reaches rows goal i := by
  have atRow (u : Nat) (h : u < rows.size) :=
    List.all_eq_true.mp ok ⟨u,h⟩ (List.mem_iff_getElem.mpr ⟨u, by simpa using h, by simp [Fin.ext_iff]⟩)
  constructor
  · intro positive
    generalize eq : rank i = n
    induction n using Nat.strongRecOn generalizing i with
    | ind n ih =>
      have row := atRow i b
      by_cases leaf : rows[i].children.isEmpty = true
      · apply Reaches.done b leaf
        simpa [leaf,positive] using row
      simp [leaf, Nat.ne_of_gt positive, Array.any_eq_true] at row
      obtain ⟨j,valid,⟨bound,pos⟩,lt⟩ := row
      exact .step b valid (ih _ (eq ▸ lt) bound pos rfl)
  · intro reached
    clear b
    induction reached with
    | done bound leaf hit =>
      simpa [leaf,hit] using atRow _ bound
    | @step u j bound valid next ih =>
      have row := atRow _ bound
      by_cases zero : rank u = 0
      · have nonempty : rows[u].children.isEmpty = false := by
          simp [Array.isEmpty, Nat.ne_of_gt (Nat.zero_lt_of_lt valid)]
        simp [nonempty,zero,Array.all_eq_true] at row
        exact False.elim ((Nat.ne_of_gt ih) (row j valid))
      · exact Nat.pos_of_ne_zero zero

private def labels (parents : Array (List Nat)) (seeds : List Nat) : Array Nat := Id.run do
  let mut d := Array.mkArray parents.size 0
  let mut todo := #[]
  for i in seeds do
    d := d.set! i 1
    todo := todo.push i
  let mut head := 0
  while head < todo.size do
    let child := todo[head]!
    head := head + 1
    let next := d[child]! + 1
    for i in parents[child]! do
      if d[i]! == 0 then
        d := d.set! i next
        todo := todo.push i
  return d

/-- Every occurrence used for aggregation must belong to at least one
checked chapter history. The caller validates the root names against the VM. -/
def verifyRoots (rows : Rows) (roots : Json) : Except String Unit := do
  let mut todo ← ((← roots.getObj?).fold (fun a _ v => v :: a) []).mapM Json.getNat?
  let mut seen := Array.mkArray rows.size false
  while !todo.isEmpty do
    let i :: rest := todo | break
    todo := rest
    let some row := rows[i]? | throw s!"Unknown opportunity row {i}"
    if seen[i]! then continue
    seen := seen.set! i true
    for child in row.children do todo := child :: todo
  unless seen.all id do throw "Unreachable opportunity row"

private def expected (rows : Rows) (events graph : Json) : Except String Json := do
  let routes : List String ← fromJson? (← events.getObjVal? "routes")
  let nodes ← graph.getObjVal? "nodes"
  let mut parents := Array.mkArray rows.size ([] : List Nat)
  let mut menus : Std.HashMap String (List Nat) := {}
  let mut sections : Std.HashMap String String := {}
  for h : i in [:rows.size] do
    let row := rows[i]
    if row.children.isEmpty then
      let node ← nodes.getObjVal? row.site
      let _ ← node.getObjVal? "marker"
      sections := sections.insert row.site (← (← node.getObjVal? "section").getStr?)
    else
      menus := menus.insert row.site (i :: menus.getD row.site [])
      for child in row.children do
        unless child < rows.size do throw s!"Unknown successor at {row.site}"
        parents := parents.modify child (i :: ·)
  let mut tables := #[]
  for route in routes.mergeSort do
    let goal := fun site => sections[site]? == some route
    let seeds := (List.range rows.size).filter fun i => goal rows[i]!.site
    let d := labels parents seeds
    unless certified rows goal (fun i => d[i]?.getD 0) do throw s!"Invalid reachability for {route}"
    tables := tables.push (route,d)
  let mut out := []
  for (site,occurrences) in menus do
    let width := rows[occurrences.head!]!.children.size
    unless occurrences.all (fun i => rows[i]!.children.size == width) do throw s!"Inconsistent arity at {site}"
    let mut effects := #[]
    let mut affected := false
    for j in [:width] do
      let mut lose := #[]
      let mut risk := #[]
      for (route,d) in tables do
        let keeps := fun i => d[rows[i]!.children[j]!]! != 0
        if occurrences.any (fun i => d[i]! != 0 && !keeps i) then
          affected := true
          if occurrences.any keeps then risk := risk.push route
          else lose := lose.push route
      effects := effects.push (Json.mkObj [("lose",toJson lose),("risk",toJson risk)])
    if affected then out := (site,Json.arr effects) :: out
  return Json.mkObj out

def verify (rows : Rows) (events graph advice : Json) : Except String Unit := do
  unless (← expected rows events graph) == advice do throw "Route opportunity mismatch"

end Steam.Opportunities
