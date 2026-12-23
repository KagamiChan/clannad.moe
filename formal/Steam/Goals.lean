import Steam.Reduction

namespace Steam
open Lean

def checkExamples (paths : Array Json) (start : Nat) (examples : Array Json) :=
  !examples.isEmpty && paths.extract start (start + examples.size) == examples

/-- One step spends exactly one answer. Forced transitions spend none. -/
def follows (rows : Reduction.Rows) (goal : String) (i : Nat) : List Required.Pick → Bool
  | [] => rows[i]?.any fun r => r.site == goal && r.children.isEmpty
  | (site,j) :: rest =>
    if h : i < rows.size then
      if b : j < rows[i].children.size then
        rows[i].site == site && follows rows goal rows[i].children[j] rest
      else false
    else false

/-- Propose distances by breadth-first search. Unvisited rows can use the
candidate length since we only need to exclude strictly shorter paths. -/
private def distances (rows : Reduction.Rows) (root limit : Nat) : Array Nat := Id.run do
  let mut dist := Array.mkArray rows.size limit
  if root >= rows.size then return dist
  dist := dist.set! root 0
  let mut queue := #[root]
  let mut head := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    let next := dist[i]! + 1
    if next >= limit then continue
    for child in rows[i]!.children do
      if dist[child]? == some limit then
        dist := dist.set! child next
        queue := queue.push child
  return dist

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

/-- Each edge increases the label by at most one. Check every occurrence
of the target, even when histories or scores split it into multiple rows. -/
private def lowerBound (rows : Reduction.Rows) (goal : String) (n : Nat) (d : Nat → Nat) : Bool :=
  allLt rows.size fun i h =>
    let r := rows[i]'h
    (r.site != goal || !r.children.isEmpty || n ≤ d i) &&
      r.children.all fun child => d child ≤ d i + 1

private theorem lowerBound_sound {rows goal n d i path}
    (bound : lowerBound rows goal n d = true) (ok : follows rows goal i path = true) :
    n ≤ d i + path.length := by
  have atRow (u : Nat) (h : u < rows.size) :=
    allLt_true bound u h (Nat.zero_le u)
  induction path generalizing i with
  | nil =>
    by_cases h : i < rows.size
    · simp [follows,h] at ok
      have row := atRow i h
      simp [ok.1,ok.2] at row
      simpa using row.1
    · simp [follows, Array.getElem?_eq_none (Nat.le_of_not_lt h)] at ok
  | cons pick tail ih =>
    obtain ⟨site,j⟩ := pick
    rw [follows] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i h b
    have rest := ih (Bool.and_eq_true_iff.mp ok).2
    have edges := (Bool.and_eq_true_iff.mp (atRow i h)).2
    have step := Array.all_eq_true.mp edges j b
    simp at step
    simp only [List.length_cons]
    omega

private def shortest (rows : Reduction.Rows) (root : Nat) (goal : String) (n : Nat) :=
  let dist := distances rows root n
  let d := fun i : Nat => dist[i]?.getD n
  d root == 0 && lowerBound rows goal n d

def checkTargets (rows : Reduction.Rows) (root : Nat) (targets : List String) : Bool :=
  let exits := Required.terminals rows root
  exits.all targets.contains && targets.all exits.contains

/-- The required list must be exactly the ordered mandatory subsequence.
Each omitted pick needs a checked path to the same terminal without it. -/
def checkPlan (rows : Reduction.Rows) (root : Nat) (goal : String)
    (witness picks : Array Required.Pick) : Bool :=
  follows rows goal root witness.toList && shortest rows root goal witness.size &&
    witness.filter picks.contains == picks &&
    witness.all fun pick =>
      if picks.contains pick then Required.disconnects rows root goal pick
      else Required.optional rows root goal pick

theorem checkPlan_shortest {rows root goal witness picks}
    (ok : checkPlan rows root goal witness picks = true) :
    follows rows goal root witness.toList = true ∧
    ∀ other, follows rows goal root other = true → witness.size ≤ other.length := by
  simp only [checkPlan, shortest, Bool.and_eq_true, beq_iff_eq] at ok
  refine ⟨ok.1.1.1, fun other pass => ?_⟩
  have result := lowerBound_sound ok.1.1.2.2 pass
  simpa [ok.1.1.2.1] using result

/-- Check the published requirements for every chapter and starting history. -/
def verifyGoals (p : Compiled) (entries : List (String × Nat))
    (validate : Reduction.Rows → String → Nat → Nat → Nat → Bool)
    (bundle goals : Json) : Except String (Nat × Nat) := do
  let rows : Array Required.Row ← fromJson? (← bundle.getObjVal? "rows")
  let roots ← bundle.getObjVal? "roots"
  let mut mandatory := 0
  let mut optional := 0
  unless (← goals.getObj?).size == entries.length && (← roots.getObj?).size == entries.length do
    throw "Chapter count mismatch"
  for (scene, history) in entries do
    let name := s!"{scene}/{history}"
    let targets ← goals.getObjVal? name
    let some entry := p.scenes.findIdx? (· == scene) | throw s!"Unknown chapter {scene}"
    let root ← (← roots.getObjVal? name).getNat?
    unless validate rows scene entry root history do throw s!"VM reduction failed at {name}"
    let plans := (← targets.getObj?).fold (fun a k v => (k,v) :: a) []
    unless checkTargets rows root (plans.map Prod.fst) do throw s!"Wrong terminal inventory at {name}"
    for (goal, plan) in plans do
      let witness ← fromJson? (← plan.getObjVal? "witness")
      let picks ← fromJson? (← plan.getObjVal? "required")
      unless checkPlan rows root goal witness picks do
        throw s!"Invalid plan or answer classification at {name} to {goal}"
      mandatory := mandatory + picks.size
      optional := optional + (witness.size - picks.size)
  return (mandatory, optional)

private structure ChapterTasks where
  name : String
  valid : Task (Except IO.Error Bool)
  targets : Task (Except IO.Error Bool)
  plans : Array (String × Task (Except IO.Error Bool) × Nat × Nat)

/-- Parallel variant of `verifyGoals` using `IO.asTask` across chapters and goal plans,
preserving deterministic `(mandatory, optional)` totals and error reporting. -/
def verifyGoalsPar (p : Compiled) (entries : List (String × Nat))
    (validate : Reduction.Rows → String → Nat → Nat → Nat → Bool)
    (bundle goals : Json) : IO (Nat × Nat) := do
  let rows : Array Required.Row ← IO.ofExcept (bundle.getObjVal? "rows" >>= fromJson?)
  let roots ← IO.ofExcept (bundle.getObjVal? "roots")
  let goalObj ← IO.ofExcept goals.getObj?
  let rootObj ← IO.ofExcept roots.getObj?
  unless goalObj.size == entries.length && rootObj.size == entries.length do
    throw (IO.userError "Chapter count mismatch")
  let mut chapters : Array ChapterTasks := #[]
  for (scene, history) in entries do
    let name := s!"{scene}/{history}"
    let targets ← IO.ofExcept (goals.getObjVal? name)
    let some entry := p.scenes.findIdx? (· == scene)
      | throw (IO.userError s!"Unknown chapter {scene}")
    let root ← IO.ofExcept (roots.getObjVal? name >>= Json.getNat?)
    let plans := (← IO.ofExcept targets.getObj?).fold (fun a k v => (k,v) :: a) []
    let validTask ← IO.asTask (IO.lazyPure fun _ => validate rows scene entry root history)
    let targetNames := plans.map Prod.fst
    let targetsTask ← IO.asTask (IO.lazyPure fun _ => checkTargets rows root targetNames)
    let mut planTasks : Array (String × Task (Except IO.Error Bool) × Nat × Nat) := #[]
    for (goal, plan) in plans do
      let witness : Array Required.Pick ← IO.ofExcept (plan.getObjVal? "witness" >>= fromJson?)
      let picks : Array Required.Pick ← IO.ofExcept (plan.getObjVal? "required" >>= fromJson?)
      let task ← IO.asTask (IO.lazyPure fun _ => checkPlan rows root goal witness picks)
      planTasks := planTasks.push (goal, task, picks.size, witness.size - picks.size)
    chapters := chapters.push ⟨name, validTask, targetsTask, planTasks⟩
  let mut mandatory := 0
  let mut optional := 0
  for ch in chapters do
    unless (← IO.wait ch.valid >>= IO.ofExcept) do
      throw (IO.userError s!"VM reduction failed at {ch.name}")
    unless (← IO.wait ch.targets >>= IO.ofExcept) do
      throw (IO.userError s!"Wrong terminal inventory at {ch.name}")
    for (goal, task, reqCount, optCount) in ch.plans do
      unless (← IO.wait task >>= IO.ofExcept) do
        throw (IO.userError s!"Invalid plan or answer classification at {ch.name} to {goal}")
      mandatory := mandatory + reqCount
      optional := optional + optCount
  return (mandatory, optional)

end Steam
