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

private def write (keys : List Nat) (regs : Values) (r : Slot) (v : Option Int) : Values :=
  let i := keys.indexOf r.index
  if r.bank == .f && i < regs.size then regs.set! i v else regs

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

private structure Frame where
  pc : Nat
  stack : List Nat := []
  regs : Values
  matched : Nat := 0
  visited : Bool := false
  deriving BEq, Hashable, Inhabited

/-- Include the continuation of every call, even calls that never return.
A point outside this set is irrelevant only if its whole stack is outside too. -/
private def predecessors (g : Solver.Graph) (goals : Array Nat) : Array Bool := Id.run do
  let mut live := Array.mkArray (g.nodes.size + 1) false
  let mut todo := goals.toList
  while !todo.isEmpty do
    let i :: rest := todo | break
    todo := rest
    if live[i]! then continue
    live := live.set! i true
    todo := g.pred[i]! ++ todo
  return live

private abbrev Step := Array Observation

private def scopeKeys (o : Observation) : List Nat :=
  (o.scope.toList ++ o.branch.toList).flatMap fun (guard, _) =>
    (Solver.readSlots guard).filterMap fun r => if r.bank == .f then some r.index else none

/-- Unknown scope can trigger the obligation but cannot discharge it. -/
private def inScope (keys : List Nat) (s : Frame) (pos : Cursor) (unknown : Bool)
    (o : Observation) : Bool :=
  let holds := fun (guard : Expr × Bool) =>
    match eval (read keys s.regs) guard.1 with
    | some v => (v != 0) == guard.2
    | none => unknown
  o.cursor == pos && o.scope.all holds && o.branch.all holds

/-- Explore a superset of the VM runs that have not yet completed the
declared ordered choices. Unknown tests follow both edges. Calls retain
their actual return stack. Interrupts and returns to the title terminate
the current run. A possible bypass or exhausted search never certifies a role. -/
private def excludes (p : Program) (g : Solver.Graph) (goals : Array Nat)
    (steps : Array Step) (ifVisited : Bool) (keys : List Nat) (bypass : Step) (live : Array Bool) : Bool := Id.run do
  let mut todo : List Frame := p.entries.toList.map fun entry =>
    {pc := g.vertex ⟨entry.scene, 0⟩, regs := Array.mkArray keys.length (some 0)}
  let mut seen : Std.HashSet Frame := {}
  while !todo.isEmpty do
    let s :: rest := todo | break
    todo := rest
    if s.pc >= g.nodes.size then continue
    if !live[s.pc]! && !s.stack.any (live[·]!) then continue
    let (visited, updated) := seen.containsThenInsert s
    seen := updated
    if visited then continue
    if seen.size > 1000000 || (goals.contains s.pc && (!ifVisited || s.visited)) then return false
    let n := g.nodes[s.pc]!
    let next := {s with pc := n.next}
    match n.ins.op with
    | .set r e =>
      todo := {next with regs := write keys s.regs r (eval (read keys s.regs) e)} :: todo
    | .test e _ =>
      let value := eval (read keys s.regs) e
      if value != some 0 then todo := next :: todo
      if value.all (· == 0) then todo := {s with pc := n.dest} :: todo
    | .go _ | .jump .. => todo := {s with pc := n.dest} :: todo
    | .call .. => todo := {s with pc := n.dest, stack := n.next :: s.stack} :: todo
    | .ret =>
      if let pc :: stack := s.stack then todo := {s with pc, stack} :: todo
    | .returnmenu => pure ()
    | .dialog r | .nameCheck r .. =>
      todo := {next with regs := write keys s.regs r none} :: todo
    | .menu r opts =>
      let visited := s.visited || steps[0]!.any (inScope keys s n.pos true)
      for i in [:opts.size] do
        let matchesChoice := fun (o : Observation) =>
          o.action == some (.choose i) && inScope keys s n.pos false o
        -- A bypass must be certain. An unknown scope keeps this path in the search.
        if bypass.any matchesChoice then continue
        let hit := steps[s.matched]!.any matchesChoice
        let matched := if hit then s.matched+1 else s.matched
        if matched < steps.size then
          todo := {next with regs := write keys s.regs r (some i), matched, visited} :: todo
    | .nar _ | .event _ | .syscom _ => todo := next :: todo
  return true

/-- Only unambiguous physical menu observations may discharge a step.
Ignore a target's extra scope tests conservatively when ruling out paths. -/
private def menuStep (c : Catalog) (choice : String) : Option Step := do
  let mut step : Step := #[]
  for site in sitesFor c choice do
    guard (site.site.action matches some (.choose _))
    guard (site.prior.isNone && site.excludedChoices.isEmpty)
    step := step.push site.site
  guard !step.isEmpty
  return step

/-- Rule out reaching any goal without the ordered choices in a single run.
An optional bypass restricts the claim to runs that did not take that answer. -/
def requiresSequence (p : Program) (g : Solver.Graph) (c : Catalog)
    (choices : Array String) (goals : Array Nat) (ifVisited : Bool)
    (registers : Array (List Nat)) (unlessPicked : Option String := none) : Bool := Id.run do
  let some steps := choices.mapM (menuStep c) | return false
  let some bypass := unlessPicked.toArray.mapM (menuStep c) | return false
  if steps.isEmpty || goals.isEmpty || goals.any (· >= g.nodes.size) then return false
  let bypass := bypass.flatMap id
  let scopeSlots := (steps.flatMap id ++ bypass).toList.flatMap scopeKeys
  let live := predecessors g goals
  return registers.any fun slice =>
    excludes p g goals steps ifVisited (1089 :: slice ++ scopeSlots).eraseDups bypass live

def check (p : Program) (g : Solver.Graph) (c : Catalog)
    (choices : Array Guide.GroupChoice) (event : String) (ifVisited : Bool) : Bool :=
  let goals := if event == "schoolTransfer" then
      g.nodes.filterMap fun n => if schoolTransfer p n.pos true then some (g.vertex n.pos) else none
    else (sites p c event).map fun o => g.vertex o.cursor
  requiresSequence p g c (choices.map (·.choiceRef.nodeId)) goals ifVisited (slices event)

end Clannad.Verify.EventNecessity
