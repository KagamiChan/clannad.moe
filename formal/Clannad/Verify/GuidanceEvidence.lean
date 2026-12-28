import Clannad.Verify.Badges

namespace Clannad.Verify
namespace RouteGuidance

private abbrev Positions := Std.HashMap String (Array Nat)

/-- Only an enter resets the sequence. Keep simultaneous cards at one
position, including observations before the first enter. -/
private def runs (db : Corpus) : Array (Nat × Positions) := Id.run do
  let mut out := #[]
  for h : i in [:db.observations.size] do
    let mut cards : Positions := {}
    let rows := db.observations[i]
    for k : j in [:rows.size] do
      match rows[j] with
      | .enter _ =>
        if !cards.isEmpty then out := out.push (i,cards)
        cards := {}
      | .cards _ ids _ =>
        for id in ids do cards := cards.alter id fun xs => some ((xs.getD #[]).push j)
      | _ => pure ()
    if !cards.isEmpty then out := out.push (i,cards)
  return out

structure Evidence where
  p : Program
  graph : Solver.Graph
  c : Catalog
  db : Corpus
  certify : Bool := true
  private positions : Thunk (Array (Nat × Positions)) := Thunk.mk fun _ => runs db

abbrev Check := Except (String × String)

variable {α : Type}

def invalid (msg : String) : Check α := throw ("ERROR", msg)

def gap (msg : String) : Check α := throw ("EVIDENCE_GAP", msg)

def one (xs : Array α) (label : String) : Check α := do
  let #[x] := xs | invalid s!"expected one {label}, found {xs.size}"
  return x

def resolve (c : Catalog) (r : Guide.Ref) : Check Guide.Node := do
  if let .error e := checkRefSection c r then invalid e
  let some n := c.nodes[r.nodeId]? | invalid s!"missing card {r.nodeId}"
  return n

def adjacent (c : Catalog) (n : Guide.Node) (incoming := false) : Array Guide.Node := Id.run do
  let some ch := c.sectionsByNode[n.id]?.bind (c.chapters[·]?) | return #[]
  return ch.edges.filterMap fun e =>
    if incoming then if e.to == n.id then c.nodes[e.fromId]? else none
    else if e.fromId == n.id then c.nodes[e.to]? else none

def parent (c : Catalog) (n : Guide.Node) :=
  one (adjacent c n true) s!"parent of {n.id}"

def child (c : Catalog) (n : Guide.Node) :=
  one (adjacent c n) s!"successor of {n.id}"

def sibling (c : Catalog) (n : Guide.Node) : Check Guide.Node := do
  one ((adjacent c (← parent c n)).filter (·.id != n.id)) s!"alternative to {n.id}"

/-- Each positive witness must reach a destination in the same run as
the ordered choices. For a necessary path, report any concrete bypass
separately from a failure to exclude one in the abstract VM. -/
def witness (ev : Evidence) (steps targets : Array String) (absent : Array String := #[])
    (necessary := false) : Check Unit := Id.run do
  let mut found := false
  for (i,cards) in ev.positions.get do
    unless targets.any cards.contains do continue
    -- Greedy earliest matches leave every possible later target available.
    -- A blocker takes effect on its own row, a choice only on the next.
    let next := steps.foldlM (m := Option) (fun first id =>
      ((cards[id]?.getD #[]).find? (· >= first)).map (· + 1)) 0
    for target in targets do
      for j in cards[target]?.getD #[] do
        if absent.any (fun id => (cards[id]?.bind (·[0]?)).any (· <= j)) then break
        if next.any (· <= j) then
          if !necessary then return .ok ()
          found := true
        else if necessary then return invalid s!"trace {i} reached {targets} without {steps}"
  return if found then .ok () else gap s!"no single run witnessed {steps} reaching {targets} without {absent}"

/-- Projection hints only. Untracked VM tests explore both arms, so a
coarser projection may lose precision but cannot prove a new prerequisite. -/
private def slices : Array (List Nat) :=
  #[[635], [130,404], [1,404,405], [1,2,3,6,9,11,20],
    [3,9,11,20,128,130], [1,2,11,215,216,217,218,219]]

def required (ev : Evidence) (steps : Array String) (target : Guide.Node)
    (unlessPicked : Option String := none) (registers : Array (List Nat) := slices) : Check Unit := do
  witness ev steps #[target.id] unlessPicked.toArray true
  unless ev.certify do return
  let goals := (ev.c.goals[target.id]?.getD #[]).map fun o => ev.graph.vertex o.cursor
  unless EventNecessity.requiresSequence ev.p ev.graph ev.c steps goals false registers unlessPicked do
    gap s!"could not rule out a path to {target.id} bypassing {steps}"

/-- Only advance automatically. An intervening input or a return to the
title cannot be silently consumed on the way to a claimed transfer. -/
def advanceTo (ev : Evidence) (s : State) (atGoal : State → Bool) (label : String) :
    Check State := do
  let mut state := s
  for _ in [:ev.graph.nodes.size] do
    if atGoal state then return state
    let some next := transition ev.p state .advance | invalid s!"stopped before {label}"
    state := next
  gap s!"automatic replay budget exhausted before {label}"

def answer (c : Catalog) (n : Guide.Node) (s : State) (mem : Choices) : Check Action := do
  let actions := (sitesFor c n.id).filterMap fun site => do
    let some (.choose i) := site.site.action | none
    guard (site.matches s (.choose i) mem)
    return Action.choose i
  one actions s!"physical answer for {n.id}"

/-- Identify the effect by its Steam instruction, independently of the guide label. -/
def pos (ev : Evidence) (scene line : Nat) : Check Cursor :=
  (atLine ev.p scene line).mapError fun msg => ("ERROR", msg)

def atSite (ev : Evidence) (n : Guide.Node) (scene line : Nat)
    (choice : Option Nat := none) : Check Unit := do
  let site ← pos ev scene line
  unless (ev.c.goals[n.id]?.getD #[]).any (fun o =>
      o.cursor == site && choice.all (fun i => o.action == some (.choose i))) do
    invalid s!"{n.id} does not match the script effect at {scene}:{line} {choice}"

def role (ev : Evidence) (kind : String) (scene line : Nat) (choice : Option Nat := none) :
    Check Guide.Node := do
  let site ← pos ev scene line
  let label := choice.map (fun i => s!"choice {i}") |>.getD kind
  let nodes := ev.c.nodes.fold (fun acc id n =>
    if n.kind == kind && (ev.c.goals[id]?.getD #[]).any (fun o =>
        o.cursor == site && choice.all (fun i => o.action == some (.choose i))) then acc.push n else acc) #[]
  one nodes s!"{label} at {scene}:{line}"

def earlier (c : Catalog) (n : Guide.Node) : Check Guide.Node := do
  let some r := n.choiceRef <|> n.conditionRef | invalid s!"missing earlier choice at {n.id}"
  resolve c r

def branch (c : Catalog) (n : Guide.Node) (yes : Bool) : Check Guide.Node := do
  let active := if n.conditionMatch == some .inverted then !yes else yes
  one ((adjacent c n).filter fun arm =>
    (arm.scriptPoints.getD #[]).any (·.branch == some active)) s!"branch {yes} at {n.id}"

def reach (ev : Evidence) (s : State) (n : Guide.Node) : Check State := do
  let sites := ev.c.goals[n.id]?.getD #[]
  advanceTo ev s (fun t => sites.any fun o => t.cursor == some o.cursor) n.id

def states (ev : Evidence) (scene line : Nat) : Check (Array Checkpoint) := do
  let checkpoints := ev.db.pool[← pos ev scene line]?.getD #[]
  if checkpoints.isEmpty then gap s!"no replay at {scene}:{line}"
  return checkpoints

def flag (s : State) (k : Nat) : Bool := s.regs.read ⟨.f,k⟩ == 1

def choose (ev : Evidence) (cp : Checkpoint) (n : Guide.Node) : Check State := do
  let s := cp.path.state
  let a ← answer ev.c n s cp.memory
  let some next := transition ev.p s a | invalid s!"invalid guide choice at {n.id}"
  return next

def picked (c : Catalog) (cp : Checkpoint) (n : Guide.Node) : Bool :=
  cp.memory.current.any fun (s,i) =>
    (c.goals[n.id]?.getD #[]).any fun o => s.cursor == some o.cursor && o.action == some (.choose i)

/-- Delay each check until its row is requested. Only gap refresh narrows
the selection. The initial and final reports evaluate every scoped row. -/
def pushReport (rows : Array Finding) (wanted : String → Bool) (id : String)
    (check : Unit → Check String) : Array Finding :=
  if !wanted id then rows else rows.push <| match check () with
  | .ok message => finding "routeGuidance" id "PASS" message none
  | .error (status, message) => finding "routeGuidance" id status message none

end RouteGuidance
end Clannad.Verify
