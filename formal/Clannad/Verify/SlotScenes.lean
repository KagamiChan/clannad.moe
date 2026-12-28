import Clannad.Verify.Corpus

namespace Clannad.Verify.SlotScenes
open Guide

/-- Static control flow. Both test arms and the continuation of a call are
possible. This does not infer a concrete play history from a slot. -/
def successors (c : Cursor) (op : Op) : List Cursor :=
  let next := { c with pc := c.pc + 1 }
  match op with
  | .call s pc => [⟨s,pc⟩,next]
  | .jump s pc => [⟨s,pc⟩]
  | .go pc => [⟨c.scene,pc⟩]
  | .test _ pc => [⟨c.scene,pc⟩,next]
  | .ret | .returnmenu => []
  | _ => [next]

inductive Reachable (p : Program) : Cursor → Prop where
  | start (e : Entry) : e ∈ p.entries → Reachable p ⟨e.scene,0⟩
  | step {c next : Cursor} {i : Instr} : Reachable p c → p.fetch c = some i →
      next ∈ successors c i.op → Reachable p next

abbrev Site (p : Program) := { c : Cursor // Reachable p c }

structure Flow (p : Program) where
  sites : Std.HashSet Cursor := {}
  witnesses : Std.HashMap Nat (Site p) := {}
  routeWriters : List Nat := []
  transfers : Array (Cursor × Nat × Bool) := #[]
  deriving Inhabited

private def walk (p : Program) : Flow p := Id.run do
  let mut todo : List (Site p) := []
  for h : e in p.entries do
    todo := ⟨⟨e.scene,0⟩,.start e h⟩ :: todo
  let mut f : Flow p := {}
  -- Each fetched instruction is expanded once and queues at most two sites.
  let bound := p.sceneList.foldl (fun n sc => n + 2 * sc.stream.extent) p.entries.size
  for _ in [:bound] do
    let cur :: rest := todo | break
    todo := rest
    let c := cur.val
    if f.sites.contains c then continue
    match h : p.fetch c with
    | none => continue
    | some i =>
      f := { f with sites := f.sites.insert c, witnesses := f.witnesses.insert c.scene cur }
      match i.op with
      | .set ⟨.f,410⟩ (.lit 1) =>
        f := { f with routeWriters := c.scene :: f.routeWriters }
      | .call dst _ | .jump dst _ =>
        f := { f with transfers := f.transfers.push (c,dst,i.op matches .call ..) }
      | _ => pure ()
      for edge : next in successors c i.op do
        todo := ⟨next,.step cur.property h edge⟩ :: todo
  return f

private abbrev Owners := Std.HashMap Nat (List String)

private def add (m : Owners) (s : Nat) (chapter : String) : Owners :=
  let xs := m[s]?.getD []
  if xs.contains chapter then m else m.insert s (chapter :: xs)

/-- Exclude the shared system scripts, bad-end transition, interludes and
engine helpers. A newly introduced story scene must have a binding. -/
private def story (s : Nat) := s != 1 && s != 444 && s != 6900 && s < 9000

private def derive (p : Program) (c : Catalog) (f : Flow p) : Owners := Id.run do
  let mut dates : Owners := {}
  let mut dayStarts : Std.HashMap Nat Nat := {}
  let mut routeStarts : Std.HashMap Nat Nat := {}
  let mut points : Owners := {}
  let mut routes : Owners := {}
  for (_,ch) in c.chapters do
    for n in ch.nodes do
      for pt in n.scriptPoints.getD #[] do
        let .ok s := sceneId pt.scene | continue
        let .ok site := atLine p s pt.line | continue
        unless f.sites.contains site do continue
        if ch.route == "public" then
          points := add points s ch.sectionId
          if n.dateRole == some "entry" then
            dates := add dates s ch.sectionId
            dayStarts := dayStarts.insert s site.pc
        else if n.dateRole == some "entry" || pt.scope.isNone then
          -- A scoped reference can describe another chapter's encounter.
          routes := add routes s ch.sectionId
          if n.dateRole == some "entry" then routeStarts := routeStarts.insert s site.pc
  -- F[410] is set in the route entry and gates its subsequent morning
  -- transfers from the common day scripts, including days without menus.
  let gate := f.routeWriters.flatMap fun s => routes[s]?.getD []
  let mut gated : Std.HashSet Nat := {}
  for (src,dst,_) in f.transfers do
    let prev := {src with pc := src.pc - 1}
    if let some (.test (.bin .eq (.read ⟨.f,410⟩) (.lit 1)) _) := (p.fetch prev).map Instr.op then
      if f.sites.contains prev then
        gated := gated.insert dst
        for route in gate do routes := add routes dst route
  -- Day entry scenes take priority over route cards still in the common
  -- script. A route starting inside a day scene retains both contexts.
  let mut owners := dates
  for (s,rs) in routes do
    if let some start := dayStarts[s]? then
      unless routeStarts[s]?.any (· > start) do continue
    owners := owners.insert s rs
  let anchors := owners
  for _ in [:p.sceneList.length] do
    let mut changed := false
    for (src,dst,_) in f.transfers do
      if !story dst || anchors.contains dst then continue
      for r in owners[src.scene]?.getD [] do
        unless (owners[dst]?.getD []).contains r do
          owners := add owners dst r
          changed := true
    unless changed do break
  -- Retain all public callers of a shared subroutine, and public anchors
  -- inside a route scene (including transitions across a day boundary).
  let primary := owners
  for (src,dst,isCall) in f.transfers do
    if isCall && !gated.contains dst then
      for r in primary[src.scene]?.getD [] do
        if c.chapters[r]?.any (·.route == "public") then owners := add owners dst r
  for (s,days) in points do
    if (owners[s]?.getD []).any (fun r => c.chapters[r]?.any (·.route != "public")) then
      for day in days do owners := add owners s day
  return owners

structure Inventory (p : Program) where
  witnesses : Std.HashMap Nat (Site p)
  candidates : Nat → Array String

/-- Compute the inventory once, independently of the slot declarations. -/
def inventory (p : Program) (c : Catalog) : Inventory p :=
  let f := walk p
  let owners := derive p c f
  let day := fun r => c.chapters[r]?.any (·.route == "public")
  ⟨f.witnesses, fun s => ((owners[s]?.getD []).mergeSort fun a b =>
    if day a == day b then decide (a ≤ b) else day b).toArray⟩

def check {p : Program} (ev : Inventory p) (row : SlotScene) : Bool :=
  let expected := ev.candidates row.scene
  !expected.isEmpty && decide (row.sections = expected) &&
    ev.witnesses[row.scene]?.any (fun w => w.val.scene == row.scene)

theorem check_sound {p : Program} {c : Catalog} {row : SlotScene}
    (ok : check (inventory p c) row = true) :
    row.sections = (inventory p c).candidates row.scene ∧
    ∃ site, Reachable p site ∧ site.scene = row.scene := by
  simp [check, Option.any] at ok
  split at ok <;> simp_all
  exact ⟨_, ‹Site p›.property, ok.2⟩

def findings (p : Program) (c : Catalog) (rows : Array SlotScene) : Array Finding := Id.run do
  let ev := inventory p c
  let mut errors := #[]
  let mut shared := 0
  for sc in p.sceneList do
    unless story sc.id do continue
    let bindings := rows.filter (·.scene == sc.id)
    unless bindings.size == 1 && bindings.all (check ev) do
      errors := errors.push (finding "slotScene" (toString sc.id) "ERROR"
        s!"expected one reachable binding {ev.candidates sc.id}, got {bindings.map (·.sections)}" none)
    if bindings.any (·.sections.size > 1) then shared := shared + 1
  for row in rows do
    unless story row.scene && (p.findScene? row.scene).isSome do
      errors := errors.push (finding "slotScene" (toString row.scene) "ERROR" "not a story scene" none)
  if errors.isEmpty then
    return #[finding "slotScene" "inventory" "PASS" s!"{rows.size} VM scenes, {shared} shared" none]
  return errors

end Clannad.Verify.SlotScenes
