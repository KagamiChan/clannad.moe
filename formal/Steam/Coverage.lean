import Steam.Catalog
import Steam.Reduction
import Steam.Replay
import Steam.Required

namespace Steam
open Lean

structure Event where
  trigger : Required.Pick
  prior : List Required.Pick
  excluded : Option Required.Pick
  arm : String
  visit : Option String

def Event.occurs (event : Event) (picks : List Required.Pick) : Bool :=
  let before := picks.takeWhile (· != event.trigger)
  match picks.drop before.length with
  | [] => false
  | _ :: later =>
    event.prior.isSublist before && !event.excluded.any picks.contains &&
    event.visit.all (fun site => later.any (·.1 == site))

/-- A marked scene can rejoin before the next menu. Compare its actual guard
observation on the same run, including histories that skip the earlier menu. -/
def Event.matches (event : Event) (picks : List Required.Pick) (arms : Array String) : Bool :=
  arms.contains event.arm == event.occurs picks

def decodeEvents (content : Json) : Except String (Array (String × Event)) := do
  let events ← (← content.getObjVal? "events").getObj?
  let mut result := #[]
  for (name, e) in events.fold (fun a k v => (k,v) :: a) [] do
    let menu ← (← e.getObjVal? "menu").getStr?
    let pick ← (← e.getObjVal? "pick").getNat?
    let prior : Option (List Required.Pick) ← fromJson? (e.getObjValD "prior")
    let excluded ← fromJson? (e.getObjValD "exclude")
    let arm ← (← e.getObjVal? "guard").getStr?
    let visit ← fromJson? (e.getObjValD "visit")
    result := result.push (name, Event.mk (menu, pick) (prior.getD []) excluded arm visit)
  return result

/-- Search the checked decision graph with ordered event progress. Continue
past the trigger to catch exclusions and visits before the final exit. -/
def Event.reachable (event : Event) (rows : Reduction.Rows) (root : Nat)
    (handoff : Nat → Option Nat) : Bool := Id.run do
  let mut steps := (event.prior ++ [event.trigger]).toArray.map fun (site,j) => (site,some j)
  if let some site := event.visit then steps := steps.push (site,none)
  let mut seen : Std.HashSet (Nat × Nat) := {}
  let mut todo := [(root,0)]
  while !todo.isEmpty do
    let (i,k) :: rest := todo | break
    todo := rest
    if seen.contains (i,k) then continue
    seen := seen.insert (i,k)
    let some row := rows[i]? | continue
    if row.children.isEmpty then
      if k == steps.size then return true
      if let some child := handoff i then todo := (child,k) :: todo
    for h : j in [:row.children.size] do
      if event.excluded == some (row.site,j) then continue
      let hit := steps[k]?.any fun (site,pick) => site == row.site && pick.all (· == j)
      todo := (row.children[j], k + hit.toNat) :: todo
  return false

abbrev EventEligibility := String → Nat → Nat → Event → Bool

def verifyEventInventory (entries : List (String × Nat)) (events : Array (String × Event))
    (roots plans : Json) (eligible : EventEligibility) : Except String Unit := do
  for (scene,h) in entries do
    let chapter ← plans.getObjVal? s!"{scene}/{h}"
    let root ← (← roots.getObjVal? s!"{scene}/{h}").getNat?
    for (name,event) in events do
      unless (chapter.getObjVal? name).isOk == eligible scene h root event do
        throw s!"Event inventory mismatch for {scene}/{h} at {name}"

/-- Match the published plan to a concrete replay, including its starting history.
Two plans can describe the same run from different chapter perspectives. -/
structure EventRoute where
  name : String
  entry : String
  history : Nat
  picks : List Required.Pick
  target : String
  deriving BEq

abbrev RouteAdapter := Event → Json → EventRoute → Except String EventRoute

def ordinaryRoute : RouteAdapter := fun _ plan route => do
  for field in ["dreamWitness", "requires", "exclude"] do
    if (plan.getObjVal? field).isOk then throw s!"Unexpected {field} for {route.name}"
  return route

def eventRoutes (entries : List (String × Nat)) (events : Array (String × Event))
    (adapt : RouteAdapter) (plans : Json) : Except String (List (String × EventRoute)) := do
  unless (← plans.getObj?).size == entries.length do throw "Event chapter count mismatch"
  let mut result := []
  for (scene,h) in entries do
    let chapter ← plans.getObjVal? s!"{scene}/{h}"
    for (name,plan) in (← chapter.getObj?).fold (fun a k v => (k,v) :: a) [] do
      let some (_,event) := events.find? (·.1 == name) | throw s!"Unknown event {name}"
      let picks ← fromJson? (← plan.getObjVal? "witness")
      let target ← (← plan.getObjVal? "exit").getStr?
      let route ← adapt event plan ⟨name,scene,h,picks,target⟩
      unless event.occurs route.picks do throw s!"Event prerequisites missing for {name}"
      result := (s!"{scene}/{h}",route) :: result
  return result

abbrev GoalPicks := String → String → Nat → List Required.Pick → Option (List Required.Pick)

def ordinaryPicks : GoalPicks := fun chapter entry h picks =>
  if chapter == s!"{entry}/{h}" then some picks else none

abbrev PlanIndex := Std.HashMap (String × String) Nat

structure PlanIndexes where
  goals : PlanIndex := {}
  events : PlanIndex := {}

def PlanIndexes.record (indexes : PlanIndexes) (normalize : GoalPicks)
    (goals : Json) (routes : List (String × EventRoute)) (chapter : String)
    (event : Option String) (i : Nat) (entry : String) (h : Nat)
    (picks : List Required.Pick) (target : String) : Except String PlanIndexes := do
  if let some name := event then
    let route : EventRoute := ⟨name,entry,h,picks,target⟩
    unless routes.contains (chapter,route) && !indexes.events.contains (chapter,name) do
      throw s!"Unexpected event replay for {chapter} at {name}"
    return {indexes with events := indexes.events.insert (chapter,name) i}
  let plan ← (← goals.getObjVal? chapter).getObjVal? target
  let witness ← fromJson? (← plan.getObjVal? "witness")
  unless normalize chapter entry h picks == some witness && !indexes.goals.contains (chapter,target) do
    throw s!"Unexpected ending replay for {chapter} at {target}"
  return {indexes with goals := indexes.goals.insert (chapter,target) i}

def planIndexJson (plans : Json) (indexes : PlanIndex) : Except String Json := do
  let mut chapters := []
  for (chapter,targets) in (← plans.getObj?).fold (fun a k v => (k,v) :: a) [] do
    let mut entries := []
    for name in (← targets.getObj?).fold (fun a k _ => k :: a) [] do
      let some i := indexes[(chapter,name)]? | throw s!"Missing replay for {chapter} at {name}"
      entries := (name,toJson i) :: entries
    chapters := (chapter,Json.mkObj entries) :: chapters
  return Json.mkObj chapters

structure Coverage where
  options : Std.HashMap Required.Pick Nat := {}
  exits : Std.HashMap String Nat := {}
  arms : Std.HashMap String Nat := {}
  gates : Std.HashMap String Nat := {}
  events : Std.HashMap String Nat := {}
  terminals : Std.HashMap String TerminalCertificate := {}

def Loc.key (loc : Loc) := s!"{loc.scene}+{loc.pc}"

def Coverage.record (coverage : Coverage) (events : Array (String × Event)) (i : Nat)
    (answers : List Answer) (target : Loc) (trace : Trace) (goal : Option String) : Except String Coverage := do
  let picks := answers.map fun a => (a.menu.key, a.index)
  let mut hits := coverage.events
  let mut reached := goal.isNone
  for (name, event) in events do
    unless event.matches picks trace.arms do throw s!"Event condition mismatch at {name}"
    if event.occurs picks then
      hits := hits.insertIfNew name i
      if goal == some name then reached := true
  unless reached do throw s!"Missed event {goal}"
  return ⟨picks.foldl (fun m p => m.insertIfNew p i) coverage.options, coverage.exits.insertIfNew target.key i,
          trace.arms.foldl (fun m a => m.insertIfNew a i) coverage.arms,
          trace.gates.foldl (fun m g => m.insertIfNew (Reduction.arm g.1 g.2) i) coverage.gates, hits,
          coverage.terminals.insertIfNew target.key trace.certificate⟩

def Coverage.verify (coverage : Coverage) (rows : Array Row) (closure : Json)
    (events : Array (String × Event)) : Except String Unit := do
  let missed : Array String ← fromJson? (← closure.getObjVal? "missing_guard_arms")
  let count ← (← closure.getObjVal? "guard_arms").getNat?
  unless coverage.arms.size == count && !missed.any coverage.arms.contains do
    throw s!"Guard coverage mismatch: {coverage.arms.size}/{count}"
  let missing : Array String ← fromJson? (← closure.getObjVal? "missing_menus")
  for row in rows do
    match row.op with
    | .menu _ n =>
      for i in [:n] do
        if coverage.options.contains (row.loc.key, i) == missing.contains row.loc.key then
          throw s!"Wrong coverage at {row.loc.key} option {i}"
    | .exit => unless coverage.exits.contains row.loc.key do throw s!"Missing exit {row.loc.key}"
    | _ => pure ()
  for (name, _) in events do
    unless coverage.events.contains name do throw s!"Missing event {name}"

def Coverage.verifyGates (coverage : Coverage) (catalog : Catalog) : Except String Unit := do
  for (id,card) in catalog.nodes do
    if let .gate .. := card then
      for pass in [true,false] do
        let key := Reduction.arm id pass
        unless coverage.gates.contains key do throw s!"Unwitnessed gate {key}"

private def indexJson (table : Std.HashMap String Nat) :=
  Json.mkObj (table.toList.map fun (name, i) => (name, toJson i))

def Coverage.report (coverage : Coverage) (game : String) (build : Nat)
    (rows : Array Row) (paths required optional : Nat) (goalIndex eventIndex : Json) : Json := Id.run do
  let mut options := []
  for row in rows do
    if let .menu _ n := row.op then
      let key := row.loc.key
      if coverage.options.contains (key, 0) then
        let indexes := (List.range n).map fun i => coverage.options[(key, i)]!
        options := (key, toJson indexes) :: options
  return Json.mkObj [
    ("game", toJson game), ("build", toJson build), ("instructions", toJson rows.size),
    ("executableWitnesses", toJson paths), ("requiredChoices", toJson required),
    ("optionalChoices", toJson optional),
    ("goalWitnessIndexes", goalIndex), ("eventPlanWitnessIndexes", eventIndex),
    ("options", toJson coverage.options.size), ("exits", toJson coverage.exits.size),
    ("guardWitnessIndexes", indexJson coverage.arms), ("gateWitnessIndexes", indexJson coverage.gates),
    ("guardArms", toJson coverage.arms.size), ("eventWitnessIndexes", indexJson coverage.events),
    ("optionWitnessIndexes", Json.mkObj options), ("exitWitnessIndexes", indexJson coverage.exits)]

end Steam
