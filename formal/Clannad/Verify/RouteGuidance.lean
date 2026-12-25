import Clannad.Verify.Badges

namespace Clannad.Verify
namespace RouteGuidance

private structure Evidence where
  p : Program
  graph : Solver.Graph
  c : Catalog
  db : Corpus

private abbrev Check := Except (String × String)

variable {α : Type}

private def invalid (msg : String) : Check α := throw ("ERROR", msg)

private def gap (msg : String) : Check α := throw ("EVIDENCE_GAP", msg)

private def one (xs : Array α) (label : String) : Check α := do
  let #[x] := xs | invalid s!"expected one {label}, found {xs.size}"
  return x

private def resolve (c : Catalog) (r : Guide.Ref) : Check Guide.Node := do
  if let .error e := checkRefSection c r then invalid e
  let some n := c.nodes[r.nodeId]? | invalid s!"missing card {r.nodeId}"
  return n

private def adjacent (c : Catalog) (n : Guide.Node) (incoming := false) : Array Guide.Node := Id.run do
  let some ch := c.sectionsByNode[n.id]?.bind (c.chapters[·]?) | return #[]
  return ch.edges.filterMap fun e =>
    if incoming then if e.to == n.id then c.nodes[e.fromId]? else none
    else if e.fromId == n.id then c.nodes[e.to]? else none

private def parent (c : Catalog) (n : Guide.Node) :=
  one (adjacent c n true) s!"parent of {n.id}"

private def child (c : Catalog) (n : Guide.Node) :=
  one (adjacent c n) s!"successor of {n.id}"

private def sibling (c : Catalog) (n : Guide.Node) : Check Guide.Node := do
  one ((adjacent c (← parent c n)).filter (·.id != n.id)) s!"alternative to {n.id}"

private def enters (n : Guide.Node) :=
  (n.routeBadges.filter (·.effect == "enter")).map (·.key)

private def exits (n : Guide.Node) (key : String) :=
  n.routeBadges.any fun b => b.effect == "exit" && b.key == key

private def entry (c : Catalog) (route : String) : Check Guide.Node := do
  let chapters := c.chapters.toList.filter fun (id, _) => (sectionRouteKeys id).contains route
  let (_, ch) ← one chapters.toArray s!"chapter for {route}"
  one (ch.nodes.filter (·.dateRole == some "entry")) s!"entry to {ch.sectionId}"

private def path (c : Catalog) (n : Guide.Node) : Check (Array Guide.Node) := do
  let group ← one ((n.comment.bind (·.optionGroups)).getD #[]) s!"choice path at {n.id}"
  let steps ← group.choices.mapM fun step => do
    let o ← resolve c step.choiceRef
    unless o.kind == "option" && c.sectionsByNode[n.id]? == some step.choiceRef.sectionId do
      invalid s!"{o.id} is not a local option"
    return o
  unless steps[0]?.any (fun first => (adjacent c n).any (·.id == first.id)) do
    invalid s!"path does not start at {n.id}"
  return steps

/-- Each positive witness must reach a destination in the same run as
the ordered choices. For a necessary path, report any concrete bypass
separately from a failure to exclude one in the abstract VM. -/
private def witness (db : Corpus) (steps targets : Array String) (absent : Array String := #[])
    (necessary := false) : Check Unit := do
  let mut found := false
  for h : i in [:db.observations.size] do
    let mut pos := 0
    let mut blocked := false
    for row in db.observations[i] do
      match row with
      | .enter _ =>
        pos := 0
        blocked := false
      | .cards _ ids _ =>
        if ids.any absent.contains then blocked := true
        if blocked then continue
        if ids.any targets.contains then
          if pos == steps.size then
            if !necessary then return
            found := true
          else if necessary then invalid s!"trace {i} reached {targets} without {steps}"
        if steps[pos]?.any ids.contains then pos := pos + 1
      | _ => pure ()
  unless found do gap s!"no single run witnessed {steps} reaching {targets} without {absent}"

/-- Projection hints only. Untracked VM tests explore both arms, so a
coarser projection may lose precision but cannot prove a new prerequisite. -/
private def slices : Array (List Nat) :=
  #[[635], [130,404], [1,404,405], [1,2,3,6,9,11,20],
    [3,9,11,20,128,130], [1,2,11,215,216,217,218,219]]

private def required (ev : Evidence) (steps : Array String) (target : Guide.Node)
    (unlessPicked : Option String := none) : Check Unit := do
  witness ev.db steps #[target.id] unlessPicked.toArray true
  let goals := (ev.c.goals[target.id]?.getD #[]).map fun o => ev.graph.vertex o.cursor
  unless EventNecessity.requiresSequence ev.p ev.graph ev.c steps goals false slices unlessPicked do
    gap s!"could not rule out a path to {target.id} bypassing {steps}"

private def sequence (ev : Evidence) (owner : Guide.Node) (dest : Guide.Ref) : Check String := do
  let c := ev.c
  let #[first, second, extra] ← path c owner | invalid "expected two choices and an additional step"
  let ending ← resolve c dest
  let routes := enters first
  let extended := enters extra
  unless routes.size == 4 && (enters second).size == 4 && routes.all (enters second).contains &&
      extended.size == 2 && extended.all routes.contains do
    invalid s!"{first.id}, {second.id} and {extra.id} disagree about the preserved routes"
  let short := routes.filter (!extended.contains ·)
  let key ← one (short.filter fun k => (routeTargets k).contains ending.id) "route matching the ending"
  unless ending.kind == "quit" && (sectionRouteKeys dest.sectionId).contains key do
    invalid s!"{ending.id} is not the claimed route ending"
  let other ← one (short.filter (· != key)) "other two-step route"
  let steps := #[first.id, second.id]
  let alternative ← sibling c extra
  for target in [ending, ← entry c other] do
    required ev steps target
    -- Show that taking either answer really keeps these targets open.
    for answer in [extra, alternative] do
      witness ev.db (steps.push answer.id) #[target.id]
  for route in extended do
    required ev (steps.push extra.id) (← entry c route)
  return s!"verified the shared prefix {steps} and the additional choice {extra.id} for {extended}"

private def encounter (ev : Evidence) (owner : Guide.Node) (helpRef meetRef altRef : Guide.Ref)
    (alternative : Bool) : Check String := do
  let c := ev.c
  let #[visit] ← path c owner | invalid "expected one encounter choice"
  let key ← one (enters visit) "encounter route"
  let menu ← child c visit
  let finish ← one ((adjacent c menu).filter fun o => (enters o).contains key) "encounter answer"
  let effect ← one ((menu.comment.bind (·.optionGroups)).getD #[]) "encounter effect"
  let later := (effect.appearances.getD #[]).flatMap eventTargets
  unless (effect.choices.map (·.choiceRef.nodeId)) == #[finish.id] &&
      effect.participants == some #[key] && !later.isEmpty do
    invalid s!"{finish.id} is not the choice enabling later event appearances"
  let help ← resolve c helpRef
  let meet ← resolve c meetRef
  let alt ← resolve c altRef
  let steps ← path c alt
  let #[_, _, last] := steps | invalid "expected a three-step alternative encounter"
  let sameAnswer := (sitesFor c last.id).any fun a => (sitesFor c meet.id).any fun b =>
    a.site.cursor == b.site.cursor && a.site.action == b.site.action
  unless meetRef.sectionId == altRef.sectionId && last.id != meet.id && sameAnswer &&
      (enters help).contains key && (enters meet).contains key && !(enters last).contains key do
    invalid s!"{meet.id} and {last.id} must bind distinct visits to the same physical answer"
  let target ← entry c key
  let primary := #[help.id, meet.id, visit.id, finish.id]
  required ev primary target
  if alternative then
    let decline ← sibling c help
    let skipped ← parent c help
    let route := (steps.map (·.id)).push visit.id
    required ev route menu (some help.id)
    let complete := route.push finish.id
    witness ev.db (#[decline.id] ++ complete) later #[help.id]
    witness ev.db complete later #[skipped.id, help.id, decline.id]
    return s!"verified {complete} through a later event after both declining and skipping {skipped.id}"
  let others := (adjacent c owner).filter (·.id != visit.id)
  let other ← one (others.filter fun n => !(enters n).isEmpty) "other route choice"
  let leave ← one (others.filter fun n => (enters n).isEmpty) "exit choice"
  let otherKey ← one (enters other) "other route"
  unless key != otherKey && exits visit otherKey && exits other key && exits leave key &&
      exits leave otherKey do invalid "the three alternatives must preserve separate routes or exit both"
  required ev #[other.id] (← entry c otherKey)
  required ev #[visit.id] menu
  return s!"verified exclusive choices for {otherKey} and {key}, including prerequisites {primary}"

/-- Only advance automatically. An intervening input or a return to the
title cannot be silently consumed on the way to a claimed transfer. -/
private def advanceTo (ev : Evidence) (s : State) (atGoal : State → Bool) (label : String) :
    Check State := do
  let mut state := s
  for _ in [:ev.graph.nodes.size] do
    if atGoal state then return state
    let some next := transition ev.p state .advance | invalid s!"stopped before {label}"
    state := next
  gap s!"automatic replay budget exhausted before {label}"

private def answer (c : Catalog) (n : Guide.Node) (s : State) (mem : Choices) : Check Action := do
  let actions := (sitesFor c n.id).filterMap fun site => do
    let some (.choose i) := site.site.action | none
    guard (site.matches s (.choose i) mem)
    return Action.choose i
  one actions s!"physical answer for {n.id}"

private def transfer (ev : Evidence) (jump target : Guide.Node) (s : State) (mem : Choices) :
    Check Unit := do
  let source ← advanceTo ev s (fun t => matchesCard ev.c jump.id t .advance mem) jump.id
  let some dst := transition ev.p source .advance | invalid s!"invalid jump at {jump.id}"
  unless matchesCard ev.c target.id dst .advance mem do
    invalid s!"{jump.id} does not transfer directly to {target.id}"

/-- The two manual menu occurrences need not have both responses in the
corpus. Replay both answers from every witnessed guard state in its own scope. -/
private def checkArms (ev : Evidence) (yes no via decline manual auto target : Guide.Node) :
    Check Nat := do
  let c := ev.c
  let stayed ← child c decline
  let mut total := 0
  for (arm, active) in [(yes, true), (no, false)] do
    let sites := sitesFor c arm.id
    if sites.isEmpty then invalid s!"missing guard for {arm.id}"
    for site in sites do
      unless site.site.branch.map (·.2) == some active do
        invalid s!"{arm.id} has the wrong guard polarity"
      let mut seen := false
      for cp in ev.db.pool[site.site.cursor]?.getD #[] do
        let s := cp.path.state
        let m := cp.memory
        unless site.matches s .advance m do continue
        seen := true
        total := total + 1
        if active then
          let menu ← advanceTo ev s (fun t =>
            (t.cursor.bind (ev.p.fetch ·)).any (fun i => i.op matches .menu _ _)) via.id
          let take ← answer c via menu m
          let skip ← answer c decline menu m
          unless take != skip do invalid "the two answers must be distinct"
          let some chosen := transition ev.p menu take | invalid s!"invalid answer {via.id}"
          transfer ev manual target chosen (recordChoice ev.p m menu take)
          let some refused := transition ev.p menu skip | invalid s!"invalid answer {decline.id}"
          let m' := recordChoice ev.p m menu skip
          let next ← advanceTo ev refused (fun t =>
            matchesCard c stayed.id t .advance m' || matchesCard c target.id t .advance m') stayed.id
          if matchesCard c target.id next .advance m' then invalid s!"{decline.id} also enters {target.id}"
        else
          transfer ev auto target s m
      unless seen do gap s!"no reachable guard state for {arm.id} at {site.site.cursor.scene}:{site.site.cursor.pc}"
  return total

private def conditionalEntry (ev : Evidence) (owner : Guide.Node) (viaRef : Guide.Ref) : Check String := do
  let c := ev.c
  let trigger ← one ((adjacent c owner).filter fun n => !(enters n).isEmpty) "route trigger"
  let key ← one (enters trigger) "destination route"
  let target ← entry c key
  let via ← resolve c viaRef
  let menu ← parent c via
  let decline ← sibling c via
  unless enters via == #[key] && exits decline key do
    invalid s!"{via.id} is not the answer entering {key}"
  let yes ← parent c menu
  let no ← sibling c yes
  let condition ← parent c yes
  let previous ← parent c condition
  let gate ← parent c previous
  unless previous.choiceRef.map (·.nodeId) == some trigger.id &&
      gate.conditionRef.map (·.nodeId) == some owner.id do
    invalid s!"{condition.id} is not guarded by {trigger.id}"
  let some (.any clauses) := condition.conditionFormula | invalid "expected a choice of routes"
  let mut alternatives := #[]
  for clause in clauses do
    let picks ← match clause with
      | .all xs | .any xs => pure xs
      | _ => invalid "expected a route clause"
    let keys ← picks.mapM fun pick => do
      let .picked r := pick | invalid "expected an entry answer"
      one (enters (← resolve c r)) s!"route for {r.nodeId}"
    let route ← one keys.toList.eraseDups.toArray "route per clause"
    unless exits via route && (enters decline).contains route do
      invalid s!"{route} disagrees with the manual alternatives"
    alternatives := alternatives.push route
  unless alternatives.size == 2 && alternatives[0]! != alternatives[1]! do
    invalid "expected two distinct alternative routes"
  for f in formulaFindings ev.p c condition ev.db do
    unless f.status == "PASS" do throw (f.status, f.message)
  let manual ← child c via
  let auto ← child c no
  for n in [manual, auto] do
    let jump ← one n.jumps s!"transition at {n.id}"
    let dest ← resolve c jump.target
    unless jump.kind == .transition && dest.id == target.id && enters n == #[key] do
      invalid s!"{n.id} does not commit to {key}"
  required ev #[trigger.id] target
  witness ev.db #[trigger.id, no.id, auto.id] #[target.id] #[via.id, decline.id]
  witness ev.db #[trigger.id, yes.id, via.id, manual.id] #[target.id]
  let count ← checkArms ev yes no via decline manual auto target
  return s!"verified automatic transfer and both answers for {alternatives} at {count} guard states"

private def report (id : String) (r : Check String) : Finding :=
  match r with
  | .ok message => finding "routeGuidance" id "PASS" message none
  | .error (status, message) => finding "routeGuidance" id status message none

end RouteGuidance

open RouteGuidance in
def routeGuidanceFindings (p : Program) (g : Solver.Graph) (c : Catalog)
    (book : Array Guide.Section) (db : Corpus) (sectionId : Option String) : Array Finding := Id.run do
  let ev : RouteGuidance.Evidence := ⟨p, g, c, db⟩
  let mut rows := #[]
  for ch in book do
    for n in ch.nodes do
      let some spec := n.routeGuidance | continue
      -- A single declaration also owns the earlier encounter-only note.
      if let .encounter help meet alt := spec then
        if sectionId.all (· == alt.sectionId) then
          rows := rows.push (report alt.nodeId (encounter ev n help meet alt true))
      unless sectionId.all (· == ch.sectionId) do continue
      rows := rows.push (report n.id (match spec with
        | .sequence ending => sequence ev n ending
        | .encounter help meet alt => encounter ev n help meet alt false
        | .conditionalEntry via => conditionalEntry ev n via))
  return rows

end Clannad.Verify
