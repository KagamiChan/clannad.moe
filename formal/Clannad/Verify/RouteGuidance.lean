import Clannad.Verify.StoryFacts
import Clannad.Verify.Annotations
import Clannad.Verify.SubEvent
import Clannad.EndingReturn
import Clannad.EndingBinding
import Clannad.Verify.EventCast
import Clannad.Verify.EndingGuidance

namespace Clannad.Verify
namespace RouteGuidance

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
      witness ev (steps.push answer.id) #[target.id]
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
    witness ev (#[decline.id] ++ complete) later #[help.id]
    witness ev complete later #[skipped.id, help.id, decline.id]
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

/-- Both physical prompts share the same two options. The second test's
negative arm needs F213 = 0, which follows from binary writes and F213 ≠ 1. -/
private def certifyArms (ev : Evidence) (yes no via decline manual auto target : Guide.Node) :
    Check Unit := do
  let stayed ← child ev.c decline
  let dst ← directSite ev target ⟨7500,293⟩
  let stay ← directSite ev stayed ⟨422,0⟩
  unless FlagBits.audit (fun k => k.bank == .f && [410,213].contains k.index) ev.p do
    invalid "nonbinary entry scope"
  for (n,size) in [(yes,2),(no,1),(via,2),(decline,2),(manual,2),(auto,1),(target,1),(stayed,1)] do
    unless (sitesFor ev.c n.id).size == size do invalid s!"wrong occurrence count for {n.id}"
  let bit := fun i => Expr.bin .eq (.read ⟨.f,i⟩) (.lit 1)
  for (pc,active) in [(192,true),(204,true),(204,false)] do
    let k : Cursor := ⟨421,pc⟩
    let arm ← directSite ev (if active then yes else no) k
    let expr := if pc == 192 then Expr.bin .and (bit 500) (bit 501) else bit 213
    let scope := if pc == 192 then
        (Expr.bin .and (.bin .ne expr (.lit 0)) (.bin .eq (bit 410) (.lit 0)),true)
      else (bit 410,false)
    unless arm == {cursor := k, branch := some (expr,active), scope := some scope} &&
        (ev.p.fetch k).any (fun ins => match ins.op with
          | .test e _ => e == expr
          | _ => false) do invalid "incorrect entry guard"
    if active then
      let menu : Cursor := ⟨421,pc+3⟩
      let take ← directSite ev via menu (some 1)
      let skip ← directSite ev decline menu (some 0)
      unless skip == {take with action := some (.choose 0)} &&
          take == {cursor := menu, action := some (.choose 1), scope := some (bit 410,false)} do
        invalid "incorrect entry answers"
      let flags : List (Nat × Int) := if pc == 192 then [(500,1),(501,1)] else [(213,1)]
      dispatch ev k none ((410,0)::flags) {dst := take, action := .choose 1, avoid := some dst.cursor}
      let jump ← directSite ev manual ⟨421,pc+9⟩
      dispatch ev menu (some 1) [(410,0)] {dst, via := some jump}
      dispatch ev menu (some 0) [(410,0)] {dst := stay, avoid := some dst.cursor}
    else
      let jump ← directSite ev auto ⟨421,217⟩
      dispatch ev k none [(410,0),(213,0)] {dst, via := some jump}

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
  let manual ← child c via
  let auto ← child c no
  for n in [manual, auto] do
    let jump ← one n.jumps s!"transition at {n.id}"
    let dest ← resolve c jump.target
    unless jump.kind == .transition && dest.id == target.id && enters n == #[key] do
      invalid s!"{n.id} does not commit to {key}"
  certifyArms ev yes no via decline manual auto target
  for f in formulaFindings ev.p c condition ev.db do
    unless f.status == "PASS" do throw (f.status, f.message)
  required ev #[trigger.id] target
  witness ev #[trigger.id, no.id, auto.id] #[target.id] #[via.id, decline.id]
  witness ev #[trigger.id, yes.id, via.id, manual.id] #[target.id]
  let count ← checkArms ev yes no via decline manual auto target
  return s!"verified automatic transfer and both answers for {alternatives} at {count} guard states"

/-- Validate the whole presentation and its chapter-qualified title return
without consuming an edge witness. Replay still establishes the approach
from each particular predecessor. -/
private def checkPresentation (p : Program) (c : Catalog) (ch : Guide.Section)
    (n : Guide.Node) (key : String) : R Unit := do
  let some xs := Ending.templateFor Generated.program key | throw "unknown ending presentation"
  let some #[site] := c.goals[n.id]? | throw "expected one common ending return"
  let route ← ch.scope.mapM (sourceGuard Generated.program)
  unless (← ch.scope.mapM (sourceGuard p)) == route do throw "chapter guard changed"
  unless (List.range 77).all (fun pc => p.fetch ⟨444,pc⟩ == Generated.program.fetch ⟨444,pc⟩) do
    throw "common ending bytecode differs from the certified program"
  let incoming := ch.edges.filter (·.to == n.id)
  if incoming.isEmpty then throw "missing incoming presentation edge"
  let gate := Ending.entryGuard Generated.program xs
  for e in incoming do
    let some w := e.endingWitness | throw s!"{e.id}: missing ending cue"
    let point ← pointAt Generated.program w
    unless point.cursor.scene == 444 do throw s!"{e.id}: cue outside the common ending"
    let some cue := Generated.program.fetch point.cursor | throw s!"{e.id}: missing source instruction"
    unless Ending.Binding.check site route gate xs cue do
      throw s!"{e.id}: ending cue or terminal guard disagrees with the presentation"

private def checkReturn (p : Program) (c : Catalog) (ch : Guide.Section)
    (n : Guide.Node) : R Unit := do
  let some goals := c.goals[n.id]? | throw "missing ending observations"
  let sites ← (n.scriptPoints.getD #[]).mapM fun pt => do
    atLine Generated.program (← sceneId pt.scene) pt.line
  unless goals.map (·.cursor) == sites do throw "ending sites disagree with the script"
  let mut cues := #[]
  for e in ch.edges do
    if e.to != n.id then continue
    if let some w := e.endingWitness then
      cues := cues.push (← pointAt Generated.program w).cursor
  unless Ending.checkReturns p Generated.program sites cues do
    throw "uncertified ending return or disconnected cue"

/-- The formula verifier owns truth at the gate, and AchievementCard owns
the Steam target. Here we connect those sites to the optional excursion. -/
private def gamebook (ev : Evidence) : Check Unit := do
  let p := ev.p
  let gate ← role ev "condition" 420 274
  let menu ← child ev.c (← branch ev.c gate true)
  atSite ev menu 420 279
  unless gate.conditionFormula.isSome && (← pos ev 420 274) == SubEvent.Book.entrance.goal &&
      (← pos ev 420 279) == ⟨420,119⟩ do invalid "invalid gamebook gate"
  let start ← role ev "option" 420 279 (some 1)
  let entry ← child ev.c start
  atSite ev entry 420 291
  let forced ← role ev "option" 555 256
  let ending ← role ev "option" 555 177
  let exit ← child ev.c forced
  let dst ← directSite ev exit ⟨421,2⟩
  unless dst.scope == some (.bin .eq (.read ⟨.f,410⟩) (.lit 1),false) &&
      (← child ev.c ending).id == exit.id && (← child ev.c (← sibling ev.c start)).id == exit.id &&
      (← pos ev 555 256) == ⟨555,134⟩ && (← pos ev 555 177) == ⟨555,92⟩ do
    invalid "invalid gamebook ending or common next day"
  for (scene,line,pc) in [(418,636,262),(4420,427,196),(7100,270,96)] do
    unless (← pos ev scene line) == ⟨scene,pc⟩ do invalid "wrong gamebook bypass binding"
  unless RunMonitor.check p ev.graph SubEvent.Book.entrance &&
      RunMonitor.check p ev.graph SubEvent.Book.nextDay do invalid "uncertified gamebook bypass or exit scope"
  unless SubEvent.Book.dispatch p && SubEvent.Book.frameCheck p ev.graph do
    invalid "uncertified gamebook answer, achievement or story frame"

end RouteGuidance

open RouteGuidance in
def routeGuidanceFindings (p : Program) (g : Solver.Graph) (c : Catalog)
    (book : Array Guide.Section) (table : Guide.Menus) (db : Corpus) (sectionId : Option String)
    (wanted : String → Bool := fun _ => true) : Array Finding := Id.run do
  let ev : RouteGuidance.Evidence := {p, graph := g, c, db}
  let mut rows := EventCast.findings ev table sectionId wanted ++ EndingGuidance.findings ev table sectionId wanted
  if table.optionLinks.isSome then rows := rows ++ StoryFacts.findings ev sectionId wanted
  if table.optionLinks.isSome && wanted "annotations" then
    if let .error (_,why) := Annotations.check ev table then
      rows := rows.push (finding "routeGuidance" "annotations" "ERROR" why none)
  if let some m := table.bindings.find? (·.scriptMenuId == scriptKey 420 279) then
    if wanted m.parentId && sectionId.all (fun id => c.sectionsByNode[m.parentId]? == some id) then
      if let .error (_,why) := gamebook ev then
        rows := rows.push (finding "routeGuidance" m.parentId "ERROR" why none)
  for ch in book do
    let common := ch.edges.foldl (init := ({} : Std.HashSet String)) fun ids e =>
      if e.endingWitness.any (fun w => (sceneId w.scene).toOption == some 444)
      then ids.insert e.to else ids
    for n in ch.nodes do
      if sectionId.all (· == ch.sectionId) && wanted n.id then
        if let some key := n.presentation then
          if let .error why := checkPresentation p c ch n key then
            rows := rows.push (finding "endingPresentation" n.id "ERROR" why none)
        else if common.contains n.id then
          rows := rows.push (finding "endingPresentation" n.id "ERROR" "missing presentation key" none)
        else if n.endingKind.isSome then
          if let .error why := checkReturn p c ch n then
            rows := rows.push (finding "endingReturn" n.id "ERROR" why none)
      let some spec := n.routeGuidance | continue
      -- A single declaration also owns the earlier encounter-only note.
      if let .encounter help meet alt := spec then
        if sectionId.all (· == alt.sectionId) then
          rows := pushReport rows wanted alt.nodeId (fun _ => (encounter ev n help meet alt true))
      unless sectionId.all (· == ch.sectionId) do continue
      rows := pushReport rows wanted n.id (fun _ => (match spec with
        | .sequence ending => sequence ev n ending
        | .encounter help meet alt => encounter ev n help meet alt false
        | .conditionalEntry via => conditionalEntry ev n via))
  return rows

end Clannad.Verify
