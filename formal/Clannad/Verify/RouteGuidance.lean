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
  if ev.certify then certifyArms ev yes no via decline manual auto target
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

/-- The two recaps supply the links as well as the text of the notes.
Check the actual polarity and the physical answers, independently of labels. -/
private def reentry (ev : Evidence) : Check Unit := do
  let c := ev.c
  let recap ← role ev "condition" 420 29
  let some (.all #[.picked a,.not (.picked b)]) := recap.conditionFormula
    | invalid "invalid drama club recap"
  let help ← resolve c a
  let lunch ← resolve c b
  atSite ev help 416 1170 (some 0)
  atSite ev lunch 4418 1027 (some 0)
  let decline ← sibling c help
  let skip ← role ev "option" 416 588 (some 1)
  let target ← entry c "tomoyo"
  unless ["nagisa","fuko"].all (enters help).contains &&
      ["misae","kappei","tomoyo"].all (enters decline).contains &&
      ["kotomi","tomoyo"].all (enters lunch).contains do invalid "wrong drama club route split"
  let goal ← pos ev 2425 11
  atSite ev target 2425 11
  let start ← pos ev 416 1170
  let via ← pos ev 4418 1027
  let sandwich ← pos ev 416 588
  dispatch ev sandwich (some 1) [] {dst := {cursor := ⟨416,761⟩}, avoid := some start}
  if ev.certify && !RunMonitor.check ev.p ev.graph {
      goal, keys := [1089,3,405,9,212,213,214,215]
      update := fun h k _ i => {h with first := h.first || (k == start && i == 0)
                                       second := h.second || (k == via && i == 0)}
      accept := fun h => !h.first || h.second } then invalid "Tomoyo re-entry bypasses lunch"
  witness ev #[help.id,lunch.id] #[target.id]
  for key in ["tomoyo","misae","kappei"] do
    let dst ← entry c key
    witness ev #[decline.id] #[dst.id]
    if (witness ev #[skip.id] #[dst.id] #[help.id,decline.id]).isOk then continue
    -- A route witness may use the other sandwich answer. Recover the full
    -- input history (checkpoint memory projects away unrelated choices)
    -- and replay from that prefix with the bypass answer.
    let site ← one (c.goals[dst.id]?.getD #[]) "route entrance"
    let mut found := false
    for cp in ev.db.pool[site.cursor]?.getD #[] do
      unless site.matches cp.path.state .advance do continue
      let some trace := ev.db.traces[cp.hit.trace]? | continue
      let some prefixState := (replayTraceStarts ev.p trace #[cp.hit.start])[cp.hit.start]? | continue
      let mut tape : InputTape := {}
      for (s,i) in prefixState.choices.current do
        let some k := s.cursor | continue
        if k == sandwich then
          let some t := transition ev.p s (.choose 1) | break
          let some u := runInputs ev.p tape site.cursor ev.graph.nodes.size {} t | break
          found := site.matches u .advance
          break
        tape := tape.insert k (#[.choose i] ++ tape[k]?.getD #[])
      if found then break
    unless found do gap s!"missing bypass witness for {key}"

/-- The April 24 formula is independently certified against F504. Distinguish
the two calls that set it from the later invitation in the other scene. -/
private def deferral (ev : Evidence) : Check Unit := do
  let c := ev.c
  let site ← pos ev 424 1101
  let meeting ← one (c.nodes.toList.toArray.filterMap fun (_,n) =>
    if n.conditionFormula.isSome && (c.goals[n.id]?.getD #[]).any (·.cursor == site) then some n
    else none) "Yukine meeting"
  let some (.all #[.any #[.picked early,.picked late],.not (.picked window),
      .any #[.not (.picked job),.not (.picked reply)]]) := meeting.conditionFormula
    | invalid "invalid Yukine deferral formula"
  for (r,sc,line,i) in [(early,5418,320,1),(late,5418,320,1),(window,6421,104,1),
      (job,7100,270,0),(reply,2422,265,1)] do
    atSite ev (← resolve c r) sc line (some i)
  let follow ← child c (← branch c meeting true)
  atSite ev (← earlier c follow) 5422 49
  let yes ← branch c follow true
  atSite ev (← earlier c yes) 5422 49 (some 0)
  unless yes.includesSkipped == some true && early.sectionId == "public/apr-18" &&
      late.sectionId == "public/apr-19" do invalid "incorrect meeting dates or skipped invitation"
  let commit ← child c yes
  atSite ev commit 424 1105
  for (seen,refused) in [(0,0),(1,0),(1,1),(0,1)] do
    let dst : Cursor := if seen == 1 && refused == 0 then ⟨5424,0⟩ else ⟨424,378⟩
    dispatch ev site none [(504,seen),(505,refused)] {dst := {cursor := dst}}
  for (sc,line,k) in [(5418,320,140),(7100,270,96),(6421,104,49),(2422,265,113),(5422,49,15)] do
    unless (← pos ev sc line) == ⟨sc,k⟩ do invalid "moved Yukine prerequisite"
  unless (ev.p.fetch ⟨5421,216⟩).map Instr.op == some (.set ⟨.f,504⟩ (.lit 1)) do
    invalid "missing Yukine encounter write"
  dispatch ev ⟨5421,0⟩ none [] {dst := {cursor := ⟨5421,216⟩}}
  dispatch ev ⟨422,102⟩ none [(500,1),(501,1),(504,1)]
    {dst := {cursor := ⟨5422,15⟩},action := .choose 0}
  dispatch ev ⟨422,102⟩ none [(500,1),(501,1),(504,0)]
    {dst := {cursor := ⟨5421,0⟩},avoid := some ⟨5422,15⟩}
  for goal in [Cursor.mk 421 184,⟨422,107⟩,⟨5422,15⟩] do
    if goal.scene != 5422 then
      unless (ev.p.fetch goal).map Instr.op == some (.call 5421 0) do invalid "wrong meeting call"
    unless RunMonitor.check ev.p ev.graph {
        goal, keys := [1089,500,501,610,11,214,504,213,410,9]
        update := fun h k _ i => {
          first := h.first || (k == ⟨5418,140⟩ && i == 1)
          second := h.second || (k == ⟨7100,96⟩ && i == 0)
          missed := h.missed || (k == ⟨6421,49⟩ && i == 1) ||
            (goal.scene == 422 && k == ⟨2422,113⟩ && i == 1)}
        accept := fun h => h.first && !h.missed && h.second == (goal.scene == 422) } do
      invalid s!"wrong Yukine meeting history at {goal.scene}:{goal.pc}"

/-- The actual fork is reached through the April 17 classroom encounter.
The April 24 menu is optional, but its answer is forced if it appears. -/
private def hallwayFork (ev : Evidence) (owner : Guide.Node) (a b : Guide.Ref) : Check Unit := do
  let c := ev.c
  atSite ev owner 6444 392
  let ask ← role ev "option" 6444 392 (some 0)
  let leave ← sibling c ask
  let loss ← child c leave
  atSite ev loss 6444 791
  let first ← resolve c a
  let second ← resolve c b
  atSite ev first 1518 1081
  atSite ev second 1518 1106
  unless first.endingKind == some .true && second.endingKind == some .good &&
      loss.endingKind == some .bad && (enters ask).contains "fuko" do invalid "wrong hallway endings"
  let fork ← pos ev 6444 392
  dispatch ev fork (some 0) [] {dst := {cursor := ⟨1426,0⟩}, via := some {cursor := ⟨6444,182⟩}}
  -- The later light-orb transfer at 6444:773 is a different approach.
  dispatch ev fork (some 1) [] {dst := {cursor := ⟨6444,319⟩}}
  if ev.certify && !((ev.p.fetch ⟨6444,319⟩).map Instr.op ==
      some (.test (.bin .eq (.read ⟨.f,29⟩) (.lit 1)) 321) &&
      RunMonitor.check ev.p ev.graph {
        goal := ⟨6444,320⟩, keys := [1089,29,19,136]
        update := fun h k _ _ => {h with missed := h.missed || k == fork}
        accept := fun h => !h.missed }) then invalid "hallway exit can transfer to the orb scene"
  dispatch ev ⟨6444,321⟩ none [] {dst := {cursor := ← pos ev 6444 791}}
  let stay ← role ev "option" 6424 651 (some 0)
  let watch ← role ev "option" 1418 288 (some 1)
  for (n,conditional,keys) in [(stay,true,[19,136]),(watch,false,[128])] do
    if ev.certify && !EventNecessity.requiresSequence ev.p ev.graph c #[n.id] #[ev.graph.vertex fork]
        conditional #[keys] then invalid s!"missing hallway prerequisite {n.id}"
    witness ev #[n.id] #[owner.id]
  witness ev #[watch.id] #[owner.id] #[(← parent c stay).id]
  for dst in [first,second] do witness ev #[ask.id] #[dst.id]

private def schoolMenu (ev : Evidence) (m : Guide.Menu) : Check Unit := do
  let c := ev.c
  let some n := c.nodes[m.parentId]? | invalid "missing School Life question"
  match m.scriptMenuId with
  | "3415:135" =>
    let #[ignore] ← path c n | invalid "missing Kotomi setup"
    atSite ev ignore 3415 135 (some 1)
    let apology ← sibling c ignore
    unless exits apology "kotomi" && ["kyou","ryou"].all (enters apology).contains do invalid "wrong class split"
    required ev #[ignore.id] (← role ev "selection" 4417 96) none #[[300]]
  | "2415:42" =>
    let #[see,interest] ← path c n | invalid "missing school gate setup"
    atSite ev see 2415 42 (some 1)
    atSite ev interest 2415 159 (some 0)
    required ev #[see.id,interest.id] (← entry c "tomoyo") none #[[201,204,203,208,212,213,214,215]]
    -- sequence already certifies the earlier courtyard pair for this ending.
    let courtyard ← role ev "selection" 415 1341
    let some (.sequence r) := courtyard.routeGuidance | invalid "missing courtyard sequence"
    atSite ev (← resolve c r) 2514 2684
    let #[a,b,_] ← path c courtyard | invalid "missing earlier pair"
    atSite ev a 415 1341 (some 0)
    atSite ev b 415 1500 (some 1)
  | "0415:2196" =>
    let talks ← [(415,2196),(417,1996),(418,636)].mapM fun (sc,line) =>
      role ev "option" sc line (some 0)
    required ev (talks.map (·.id)).toArray (← entry c "misae") none #[[630,631,632,635]]
  | "0416:1170" => reentry ev
  | "0417:925" =>
    let follow ← role ev "option" 417 925 (some 0)
    required ev #[follow.id] (← entry c "tomoyo") none #[[208,212,213,214,215]]
    for i in [0,1] do
      for j in [0,1] do
        let a ← role ev "option" 2417 76 (some i)
        let b ← role ev "option" 417 446 (some j)
        witness ev #[a.id,b.id,follow.id] #[(← entry c "tomoyo").id]
  | "0417:1821" =>
    let #[look,door,speak] ← path c n | invalid "missing Fuko encounter"
    atSite ev look 417 1821 (some 0)
    atSite ev door 417 1835 (some 0)
    atSite ev speak 1417 75 (some 1)
    let wait ← pos ev 417 1821
    if ev.certify && !RunMonitor.check ev.p ev.graph {
        goal := ← pos ev 1417 75, keys := [1089,3]
        update := fun h k _ i => {h with missed := h.missed || (k == wait && i == 1)}
        accept := fun h => !h.missed } then invalid "waiting did not skip the classroom encounter"
    dispatch ev (← pos ev 417 1821) (some 0) []
      {dst := {cursor := ← pos ev 417 1835},action := .choose 0}
    dispatch ev (← pos ev 417 1835) (some 0) []
      {dst := {cursor := ← pos ev 1417 75},action := .choose 1}
    let help ← role ev "option" 416 1170 (some 0)
    let fork ← role ev "selection" 6444 392
    required ev #[help.id,look.id,door.id,speak.id] fork none #[[3,9,11,128,130,404,405,410]]
  | "1418:288" =>
    let watch ← role ev "option" 1418 288 (some 1)
    dispatch ev (← pos ev 1418 288) (some 1) [] {dst := {cursor := ⟨1418,236⟩}}
    unless (enters watch).contains "fuko" && exits (← sibling c watch) "fuko" &&
        (ev.p.fetch ⟨1418,236⟩).map Instr.op == some (.set ⟨.f,128⟩ (.lit 1)) do
      invalid "wrong Fuko visit"
  | "0418:636" =>
    -- EndingGuidance.cat checks the clear and the choice sequence.
    let clear ← child c (← role ev "option" 2511 1478 (some 0))
    atSite ev (← earlier c clear) 7500 7985
    let orb ← child c (← branch c (← child c (← branch c clear false)) true)
    atSite ev orb 2511 1773
    if ev.certify && !RunMonitor.check ev.p ev.graph {
        goal := ← pos ev 2511 1773, keys := [1089], absent := some 13
        update := fun h _ _ _ => h, accept := fun _ => false } then invalid "orb without a Misae clear"
  | "5422:49" => if ev.certify then deferral ev else pure ()
  | "6444:392" =>
    let some (.routeFork a b) := n.routeGuidance | invalid "missing hallway destinations"
    hallwayFork ev n a b
  | _ => pure ()

end RouteGuidance

open RouteGuidance in
def routeGuidanceFindings (p : Program) (g : Solver.Graph) (c : Catalog)
    (book : Array Guide.Section) (table : Guide.Menus) (db : Corpus) (sectionId : Option String)
    (wanted : String → Bool := fun _ => true) (certify : Bool := true) : Array Finding := Id.run do
  let ev : RouteGuidance.Evidence := {p, graph := g, c, db, certify}
  let mut rows := EventCast.findings ev table sectionId wanted ++ EndingGuidance.findings ev table sectionId wanted
  if table.optionLinks.isSome then rows := rows ++ StoryFacts.findings ev sectionId wanted
  if certify && table.optionLinks.isSome && wanted "annotations" then
    if let .error (_,why) := Annotations.check ev table sectionId then
      rows := rows.push (finding "routeGuidance" "annotations" "ERROR" why none)
  if let some m := table.bindings.find? (·.scriptMenuId == scriptKey 420 279) then
    if certify && wanted m.parentId && sectionId.all (fun id => c.sectionsByNode[m.parentId]? == some id) then
      if let .error (_,why) := gamebook ev then
        rows := rows.push (finding "routeGuidance" m.parentId "ERROR" why none)
  if table.optionLinks.isSome then
    for m in table.bindings do
      if m.role == "live-choice" && wanted m.parentId &&
          sectionId.all (fun id => c.sectionsByNode[m.parentId]? == some id ||
            (m.scriptMenuId == "5422:49" && id == "public/apr-24")) then
        if let .error (status,why) := schoolMenu ev m then
          rows := rows.push (finding "routeGuidance" m.parentId status why none)
  for ch in book do
    let common := ch.edges.foldl (init := ({} : Std.HashSet String)) fun ids e =>
      if e.endingWitness.any (fun w => (sceneId w.scene).toOption == some 444)
      then ids.insert e.to else ids
    for n in ch.nodes do
      if certify && sectionId.all (· == ch.sectionId) && wanted n.id then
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
      match spec with
      | .routeFork .. =>
        unless table.bindings.any (fun m => m.parentId == n.id && m.scriptMenuId == "6444:392") do
          rows := rows.push (finding "routeGuidance" n.id "ERROR" "misplaced hallway fork" none)
      | .sequence ending => rows := pushReport rows wanted n.id (fun _ => sequence ev n ending)
      | .encounter help meet alt =>
        rows := pushReport rows wanted n.id (fun _ => encounter ev n help meet alt false)
      | .conditionalEntry via => rows := pushReport rows wanted n.id (fun _ => conditionalEntry ev n via)
  return rows

end Clannad.Verify
