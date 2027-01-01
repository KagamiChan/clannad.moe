import Clannad.Basketball
import Clannad.YukineCast
import Clannad.CastDispatch
import Clannad.Verify.GuidanceEvidence

namespace Clannad.Verify.RouteGuidance.EventCast

/-- Fix subsequent inputs by position and visit count, using only runs that
reached the candidate test. No register or inherited flag is synthesized. -/
private def tapes (db : Corpus) (gate : String) : Array InputTape := Id.run do
  let mut result := #[]
  for i in db.cardTraces[gate]?.getD #[] do
    let mut tape : InputTape := {}
    for row in db.observations[i]! do
      match row with
      | .enter _ => tape := {}
      | .input p a => tape := tape.insert p ((tape[p]?.getD #[]).push a)
      | .cards _ ids _ => if ids.contains gate then result := result.push tape
      | _ => pure ()
  return result

open CastDispatch

private def site (ev : Evidence) (n : Guide.Node) : Check Cursor := do
  return (← one (ev.c.goals[n.id]?.getD #[]) s!"physical binding for {n.id}").cursor

private def nomination (ev : Evidence) (n : Guide.Node) (q : Plan) : Check Unit := do
  unless checkChoice ev.p (← site ev n) q do
    invalid s!"uncertified cast dispatch from {n.id}"

/-- The storage guard reads the same encounter flag as the recovery gate.
Both condition cards must refer to the menu offered on recovery. -/
def checkRestoration (ev : Evidence) (table : Guide.Menus) (lunch offered : Guide.Node)
    (sectionId : Option String := none) : Check Unit := do
  let sources := [← role ev "condition" 423 711, lunch]
  for source in sources do
    if sectionId.isSome && ev.c.sectionsByNode[source.id]? != sectionId then continue
    let some spec := table.nodeAvailability[source.id]? | invalid "missing recovery condition"
    unless spec.restoreCandidate == some offered.id do invalid "wrong recovery target"
    let #[guard] := spec.guards | invalid "expected one encounter guard"
    unless guard.scope.isNone && guard.source == {
      scene := "seen5424.ss", line := 587, taken := true, disjunct := some 0
    } && (sourceGuard ev.p guard.source).toOption == some (flagTest 507,true) do
      invalid "wrong recovery flag"
  for (id,spec) in table.nodeAvailability do
    if spec.restoreCandidate.isSome && !sources.any (·.id == id) then invalid "unexpected recovery source"

/-- An earlier exit makes Nagisa ineligible unless the spell actually
selected her. Tomoyo takes priority even when the April 22 menu was skipped. -/
private def spell (ev : Evidence) (table : Guide.Menus) (links : Guide.OptionLinks)
    (sectionId : Option String) : Check String := do
  let c := ev.c
  let start ← resolve c links.Spell
  atSite ev start 5423 494
  unless start.eventMark == some "Spell" && links.Spell.sectionId == "public/apr-23" &&
      (c.chapters[links.Spell.sectionId]?.map (·.route)) == some "public" do
    invalid "wrong spell icon, day or route"
  let entry ← one (c.chapters.toArray.filter fun (_, ch) => ch.nodes.any fun n =>
    n.jumps.any fun j => j.kind == .transition && j.target.sectionId == links.FakeGF.sectionId)
    "candidate entry day"
  unless entry.1 == "public/apr-24" do invalid "wrong candidate entry day"
  atSite ev (← resolve c links.FakeGF) 7400 13
  let attempt ← parent c start
  let refuse ← sibling c attempt
  atSite ev attempt 5423 438 (some 0)
  atSite ev refuse 5423 438 (some 1)
  let some ch := c.chapters[links.FakeGF.sectionId]? | invalid "missing candidate chapter"
  let recover ← one (ch.nodes.filter (fun n => n.conditionFormula matches some (.observed _))) "recovery guard"
  let some (.observed r) := recover.conditionFormula | invalid "missing spell observation"
  let nagisa ← resolve c r
  unless recover.conditionRef == some r do invalid "candidate recovery refers to a different encounter"
  atSite ev nagisa 5423 752
  let leave ← earlier c (← parent c recover)
  atSite ev leave 6421 104 (some 0)
  let offered ← child c (← branch c recover true)
  let blocked ← child c (← branch c recover false)
  atSite ev offered 7400 682
  checkRestoration ev table (← parent c (← parent c recover)) offered sectionId
  atSite ev blocked 7400 1068
  let meeting ← earlier c (← parent c nagisa)
  atSite ev meeting 415 1796 (some 0)
  let fallback ← parent c (← parent c nagisa)
  let failed ← one ((adjacent c fallback true).filter (·.includesSkipped != some true)) "priority fallback"
  let test ← parent c failed
  let high ← branch c test true
  let tomoyo ← child c high
  atSite ev tomoyo 5423 648
  atSite ev (← earlier c high) 2422 265 (some 0)
  atSite ev (← earlier c (← parent c test)) 2418 697 (some 0)
  unless high.includesSkipped == some true do invalid "skipping the later question must preserve priority"
  let initial ← parent c (← parent c test)
  let miss ← branch c initial false
  unless miss.includesSkipped == some true && (← child c miss).id == fallback.id do
    invalid "missing fallback when the judo question is skipped"
  let dorm ← child c (← branch c fallback false)
  let met ← branch c dorm true
  atSite ev (← earlier c met) 418 636 (some 0)
  let misae ← child c met
  let twins ← child c (← branch c dorm false)
  atSite ev misae 5423 811
  atSite ev twins 5423 1012
  let prelude ← branch c (← child c start) true
  atSite ev (← earlier c prelude) 1418 288 (some 1)
  let fuko ← child c prelude
  atSite ev fuko 5423 524
  let encounters ← [start,fuko,tomoyo,nagisa,misae,twins].mapM fun n => do
    pure (← site ev n,n)
  let gate ← pos ev 7400 673
  if ev.certify then
    unless checkFlags ev.p [214,507] do invalid "nonbinary spell flag"
    nomination ev attempt (.fork (.bin .and (flagTest 209) (flagTest 214 0))
      (.hit (← site ev tomoyo)) (.fork (flagTest 2) (.hit (← site ev nagisa)) .unclaimed))
    unless CastDispatch.check ev.p gate (.fork (.bin .and (flagTest 10) (flagTest 507 0))
        (.hit (← site ev blocked)) (.hit (← site ev offered))) do
      invalid "uncertified recovery dispatch"
    unless YukineCast.check ev.p (YukineCast.spellRules ++ YukineCast.girlfriendRules) &&
        YukineCast.writers ev.p do invalid "uncertified spell or fake-girlfriend priority"
  required ev #[meeting.id] offered none #[[2]]
  let girlfriend ← role ev "option" 7400 1058
  witness ev #[leave.id,attempt.id,nagisa.id,offered.id] #[girlfriend.id]
  let inputs := tapes ev.db recover.id
  let mut seen := #[]
  let mut pairs := 0
  for cp in ← states ev 5423 438 do
    let s := cp.path.state
    let tried ← choose ev cp attempt
    let outcome := YukineCast.spellPlan.predict s.regs
    let mut current := tried
    for cursor in outcome.encounters do
      let some n := encounters.lookup cursor | invalid "missing spell encounter binding"
      current ← reach ev current n
    unless flag s 2 && flag s 10 do continue
    let first := outcome.result == some (509,1)
    let skipped ← choose ev cp refuse
    for tape in inputs do
      let on := runInputs ev.p tape gate ev.graph.nodes.size {} tried
      let off := runInputs ev.p tape gate ev.graph.nodes.size {} skipped
      if on.isNone && off.isNone then continue
      let (some on,some off) := (on,off)
        | invalid s!"asymmetric recovery reachability on trace {cp.hit.trace}"
      unless flag on 10 && flag off 10 && flag on 509 == first && flag on 507 != first &&
          !flag off 507 && !flag off 509 do invalid s!"incorrect spell outcome on trace {cp.hit.trace}"
      let _ ← reach ev on (if first then blocked else offered)
      let _ ← reach ev off blocked
      seen := seen.push first
      pairs := pairs + 1
  unless seen.contains true && seen.contains false do gap "need both recovery and priority lockout with the same later inputs"
  return s!"checked {pairs} paired spell continuations after the exit, including both eligibility outcomes"

/-- The storage nomination is a separate decision from the encounter it produces. -/
private def storage (ev : Evidence) (links : Guide.OptionLinks) : Check String := do
  let c := ev.c
  let room ← resolve c links.Storage
  atSite ev room 5424 215
  unless room.eventMark == some "Spell" do invalid "wrong storage icon"
  let split ← role ev "condition" 5424 587
  let some (.any #[.observed spell,.picked help]) := split.conditionFormula
    | invalid "missing Furukawa alternatives"
  unless split.conditionRef == some spell do invalid "wrong Furukawa encounter"
  atSite ev (← resolve c spell) 5423 752
  atSite ev (← resolve c help) 416 1170 (some 0)
  let name ← parent c split
  let offer ← parent c name
  let met ← earlier c (← parent c offer)
  atSite ev met 415 1796 (some 0)
  atSite ev name 5424 581 (some 0)
  let nagisa ← child c (← branch c split true)
  let akio ← child c (← branch c split false)
  atSite ev nagisa 5424 882
  atSite ev akio 5424 1269
  let special ← role ev "option" 5424 1890
  let version ← parent c (← parent c special)
  let source ← earlier c version
  atSite ev source 3423 290
  let standard ← child c (← sibling c (← parent c special))
  atSite ev standard 5424 2169
  let shared ← parent c (← parent c version)
  let twins ← earlier c shared
  atSite ev twins 5423 1012
  let backup ← child c (← branch c shared false)
  atSite ev backup 5424 1362
  let kyou ← parent c shared
  atSite ev kyou 5424 1718 (some 0)
  let tomoyo ← role ev "condition" 5424 1375
  atSite ev (← earlier c tomoyo) 5423 648
  atSite ev (← parent c tomoyo) 5424 1369 (some 0)
  atSite ev (← child c (← branch c tomoyo true)) 5424 1712
  unless (← child c (← branch c tomoyo false)).id == backup.id do
    invalid "missing Tomoyo substitution"
  let menu ← role ev "selection" 5424 1283
  let fuko ← one ((adjacent c menu).filter fun n => (adjacent c n).any (·.id == backup.id)) "substitution"
  let watched ← earlier c (← parent c menu)
  atSite ev watched 1418 288 (some 1)
  atSite ev fuko 5424 1283 (some 0)
  if ev.certify then
    unless checkFlags ev.p [508] do invalid "nonbinary storage flag"
    nomination ev name (.fork (.bin .or (flagTest 507) (flagTest 8))
      (.hit (← site ev nagisa)) (.hit (← site ev akio)))
    let substitute := Plan.hit (← site ev backup)
    nomination ev kyou (.fork (flagTest 508 0) substitute
      (.fork (flagTest 306) (.hit (← site ev special)) (.hit (← site ev standard))))
    nomination ev fuko substitute
    unless YukineCast.check ev.p YukineCast.storageRules && YukineCast.writers ev.p do
      invalid "uncertified storage priority"

  required ev #[met.id] offer none #[[2]]
  for target in [nagisa,akio] do witness ev #[met.id,name.id] #[target.id]
  for cp in ← states ev 5424 581 do
    let s ← choose ev cp name
    let _ ← reach ev s (if flag s 507 || flag s 8 then nagisa else akio)

  for target in [standard,special] do
    required ev #[kyou.id] target none #[[]]
    witness ev #[twins.id,kyou.id] #[target.id] #[] true
  witness ev #[kyou.id] #[backup.id] #[twins.id]
  for cp in ← states ev 5424 1718 do
    let s ← choose ev cp kyou
    let _ ← reach ev s (if !flag s 508 then backup else if flag s 306 then special else standard)

  required ev #[watched.id] menu none #[[128]]
  witness ev #[watched.id,fuko.id] #[backup.id]
  for cp in ← states ev 5424 1283 do
    let _ ← reach ev (← choose ev cp fuko) backup
  return "checked both Furukawa outcomes, Fuko's substitute and the joint prerequisites for both twins' scenes"

/-- The five winnable lineups must bind the same partner at the recruitment
scene, at the formula and at the physical menu actually visited in the match. -/
private def shots (ev : Evidence) (table : Guide.Menus) : Check Unit := do
  let c := ev.c
  let m ← one (table.bindings.filter fun m => m.role == "live-choice" &&
    (c.nodes[m.parentId]?.bind (·.eventMark)) == some "Basketball") "last shot"
  let some shot := c.nodes[m.parentId]? | invalid "missing shot menu"
  let guardYes ← parent c shot
  let gate ← parent c guardYes
  let guardNo ← sibling c guardYes
  let goals := fun (n : Guide.Node) => c.goals[n.id]?.getD #[]
  unless Basketball.stages (goals gate) (goals guardYes) (goals guardNo) do
    invalid "winning and losing cards must partition the physical lineup tests"
  let some (.any terms) := gate.conditionFormula | invalid "missing roster"
  unless gate.conditionMatch == some (.stage guardYes.id) do invalid "the winning arm must open the shot menu"
  let search ← role ev "option" 6428 487
  let game ← role ev "option" 6430 955
  unless search.formulaRef.map (·.nodeId) == some gate.id do invalid "recruitment points at the wrong roster"
  let pass ← one ((adjacent c shot).filter fun n =>
    m.choices.any fun o => o.nodeId == some n.id && o.index == 0) "pass to teammate"
  let kouko ← child c pass
  atSite ev kouko 6444 773
  let missed ← child c (← branch c kouko false)
  let orb ← child c (← branch c kouko true)
  let koumura ← child c (← branch c orb false)
  atSite ev missed 6444 791
  atSite ev koumura 7300 666
  let mut outcomes := #[]
  let variants := m.variants.getD #[]
  let actual := gameMenus ev.p
  let partners := [("tomoyo",6428,1683),("yoshino",6430,1124),("misae",6428,4288),
    ("akio",6430,3289),("kyou",6428,2137)]
  unless terms.size == partners.length && variants.size == terms.size do invalid "incomplete roster"
  for (key,sc,line) in partners do
    let v ← one (variants.filter (·.id == key)) key
    let some n := c.nodes[v.partnerNodeId]? | invalid s!"missing partner {key}"
    atSite ev n sc line
    unless terms.any (fun t => match t with
        | .observed r => r.nodeId == n.id | _ => false) do invalid s!"{n.id} is not a winning partner"
    let menu ← one (actual.filter fun a => a.cursor.scene == 6430 && exactOptions a.choices v.choices) key
    let mut observed := false
    for i in ev.db.cardTraces[shot.id]?.getD #[] do
      let mut recruited := false
      let mut started := false
      for row in ev.db.observations[i]! do
        match row with
        | .enter _ =>
          recruited := false
          started := false
        | .cards _ ids _ =>
          if ids.contains game.id then started := true
          if ids.contains n.id then recruited := true
        | .input cursor _ =>
          if cursor == menu.cursor then
            unless started && recruited do invalid s!"{key} menu without {n.id} on trace {i}"
            observed := true
        | _ => pure ()
    unless observed do gap s!"missing last shot with {key}"
    -- Each partner has a separate physical menu for the pass.
    let checkpoints := ev.db.pool[menu.cursor]?.getD #[]
    if checkpoints.isEmpty then gap s!"missing pass checkpoint with {key}"
    for cp in checkpoints do
      let some sent := transition ev.p cp.path.state (.choose 0) | invalid s!"cannot pass to {key}"
      let atCheck ← reach ev sent kouko
      let met := flag atCheck 29
      let _ ← reach ev atCheck (if met then koumura else missed)
      outcomes := outcomes.push met
  unless outcomes.contains true && outcomes.contains false do gap "missing one ending after passing"
  return ()

/-- A full search may leave the team one player short. Resolve the fallback
from the recorded decisions, then follow the automatic VM sequence. -/
private def basketball (ev : Evidence) (table : Guide.Menus) : Check String := do
  let c := ev.c
  unless Basketball.check ev.p do invalid "uncertified basketball recruitment or match interval"
  shots ev table
  let yoshino ← role ev "option" 6430 1124
  let invited ← parent c yoshino
  let coach ← earlier c invited
  let hall ← parent c coach
  let look ← parent c hall
  atSite ev coach 6426 1216 (some 0)
  atSite ev look 6426 1191 (some 0)
  required ev #[look.id] hall none #[[]]
  let helped ← parent c (← parent c invited)
  let help ← earlier c helped
  atSite ev help 7100 270 (some 0)
  let nobody ← parent c (← parent c (← parent c helped))
  atSite ev nobody 6430 955
  required ev #[help.id,coach.id] yoshino none #[[610,829,830]]
  let akio ← role ev "option" 6430 3289
  let practiceArm ← sibling c (← parent c akio)
  let practice ← earlier c practiceArm
  let mei ← earlier c (← parent c akio)
  let nagisa ← child c practiceArm
  atSite ev practice 6428 578 (some 0)
  atSite ev mei 6428 578 (some 1)
  atSite ev nagisa 6430 3825
  let encounter ← role ev "condition" 6444 773
  let some (.any cases) := encounter.conditionFormula | invalid "missing Kouko prerequisites"
  unless cases.any (fun t => match t with
      | .all xs => xs.any (fun x => match x with
        | .not (.picked r) => r.nodeId == practice.id | _ => false)
      | _ => false) do invalid s!"missing practice exclusion at {encounter.id}"
  let picked := picked c
  let mut seen := #[]
  let mut total := 0
  for cp in ← states ev 6430 959 do
    let s := cp.path.state
    unless flag s 829 do continue
    let priority := picked cp help && picked cp coach
    let trained := picked cp practice
    if trained && flag s 29 then invalid s!"practice did not skip the bakery encounter on trace {cp.hit.trace}"
    -- The question itself can be absent. Only the explicit Mei answer
    -- brings in Akio. Nagisa also has a second entrance after the Akio test.
    let expected := if priority then yoshino else if picked cp mei then akio else nagisa
    let roster := #[yoshino,nagisa,akio]
    let arrived ← advanceTo ev s (fun t =>
      roster.any fun n => matchesCard c n.id t .advance cp.memory) expected.id
    unless matchesCard c expected.id arrived .advance cp.memory do
      invalid s!"wrong fallback on trace {cp.hit.trace}, expected {expected.id}"
    if expected.id == akio.id || trained then seen := seen.push expected.id
    total := total + 1
  unless [yoshino,nagisa,akio].all (fun n => seen.contains n.id) do
    gap "need all three substitutes, including Yoshino overriding practice"
  return s!"certified recruitment, vacancy, substitute priority and five partner menus, both outcomes after passing and {total} fallback decisions including practice"

/-- The saved April 22 conversation and recruiting Tomoyo are independent.
Misae has a separate invitation through Mei, so only assert sufficiency there. -/
private def guests (ev : Evidence) (links : Guide.OptionLinks) : Check String := do
  let c := ev.c
  let ceremony ← resolve c links.Graduation
  atSite ev ceremony 6800 18022
  let tomoyo ← role ev "option" 6800 18027
  let team ← parent c (← parent c tomoyo)
  let talked ← earlier c (← parent c team)
  atSite ev talked 6422 124 (some 0)
  atSite ev (← earlier c team) 6428 1683
  let next ← pos ev 6800 18030
  let present ← pos ev 6800 18027
  let mut pairs := #[]
  for cp in ← states ev 6800 18024 do
    let some history := cp.memory.loaded | gap "missing saved School Life choices"
    let met := history.any fun (s,i) =>
      (c.goals[talked.id]?.getD #[]).any fun o => s.cursor == some o.cursor && o.action == some (.choose i)
    let recruited := flag cp.path.state 826
    let stop ← advanceTo ev cp.path.state (fun s => s.cursor == some present || s.cursor == some next) tomoyo.id
    unless (stop.cursor == some present) == (met && recruited) do
      invalid s!"Tomoyo guest mismatch on trace {cp.hit.trace}"
    unless pairs.contains (met,recruited) do pairs := pairs.push (met,recruited)
  unless pairs.size == 4 do gap "need all four combinations of Tomoyo's conversation and recruitment"

  let offer ← role ev "selection" 6428 3798
  let talk ← earlier c (← parent c offer)
  let decline ← parent c (← parent c (← parent c offer))
  atSite ev talk 415 2196 (some 0)
  atSite ev decline 6428 3670 (some 1)
  required ev #[talk.id,decline.id] offer none #[[630]]
  let misae ← role ev "option" 6428 4288
  let accept ← parent c misae
  atSite ev accept 6428 3798 (some 0)
  witness ev #[talk.id,decline.id,accept.id] #[misae.id]
  let guest ← role ev "option" 6800 18290
  let mut joined := false
  for cp in ← states ev 6800 18288 do
    unless flag cp.path.state 833 do continue
    let _ ← reach ev cp.path.state guest
    if !flag cp.path.state 21 then joined := true
  unless joined do gap "no Misae attendance independent of the invitation through Mei"
  return "checked all four Tomoyo guest cases and the separate Misae invitation"

private def story (ev : Evidence) (links : Guide.OptionLinks) : Check String := do
  let some ch := ev.c.chapters[links.Graduation.sectionId]? | invalid "missing story"
  let path ← one (ch.nodes.flatMap fun n =>
    ((n.comment.bind (·.optionGroups)).getD #[]).filter fun g =>
      g.graduationGuest == some .koukoStory && g.choices.size > 1) "Yoshino story"
  let alt ← one ((path.eventRoles.getD #[]).filter (·.event == "Graduation")) "Kouko alternative"
  let some r := alt.bypass | invalid "missing school encounter"
  atSite ev (← resolve ev.c r) 6444 773
  unless alt.role == "alternative" && (ev.c.chapters[r.sectionId]?.map (·.route)) == some "nagisa" do
    invalid "wrong school encounter route or role"
  let recap ← one (ch.nodes.filter fun n => n.kind == "condition" &&
    (n.scriptPoints.getD #[]).any fun p => p.predicate == some
      {scene := "seen6800.ss", line := 18288, taken := true, conjunct := some 0, disjunct := some 1})
    "graduation school encounter"
  let some (.any #[.observed a, .observed b]) := ev.c.nodes[recap.id]?.bind (·.conditionFormula)
    | invalid "missing school encounter alternatives"
  let arms := #[(← resolve ev.c a).id, (← resolve ev.c b).id]
  for (sc, ln, taken) in [(6429, 22, true), (6729, 26, false)] do
    let gate ← role ev "condition" sc ln
    unless arms.contains (← branch ev.c gate taken).id do invalid "wrong school encounter arm"
  let choices := path.choices.map (·.choiceRef.nodeId)
  let orb ← role ev "option" 7100 4934
  -- Only the story flag is tracked. Both values of the school flag are
  -- explored, so a separate way to invite Kouko cannot satisfy this claim.
  required ev choices orb none #[[616]]
  let mut seen := #[]
  for cp in ← states ev 7100 1658 do
    let first ← resolve ev.c path.choices[0]!.choiceRef
    let _ ← reach ev (← choose ev cp first) (← parent ev.c (← resolve ev.c path.choices[1]!.choiceRef))
    seen := seen.push (flag cp.path.state 29)
  unless seen.contains true && seen.contains false do gap "need both School Life encounter histories"
  return "checked the ordered story choices for the orb independently of the school encounter"

private def combo (ev : Evidence) (links : Guide.OptionLinks) : Check String := do
  let target ← resolve ev.c links.«64HIT»
  atSite ev target 2511 747
  let some (.choices groups (some clear) _ _) := target.targetRule | invalid "missing combo clear"
  let some ch := ev.c.chapters[links.«64HIT».sectionId]? | invalid "missing combo chapter"
  let guardCard ← one (ch.nodes.filter fun n => n.persistentGuard.any fun g =>
    g.kind == "flag" && g.flag == some clear) "Koumura clear test"
  let lunch ← earlier ev.c (← parent ev.c guardCard)
  atSite ev lunch 2426 155 (some 1)
  unless groups.contains #[lunch.id] do invalid "lunch choice is missing from the combo"
  let bonus ← child ev.c (← branch ev.c guardCard true)
  atSite ev bonus 2511 1059
  witness ev #[lunch.id,guardCard.id] #[bonus.id]
  witness ev #[lunch.id,guardCard.id] #[(← branch ev.c guardCard false).id] #[bonus.id]
  return "checked Koumura's combo contribution with and without the prior clear"

private def master (ev : Evidence) (links : Guide.OptionLinks) : Check String := do
  let entry ← resolve ev.c links.Master
  atSite ev entry 1421 145
  let cur ← pos ev 1421 145
  unless (ev.p.fetch cur).map (·.op) == some (.call 1001 0) do
    invalid "wrong Fuko Master call site"
  unless links.Master.sectionId == "public/apr-21" &&
      (ev.c.chapters[links.Master.sectionId]?.map (·.route)) == some "public" &&
      (eventTargets "Master").contains entry.id do
    invalid "wrong Fuko Master day, route or target"
  return "checked Fuko Master option link against scene 1421:145 calling scene 1001"

def findings (ev : Evidence) (table : Guide.Menus) (sectionId : Option String)
    (wanted : String → Bool := fun _ => true) : Array Finding := Id.run do
  let some links := table.optionLinks | return #[]
  let chapter := sectionId.bind (ev.c.chapters[·]?)
  let groups := chapter.toArray.flatMap fun ch => ch.nodes.flatMap fun n =>
    (n.comment.bind (·.optionGroups)).getD #[]
  let mut rows := #[]
  if sectionId.all (fun s => s == links.Spell.sectionId || s == links.FakeGF.sectionId) ||
      groups.any (·.graduationGuest == some .schoolTransfer) then
    rows := pushReport rows wanted "cast/spell" (fun _ => (spell ev table links sectionId))
  if sectionId.all (fun s => s == links.Storage.sectionId || s == links.Spell.sectionId) ||
      groups.any (fun g => (g.participants.getD #[]).any (fun k => k == "nagisa" || k == "fuko")) then
    rows := pushReport rows wanted "cast/storage" (fun _ => (storage ev links))
  let team := chapter.all (fun ch => ch.nodes.any (·.eventMark == some "Basketball"))
  if team then rows := pushReport rows wanted "cast/basketball" (fun _ => (basketball ev table))
  if team || sectionId == some links.Graduation.sectionId then
    rows := pushReport rows wanted "cast/guests" (fun _ => (guests ev links))
  if sectionId.all (· == links.Graduation.sectionId) then
    rows := pushReport rows wanted "cast/story" (fun _ => (story ev links))
  if sectionId.all (· == links.«64HIT».sectionId) then
    rows := pushReport rows wanted "cast/combo" (fun _ => (combo ev links))
  if sectionId.all (· == links.Master.sectionId) then
    rows := pushReport rows wanted "cast/master" (fun _ => (master ev links))
  return rows

end Clannad.Verify.RouteGuidance.EventCast
