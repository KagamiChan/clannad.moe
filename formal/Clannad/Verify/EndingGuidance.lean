import Clannad.Baseball
import Clannad.Verify.GuidanceEvidence
import Clannad.Verify.GuidanceDispatch

namespace Clannad.Verify.RouteGuidance

/-- Bind one physical occurrence without relying on a sampled history. -/
def directSite (ev : Evidence) (n : Guide.Node) (k : Cursor)
    (pick : Option Nat := none) : Check Observation := do
  let card ← one ((sitesFor ev.c n.id).filter (·.site.cursor == k)) s!"binding at {n.id}"
  unless card.prior.isNone && card.excludedChoices.isEmpty &&
      (match pick with
       | some i => card.site.action == some (.choose i)
       | none => card.site.action.all (· == .advance)) do
    invalid s!"unexpected action or history at {n.id}"
  return card.site

def dispatch (ev : Evidence) (k : Cursor) (pick : Option Nat) (flags : List (Nat × Int))
    (g : GuidanceDispatch.Goal) (ks : List Cursor := []) : Check Unit := do
  unless ev.certify do return
  unless GuidanceDispatch.check ev.p k pick (flags.map fun (i,v) => (⟨.f,i⟩,v)) ks g do
    invalid s!"automatic dispatch failed at {k.scene}:{k.pc} for {pick} with {flags}"

end Clannad.Verify.RouteGuidance

namespace Clannad.Verify.RouteGuidance.EndingGuidance

private def optionAt (ev : Evidence) (menu : Guide.Node) (index : Nat) : Check Guide.Node := do
  one ((adjacent ev.c menu).filter fun n =>
    (ev.c.goals[n.id]?.getD #[]).any (·.action == some (.choose index))) s!"choice {index} at {menu.id}"

private def earlierChoices (c : Catalog) (f : Guide.ConditionFormula) : Check (Array Guide.Node) := do
  let .all items := f | invalid "expected a conjunction of choices"
  items.filterMapM fun t => do
    let .picked ref := t | return none
    return some (← resolve c ref)

/-- SubEvent proves that either answer preserves the story up to 426:490
and that the solo case reaches 444:164. Check the approach and the two
exits here. F17 can be loaded from a save, so split on equality to one
rather than assuming that it is binary. -/
def baseballGate (ev : Evidence) (table : Guide.Menus) : Check Unit := do
  let c := ev.c
  let live := table.bindings.filter fun m => m.scriptMenuId == "0426:271" && m.role == "live-choice"
  let cards ← live.mapM fun m => do
    let some n := c.nodes[m.parentId]? | invalid "missing hallway question"
    atSite ev n 426 271
    return n
  let solo ← one (cards.filter (·.scriptScopes.isSome)) "solo hallway"
  let game ← one (cards.filter (·.scriptScopes.isNone)) "gunfight hallway"
  let guard : Guide.ScriptGuard := {scene := "seen0425.ss", line := 27, taken := true}
  let scopes := solo.scriptScopes.getD #[]
  unless !scopes.isEmpty && scopes.all (·.contains guard) do invalid "missing solo guard"
  let mei ← role ev "condition" 426 490
  atSite ev (← earlier c mei) 423 1344
  let loss ← child c (← optionAt ev solo 0)
  atSite ev loss 444 164
  unless loss.endingKind == some .bad do invalid "wrong solo ending"
  for (menu,dst) in [(solo,loss),(game,mei)] do
    for i in [0,1] do
      unless (← child c (← optionAt ev menu i)).id == dst.id do invalid s!"wrong exit at {menu.id}"
  let fight ← child c (← branch c mei false)
  atSite ev fight 426 515
  atSite ev (← earlier c fight) 425 558
  let joined ← branch c fight true
  let draw ← child c joined
  atSite ev draw 426 515
  unless (draw.scriptPoints.getD #[]).any (fun o =>
      o.line == 515 && o.conjunct == some 1 && o.ifConjuncts == some #[0,2]) do
    invalid "incorrect gunfight draw condition"
  atSite ev (← earlier c draw) 425 2218
  atSite ev (← child c (← branch c draw true)) 426 862
  let bad ← child c (← branch c mei true)
  atSite ev bad 444 77
  for arm in ((adjacent c fight).filter (·.id != joined.id)).push (← branch c draw false) do
    unless (← child c arm).id == bad.id do invalid "wrong gunfight fallback"
  for b in [true,false] do
    unless (← child c (← branch c bad b)).endingKind == some .bad do invalid "missing common bad ending"
  dispatch ev (← pos ev 426 15) none [] {dst := {cursor := ⟨426,105⟩}, action := .choose 0}
  unless (← pos ev 426 490) == ⟨426,217⟩ &&
      (ev.p.fetch ⟨426,217⟩).map Instr.op == some (.test (.bin .eq (.read ⟨.f,17⟩) (.lit 1)) 225) &&
      FlagBits.audit (fun k => k.bank == .f && [838,839,844].contains k.index) ev.p do
    invalid "invalid Mei or gunfight gate"
  let fail : GuidanceDispatch.Goal := {dst := {cursor := ⟨444,0⟩}, via := some {cursor := ⟨426,358⟩}}
  let play : GuidanceDispatch.Goal := {dst := {cursor := ⟨428,0⟩}, via := some {cursor := ⟨426,355⟩}}
  dispatch ev ⟨426,218⟩ none [] fail
  for a in [0,1] do
    for b in [0,1] do
      for d in [0,1] do
        dispatch ev ⟨426,225⟩ none [(838,a),(839,b),(844,d)]
          (if a == 1 && b == 1 && d == 0 then play else fail)
  dispatch ev ⟨444,0⟩ none [] {dst := {cursor := ⟨444,76⟩}}

/-- Bind the two roster questions to all five ending observations.
Require an ordered, single-run witness for every leaf in addition to
the universal VM law. The courtyard bit matters only on cancellation. -/
private def baseballOutcomes (ev : Evidence) : Check Unit := do
  if ev.certify && !Baseball.check ev.p then invalid "baseball VM contract failed"
  let c := ev.c
  let start ← role ev "option" 428 10
  let gate ← role ev "condition" 429 674
  for fuko in [false,true] do
    let first ← branch c gate fuko
    let next ← child c first
    atSite ev next 429 924
    for yoshino in [false,true] do
      let r : Baseball.Roster := ⟨yoshino,fuko⟩
      let second ← branch c next (!yoshino)
      let dst ← child c second
      if r.cancel then atSite ev dst 429 2050
      for zero in (if r.cancel then [false,true] else [false]) do
        let last ← if r.cancel then child c (← branch c dst zero) else pure dst
        if r.exit.scene == 9999 then
          atSite ev last 9999 1002
          atSite ev last 9999 1012
          unless last.endingKind == some .good do invalid "wrong baseball win"
        else
          let o ← one (c.goals[last.id]?.getD #[]) "baseball ending observation"
          unless last.endingKind == some .bad && o.cursor == r.exit do
            invalid s!"wrong baseball exit at {last.id}"
          -- The catalog conjoins the gunfight scope with each local guard.
          -- F838 is one on entry and the VM frame preserves it through the match.
          let some (guard,taken) := o.scope | invalid s!"missing baseball scope at {last.id}"
          let slot := if r.cancel then 0 else 851
          for v in (if r.cancel then [0,1] else [1,2] : List Int) do
            let regs : Store := [(⟨.f,838⟩,1),(⟨.f,slot⟩,v)]
            let expected := if r.cancel then (v == 0) == zero else v == r.deficit
            unless (EventNecessity.eval regs.lookup guard).any (fun n => ((n != 0) == taken) == expected) do
              invalid s!"wrong baseball scope at {last.id}"
        witness ev #[start.id,first.id,second.id] #[last.id]

private def baseball (ev : Evidence) (table : Guide.Menus) : Check String := do
  if ev.certify then baseballGate ev table
  let c := ev.c
  let first ← role ev "selection" 428 867
  let recruit ← parent c first
  let met ← parent c (← parent c recruit)
  let watch ← earlier c met
  atSite ev watch 1418 288 (some 1)
  atSite ev recruit 428 604 (some 0)
  let second ← role ev "selection" 428 1261
  let helped ← parent c second
  let help ← earlier c helped
  atSite ev help 7100 270 (some 0)
  for arm in [met,helped] do
    let missed ← sibling c arm
    unless missed.includesSkipped == some true && (← earlier c missed).id == (← sibling c (← earlier c arm)).id do
      invalid s!"missing refusal or skipped question at {missed.id}"
  required ev #[watch.id,recruit.id] first none #[[128]]
  required ev #[help.id] second none #[[610]]
  baseballOutcomes ev
  return "checked invitations, substitutions, all five endings and first-grant accounting"

/-- A single physical question has two dates. The April 20 library visit
forces the lunch choice, which prevents the earlier reference-room visit. -/
private def forbidden (ev : Evidence) (table : Guide.Menus) : Check String := do
  let c := ev.c
  let menu ← role ev "selection" 423 621
  let gate ← parent c (← parent c menu)
  let some formula := gate.conditionFormula | invalid "missing Forbidden Route requirements"
  let .all parts := formula | invalid "missing joint prerequisites"
  let pair ← one (parts.filterMap fun t => match t with
    | .any items => some items
    | _ => none) "reference-room alternatives"
  let dates ← earlierChoices c (.all pair)
  let day18 ← role ev "selection" 418 371
  let day19 ← role ev "selection" 419 369
  let onDay := fun (day : Guide.Node) => one (dates.filter fun n =>
    c.sectionsByNode[n.id]? == c.sectionsByNode[day.id]?) s!"reference room on the date of {day.id}"
  let later ← onDay day19
  atSite ev (← onDay day18) 5418 320 (some 0)
  atSite ev later 5418 320 (some 0)
  let library ← role ev "option" 418 371 (some 0)
  let visit ← role ev "condition" 420 60
  let lunch ← earlier c visit
  atSite ev lunch 4418 1027 (some 0)
  let leave ← child c (← branch c visit true)
  let leaveChoice ← optionAt ev leave 0
  unless (← earlierChoices c formula).any (·.id == leaveChoice.id) do invalid "missing April 20 library exit"
  let revisit ← parent c (← parent c (← parent c later))
  let room ← parent c revisit
  atSite ev room 419 369 (some 2)
  let some info := table.nodeAvailability[gate.id]? | invalid "missing drama club availability"
  let .all #[.picked help,.not (.picked rest)] := info.availability | invalid "expected drama club and classroom exclusion"
  atSite ev (← resolve c help) 416 1170 (some 0)
  atSite ev (← resolve c rest) 417 1923 (some 0)
  required ev #[library.id,lunch.id,room.id,later.id] menu none #[[3,405,500,501]]
  let finish ← optionAt ev menu 0
  let ending ← child c finish
  atSite ev ending 666 568
  witness ev #[finish.id] #[ending.id]
  return "checked the library and lunch on April 18, the April 19 visit and the final answer"

/-- The four recaps and May 7 answer share one VM test. Replay both sides
and rule out bypassing any step on the way to Kyou's ending. -/
private def confession (ev : Evidence) : Check String := do
  let c := ev.c
  let menu ← role ev "selection" 3507 607
  let run ← optionAt ev menu 0
  let walk ← sibling c run
  let bad ← child c walk
  atSite ev bad 444 164
  let mut test ← child c run
  let mut steps := #[]
  for _ in [:4] do
    let failed ← one ((adjacent c test).filter fun n =>
      (adjacent c n).any (·.id == bad.id)) s!"failed check at {test.id}"
    let passed ← sibling c failed
    let choice ← earlier c passed
    unless (← parent c choice).id == (← earlier c test).id do invalid s!"wrong earlier question at {test.id}"
    steps := steps.push choice
    test ← child c passed
  let good ← child c (← branch c test false)
  atSite ev test 3514 4252
  atSite ev good 3514 4270
  steps := steps.push run
  let start ← pos ev 3507 607
  for (choice,i) in [(run,0),(walk,1)] do
    unless (← directSite ev choice start (some i)) == {cursor := start, action := some (.choose i)} do
      invalid "unexpected May 7 choice scope"
  let ran : FreshFlag := {
    index := 313, writer := (· == ⟨3507,249⟩), jumps := true
    terminal := fun k => (k.scene == 3507 && k.pc > 249) ||
      (3508 ≤ k.scene && k.scene ≤ 3514) || k.scene == 444
    helper := fun sc => [9078,9079,9999].contains sc }
  if ev.certify && !(ran.check ev.p && !ran.terminal start && !ran.helper start.scene &&
      FlagBits.audit (fun k => k.bank == .f && [308,309,310,312].contains k.index) ev.p) then
    invalid "invalid May 7 flag domain"
  let fail ← directSite ev bad (← pos ev 444 164)
  let pass ← directSite ev test (← pos ev 3514 4252)
  -- These five flags identify the Fujibayashi card at the shared title return.
  let scope := [314,512,513,307,321].map fun k => (k,(0 : Int))
  -- Independently certify physical failure without any presentation assumptions.
  let physical : Observation := {cursor := fail.cursor}
  for k in [313,308,309,310,312] do
    let answer := if k == 313 then 1 else 0
    dispatch ev start (some answer) [(k,0)] {dst := physical, avoid := some pass.cursor}
  dispatch ev start (some 1) ((313,0)::scope) {dst := fail, avoid := some pass.cursor}
  for mask in [:16] do
    let bits := [308,309,310,312].enum.map fun (i,k) => (k,truth (mask.testBit i))
    let (dst,other) := if mask == 15 then (pass,fail) else (fail,pass)
    dispatch ev start (some 0) (if mask == 15 then bits else bits ++ scope) {dst, avoid := some other.cursor}
  required ev (steps.map (·.id)) good none #[[308,309,310,312,313]]
  witness ev #[walk.id] #[bad.id]
  witness ev #[run.id] #[bad.id]
  let checkpoints ← states ev 3507 607
  let prior := steps.pop
  let mut seen := #[]
  for cp in checkpoints do
    let eligible := prior.all (picked c cp)
    seen := seen.push eligible
    let _ ← reach ev (← choose ev cp walk) bad
    let _ ← reach ev (← choose ev cp run) (if eligible then test else bad)
  unless seen.contains true && seen.contains false do gap "need both passing and failing histories"
  return s!"checked both May 7 choices on {checkpoints.size} histories of the four earlier decisions"

private def kappei (ev : Evidence) : Check String := do
  let c := ev.c
  let ask ← role ev "selection" 420 115
  let group ← one ((ask.comment.bind (·.optionGroups)).getD #[]) "Yoshino invitation"
  let #[follow,stay,help] ← group.choices.mapM (fun a => resolve c a.choiceRef)
    | invalid "expected three choices before the lodging decision"
  let good ← role ev "quit" 7600 9707
  let orb ← role ev "option" 7600 9695
  let gate ← role ev "condition" 424 1509
  let some f := gate.conditionFormula | invalid "missing route requirements"
  let source ← pos ev 7600 235
  let resume ← one ((← earlierChoices c f).filter fun n =>
    (c.goals[n.id]?.getD #[]).any fun o => o.cursor == source && o.action == some (.choose 0))
    "April 21 answer in Kappei's entry requirements"
  let steps := #[follow.id,stay.id,help.id,resume.id]
  required ev steps good none #[[610,320]]
  witness ev steps #[orb.id] #[] true
  let recap ← role ev "condition" 7600 7563
  let find ← parent c recap
  let leave ← sibling c find
  atSite ev find 7600 3293 (some 1)
  let declined ← branch c recap false
  unless (← earlier c declined).id == (← sibling c help).id && declined.includesSkipped == some true do
    invalid "the negative lodging result must include a skipped request"
  let loss ← child c declined
  let alternative ← child c leave
  for option in [follow,stay,help] do
    let skip ← sibling c option
    let menu ← parent c skip
    let shared := (menu.endingExclusions.getD #[]).filter fun e =>
      menu.kind == "selection" && e.choiceId == some skip.id && e.«when».isNone
    let own := (skip.endingExclusions.getD #[]).filter fun e => e.choiceId.isNone && e.«when».isNone
    let ex ← one (own ++ shared) s!"closing choices at {skip.id}"
    unless ex.excludedTargets.map (·.nodeId) == #[good.id] &&
        ex.reachableTargets.size == 2 && [loss,alternative].all (fun n =>
          ex.reachableTargets.any (·.nodeId == n.id)) do invalid s!"wrong lodging endings at {skip.id}"
    witness ev #[skip.id,find.id] #[loss.id]
    witness ev #[skip.id,leave.id] #[alternative.id]
  return "checked the April 20 sequence, the April 21 prerequisite, the orb and both lodging decisions after each exit"

/-- The player can come from the library or leave the Yoshino conversation
at any of three points. Check each answer against its actual continuation. -/
private def cat (ev : Evidence) : Check String := do
  let c := ev.c
  let menu ← role ev "selection" 2511 1478
  let source ← earlier c (← parent c (← parent c menu))
  atSite ev source 7500 786
  let visit ← role ev "selection" 7500 626
  unless (adjacent c source true).all (fun n => (adjacent c n true).any (·.id == visit.id)) do
    invalid "wrong source of the cat event"
  let spoke ← parent c visit
  let recap ← parent c spoke
  let talk ← earlier c spoke
  atSite ev talk 418 636 (some 0)
  let hall ← earlier c recap
  let check ← parent c (← parent c hall)
  let some f := check.conditionFormula | invalid "missing hallway conversations"
  let #[first,second] ← earlierChoices c f | invalid "expected two hallway conversations"
  let help ← optionAt ev menu 0
  let clear ← child c help
  atSite ev (← earlier c clear) 7500 7985
  unless clear.persistentGuard.bind (·.flag) == some 13 do invalid "missing Misae clear"
  let unclaimed ← child c (← branch c clear false)
  let some (.not (.flag 31)) := unclaimed.conditionFormula | invalid "missing Misae orb guard"
  let orb ← child c (← branch c unclaimed true)
  atSite ev orb 2511 1773
  let dst ← directSite ev visit (← pos ev 7500 626)
  let arrivals := adjacent c recap true
  unless arrivals.size == 4 do invalid "unexpected approach to Misae's room"
  let mut approaches := #[]
  -- The submenus return to April 20 immediately after the corresponding call.
  for (scene,line,index,caller,flags) in
      [(4420,427,0,some 24,[(410,(0 : Int))]),(420,115,1,none,[]),
       (7100,56,0,some 43,[(610,0)]),(7100,270,1,some 43,[(610,0)])] do
    let opt ← role ev "option" scene line (some index)
    unless arrivals.any (·.id == opt.id) do invalid s!"missing approach from {opt.id}"
    let start ← pos ev scene line
    unless (← directSite ev opt start (some index)) == {cursor := start, action := some (.choose index)} do
      invalid s!"unexpected approach scope at {opt.id}"
    if let some pc := caller then
      unless (ev.p.fetch ⟨420,pc⟩).map Instr.op == some (.call scene 0) do invalid "wrong April 20 call"
    dispatch ev start (some index) ((632,1)::flags) {dst}
      (caller.toList.map fun pc => ⟨420,pc+1⟩)
    approaches := approaches.push (scene,line,opt)
  required ev #[first.id,second.id,talk.id,help.id] orb none #[[630,631,632,634]]
  for (scene,line,opt) in approaches do
    let prefixes ← states ev scene line
    let some cp := prefixes.find? (fun cp => flag cp.path.state 632) | gap s!"no eligible approach from {opt.id}"
    let _ ← reach ev (← choose ev cp opt) visit
  return "checked the three hallway conversations, all four April 20 approaches and the guarded orb award"

/-- The embrace removes the April 25 call. In this branch only the two
earlier calls can increment F126, and a separate failure can still end the run. -/
private def hallway (ev : Evidence) : Check String := do
  let c := ev.c
  let menu ← role ev "selection" 6424 651
  let embrace ← optionAt ev menu 1
  let fork ← role ev "selection" 6426 542
  let ask ← optionAt ev fork 1
  let ex ← one (menu.endingExclusions.getD #[]) "embrace exclusion"
  let other ← one (fork.endingExclusions.getD #[]) "hallway exclusion"
  unless ex.choiceId == some embrace.id && other.choiceId == some ask.id &&
      ex.reachableTargets == other.reachableTargets && ex.excludedTargets == other.excludedTargets do
    invalid "the embrace and hallway decision must exclude the same ending"
  let good ← resolve c (← one ex.reachableTargets "reachable ending")
  let special ← resolve c (← one ex.excludedTargets "excluded ending")
  atSite ev special 1518 1081
  atSite ev good 1518 1106
  unless good.endingKind == some .good && special.endingKind == some .«true» do
    invalid "incorrect ending types for the hallway decisions"
  let arms := adjacent c good true
  let calls ← arms.mapM (earlier c)
  let first ← role ev "option" 6423 1113 (some 0)
  let second ← role ev "option" 6424 77 (some 0)
  unless calls.size == 2 && [first,second].all (fun n => calls.any (·.id == n.id)) do
    invalid "expected the two earlier hallway calls"
  let loss ← one ((← arms.mapM fun arm => do child c (← sibling c arm)).filter
    (·.endingKind == some .bad)) "bad ending after missing both calls"
  atSite ev loss 1517 261
  let late ← role ev "option" 6425 1102 (some 0)
  let prank ← child c late
  atSite ev prank 6425 1110
  let guardCard ← role ev "condition" 6425 668
  unless (← earlier c guardCard).id == menu.id do invalid "wrong April 24 question"
  let skipped ← child c (← branch c guardCard false)
  atSite ev skipped 6426 10
  let stayed ← branch c guardCard true
  unless (← earlier c stayed).id == (← sibling c embrace).id && stayed.includesSkipped == some true do
    invalid "the April 25 branch must also admit a skipped embrace question"
  let left ← sibling c ask
  let nagisa ← child c left
  let fuko ← child c ask
  atSite ev nagisa 6426 562
  atSite ev fuko 6444 470
  dispatch ev (← pos ev 6425 668) none [(136,1)] {dst := ← directSite ev skipped (← pos ev 6426 10)}
  let prompt ← pos ev 6426 542
  for (choice,i) in [(left,0),(ask,1)] do
    unless (← directSite ev choice prompt (some i)) == {cursor := prompt, action := some (.choose i)} do
      invalid "unexpected hallway choice scope"
  let turn ← directSite ev nagisa (← pos ev 6426 562)
  dispatch ev prompt (some 0) [] {dst := {cursor := turn.cursor}}
  dispatch ev prompt (some 0) [(128,1)] {dst := turn}
  dispatch ev prompt (some 1) [] {dst := ← directSite ev fuko (← pos ev 6444 470)}
  let lost ← directSite ev loss (← pos ev 1517 261)
  let won ← directSite ev good (← pos ev 1518 1106)
  for dst in [lost,won] do
    unless (ev.p.fetch dst.cursor).map Instr.op == some .returnmenu do invalid "missing ending return"
  -- F145 latches failure. F146 distinguishes the special card at the same return.
  let finish ← pos ev 1517 200
  let latch : FreshFlag := {
    index := 145, writer := (· == ⟨1517,75⟩), jumps := true
    terminal := fun k => (k.scene == 1517 && k.pc > 75) || k.scene == 1518
    helper := fun sc => [9600,9999].contains sc }
  if ev.certify && !(latch.check ev.p && !latch.terminal finish && !latch.helper finish.scene) then
    invalid "invalid hallway failure latch"
  for count in [0,1,2] do
    for (a,b) in [(0,0),(1,0),(0,1),(1,1)] do
      let flags : List (Nat × Int) := [(136,1),(126,count),(144,a),(147,b)]
      if count == 0 || a == 1 || b == 1 then
        dispatch ev finish none flags {dst := lost}
      else
        dispatch ev finish none ((145,0)::flags) {dst := {cursor := won.cursor}}
        dispatch ev finish none ((145,0)::(146,0)::flags) {dst := won}
  required ev #[embrace.id] fork none #[[136]]
  let mut skips := 0
  for cp in ← states ev 6425 668 do
    if picked c cp embrace then
      let _ ← reach ev cp.path.state skipped
      skips := skips + 1
  unless skips > 0 do gap "no April 25 history following the embrace"
  for cp in ← states ev 6426 542 do
    let _ ← reach ev (← choose ev cp left) nagisa
    let _ ← reach ev (← choose ev cp ask) fuko
  let mut outcomes : Array Nat := #[]
  for cp in ← states ev 1517 200 do
    let s := cp.path.state
    unless flag s 136 do continue
    let count := (calls.filter (picked c cp)).size
    unless picked c cp embrace && !picked c cp late && s.regs.read ⟨.f,126⟩ == count do
      invalid s!"incorrect hallway history on trace {cp.hit.trace}"
    let bad := count == 0 || flag s 144 || flag s 147
    let endState ← advanceTo ev s (fun t => (t.cursor.bind (ev.p.fetch ·)).any
      fun i => i.op == .returnmenu) good.id
    let expected := if bad then loss else good
    unless matchesCard c expected.id endState .advance cp.memory do
      invalid s!"incorrect ending after {count} calls on trace {cp.hit.trace}"
    unless flag s 144 || flag s 147 do outcomes := outcomes.push count
  unless [0,1,2].all outcomes.contains do gap "need zero, one and two calls without a separate failure"
  return s!"checked both April 26 routes, {skips} April 25 skips and the ending with zero, one and two hallway calls"

def findings (ev : Evidence) (table : Guide.Menus) (sectionId : Option String)
    (wanted : String → Bool := fun _ => true) : Array Finding := Id.run do
  unless table.optionLinks.isSome do return #[]
  let chapter := sectionId.bind (ev.c.chapters[·]?)
  let includes := fun (scene line : Nat) =>
    chapter.all fun ch => ch.nodes.any fun n =>
      (n.scriptPoints.getD #[]).any fun p => p.line == line && (sceneId p.scene).toOption == some scene
  let mut rows := #[]
  if chapter.all (·.route == "gunfight") then
    rows := pushReport rows wanted "endings/baseball" (fun _ => (baseball ev table))
  if includes 423 619 then
    rows := pushReport rows wanted "endings/forbidden" (fun _ => (forbidden ev table))
  if chapter.all (·.route == "fujibayashi") then
    rows := pushReport rows wanted "endings/confession" (fun _ => (confession ev))
  if chapter.all (·.route == "kappei") || includes 420 142 then
    rows := pushReport rows wanted "endings/lodging" (fun _ => (kappei ev))
  if chapter.all (·.route == "tomoyo") || includes 420 142 || includes 418 604 then
    rows := pushReport rows wanted "endings/cat" (fun _ => (cat ev))
  if chapter.all (·.route == "fuuko") || includes 6424 643 || includes 6425 668 || includes 6426 535 then
    rows := pushReport rows wanted "endings/hallway" (fun _ => (hallway ev))
  return rows

end Clannad.Verify.RouteGuidance.EndingGuidance
