import Clannad.Generated.Program
import Clannad.Verify.Worklist

namespace Clannad.Verify
open Generated

/-- Rebase a Kotomi certificate on the optional menu in seen4508. Both
answers rejoin before the ending without changing affection. -/
private def stillReaches (p : Program) (c : Catalog) (cert : Certificate) : Bool := Id.run do
  let .ok menu := atLine p 4508 286 | return false
  let .ok goal := atLine p 4800 377 | return false
  let some start := replay p {names := cert.names} cert.history | return false
  let mut s := start
  let mut cut := 0
  for a in cert.actions do
    if s.cursor == some menu then
      let .choose i := a | return false
      let src := if i == 0 then "kotomi_0760" else "kotomi_0770"
      let dst := if i == 0 then "kotomi_0770" else "kotomi_0760"
      let localCert := {cert with
        history := cert.history ++ cert.actions.take cut
        actions := cert.actions.drop cut}
      let some left := transition p s a | return false
      let some right := transition p s (.choose (1-i)) | return false
      let some tape := suffixTape p left localCert.actions.tail | return false
      let tape := completeTape p right tape
      let impression := eventTargets "Impression"
      -- Deliberately restore an ending-only target. Both replay paths must
      -- reject the witnessed sequence even when its endpoint matches.
      let endingOnly := {c with goals := c.goals.insert "kotomi_0650" c.goals["kotomi_0950"]!}
      let choices : Array Guide.GroupChoice := #[⟨"-", ⟨"kotomi", src⟩⟩]
      let some prefixState := replayStart p cert.names localCert.history false | return false
      return checkEndpoints p c src "kotomi_0950" localCert &&
        checkEndpoints p endingOnly src "kotomi_0650" localCert &&
        !checkOptionGroup p endingOnly choices impression localCert &&
        !checkOptionGroupFrom p endingOnly choices impression cert.names prefixState
          localCert.actions cert.target &&
        (runInputs p tape goal 100000 {} left).isSome &&
        (runInputs p tape goal 100000 {} right).isSome &&
        !checkBadgeExit p c dst dst #[src] (routeTargets "kotomi") localCert
    let some t := transition p s a | return false
    s := t
    cut := cut+1
  return false

def badgeTests (sections : Array Guide.Section) (table : Guide.Menus) (db : Corpus) : IO Unit := do
  let c ← IO.ofExcept (catalog program sections table)
  let tasks := sections.flatMap (badgeTasks program c)
  let proved ← replayProofs program tasks db
  let rows := sections.flatMap (badgeFindings · proved)
  unless rows.size == 325 && proved.contains ("badge","apr18_0340:exit:fuko") &&
      rows.all (·.status == "PASS") do
    throw (IO.userError s!"unexpected badge results: {(rows.filter (·.status != "PASS")).map (·.id)}")
  -- Reuse the choice witness to test a downstream condition badge at seen4420:485.
  let witness ← IO.ofExcept (extract db program proved[("badge","apr20_0140:exit:yukine")]!)
  let check := fun catalog => checkBadgeExit program catalog "apr20_0150" "apr20_0140"
    #["apr20_0130"] (routeTargets "yukine") witness
  let #[site] := c.goals["apr20_0150"]! | throw (IO.userError "expected one Kotomi condition")
  let some (test,true) := site.scope | throw (IO.userError "expected a taken Kotomi condition")
  let missed := {c with goals := c.goals.insert "apr20_0150" #[{site with scope := some (test,false)}]}
  unless check c && !check missed do
    throw (IO.userError "Yukine exit must observe the badged condition after the parent choice")
  let ch := c.chapters[c.sectionsByNode["apr18_0400"]!]!
  let change := fun (id : String) (badges : Array Guide.Badge) =>
    {ch with nodes := ch.nodes.map fun n => if n.id == id then {n with routeBadges := badges} else n}
  let enter : Guide.Badge := ⟨"right","enter","kotomi"⟩
  let leave := {enter with effect := "exit"}
  let error := fun book id => (badgeFindings book proved).any fun f => f.id == id && f.status == "ERROR"
  unless error (change "apr18_0350" #[]) "apr18_0330:missing-enter:fuko" do
    throw (IO.userError "missing positive Fuko badge accepted")
  unless error (change "apr18_0310" #[leave]) "apr18_0290:missing-enter:fuko" do
    throw (IO.userError "three-option menu accepted without a Fuko enter badge")
  let after := c.chapters[c.sectionsByNode["after_story_1690"]!]!
  for key in #["fuko","kouko"] do
    let restored := {after with nodes := after.nodes.map fun n =>
      if n.id == "after_story_1690" then
        {n with routeBadges := n.routeBadges.push ⟨"left","exit",key⟩}
      else if n.id == "after_story_1700" then
        {n with routeBadges := n.routeBadges.push ⟨"right","enter",key⟩}
      else n}
    let ids := #[s!"after_story_1690:exit:{key}",s!"after_story_1700:enter:{key}"]
    let added := (badgeTasks program c restored).filter (ids.contains ·.key.2)
    let replayed ← replayProofs program added db
    unless added.size == 2 && ids.all (fun id => (badgeFindings restored replayed).any
        (fun f => f.id == id && f.status == "EVIDENCE_GAP")) do
      throw (IO.userError s!"already-collected bypass accepted for {key}")
  for b in #[enter,leave] do
    unless error (change "apr18_0400" #[enter,b]) "apr18_0400:enter:kotomi" do
      throw (IO.userError "duplicate or contradictory badge accepted")
  unless error (change "apr18_0400" #[{enter with key := "unknown"}]) "apr18_0400:enter:unknown" do
    throw (IO.userError "unknown badge accepted")
  unless error (change "apr18_0400" #[leave]) "apr18_0390:exit:kotomi" &&
      error (change "apr18_0410" #[enter]) "apr18_0390:enter:kotomi" do
    throw (IO.userError "uniform menu badges accepted")
  let flipped := change "apr18_0410" #[enter]
  let inverted := (badgeTasks program c flipped).filter (·.key.2 == "apr18_0410:enter:kotomi")
  -- Supply a genuine ending witness even if the inverted pair has no index hit.
  let cert ← IO.ofExcept (extract db program proved[("badge","apr18_0400:enter:kotomi")]!)
  let checked ← replayProofs program inverted db
  unless inverted.size == 1 && !inverted.any (·.accepts cert) &&
      (badgeFindings flipped checked).any (fun f =>
        f.id == "apr18_0410:enter:kotomi" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "inverted Kotomi badge accepted")
  unless (db.jumps[("kotomi_0700","kotomi_0950")]?.getD #[]).any (fun hit =>
      (extract db program hit).toOption.any (stillReaches program c)) do
    throw (IO.userError "expected a surviving Kotomi ending without an exit or affection gain")
  -- OptionGroup event-contribution and role verification + negative controls.
  let ogTasks := sections.flatMap (optionGroupTasks program c)
  let ogProved ← replayProofs program ogTasks db
  let ogRows := sections.flatMap (optionGroupFindings program c · db ogProved)
  let ogContribRows := ogRows.filter (·.kind == "optionGroup")
  let ogRoleRows := ogRows.filter (·.kind == "optionGroupRole")
  unless ogContribRows.size == 103 && ogRoleRows.size == 14 && ogRows.all (·.status == "PASS") do
    throw (IO.userError s!"unexpected optionGroup results: contrib={ogContribRows.size}, role={ogRoleRows.size}, failed={(ogRows.filter (·.status != "PASS")).map (fun f => s!"{f.kind}:{f.id}({f.status}:{f.message})")}")
  -- Keep the real school save and cut the replay before Tomoyo's appearance.
  let key := ("optionGroup", "nagisa_0300/0:Graduation")
  let some tomoyo := ogTasks.find? (·.key == key) | throw (IO.userError "missing Tomoyo task")
  let hit := ogProved[key]!
  let cert ← IO.ofExcept (extract db program hit)
  let early ← IO.ofExcept (extract db program {hit with stop := hit.start + 1})
  let other ← IO.ofExcept (extract db program ogProved[("optionGroup","nagisa_0300/1:Graduation")]!)
  unless tomoyo.accepts cert && !tomoyo.accepts early && !tomoyo.accepts other do
    throw (IO.userError "Graduation must witness the claimed guest after the ceremony starts")
  let some start := replayStart program cert.names cert.history false
    | throw (IO.userError "missing Graduation history")
  let some checkFrom := tomoyo.acceptsFrom | throw (IO.userError "missing Graduation replay checker")
  let missingSave := {start with choices := {start.choices with loaded := none}}
  if checkFrom cert.names missingSave cert.actions cert.target then
    throw (IO.userError "Graduation accepted without the inherited school choices")
  let apr23 := c.chapters[c.sectionsByNode["apr23_1100"]!]!
  let setGroups := fun (ch : Guide.Section) (nodeId : String) (groups : Array Guide.OptionGroup) =>
    {ch with nodes := ch.nodes.map fun n =>
      if n.id == nodeId then
        {n with comment := n.comment.map fun cm => {cm with optionGroups := some groups}}
      else n}
  let origApr23Groups := ((apr23.nodes.find? (·.id == "apr23_1100")).bind (·.comment) |>.bind (·.optionGroups)).getD #[]
  let g0 := origApr23Groups[0]!
  let g1 := origApr23Groups[1]!
  -- Negative control 1: flip apr23_1100[0] (apr23_1110, Basketball+Graduation) to Baseball.
  let baseballFlags := #[false, false, false, false, false, false, true, false]
  let flippedG0 := setGroups apr23 "apr23_1100" #[{g0 with events := baseballFlags, graduationGuest := none, eventRoles := none}, g1]
  let flippedG0Tasks := (optionGroupTasks program c flippedG0).filter (·.key.2 == "apr23_1100/0:Baseball")
  let g0Cert ← IO.ofExcept (extract db program ogProved[("optionGroup", "apr23_1100/0:Basketball")]!)
  let flippedG0Proved ← replayProofs program flippedG0Tasks db
  unless flippedG0Tasks.size == 1 &&
      !checkOptionGroup program c g0.choices (eventTargets "Baseball") g0Cert &&
      (optionGroupFindings program c flippedG0 db flippedG0Proved).any (fun f =>
        f.id == "apr23_1100/0:Baseball" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "flipped apr23_1100[0] to Baseball was accepted")
  -- Negative control 2: flip apr23_1100[1] (apr23_1120, Baseball) to Basketball and Graduation.
  let bballGradFlags := #[false, false, true, false, false, false, false, true]
  let flippedG1 := setGroups apr23 "apr23_1100" #[g0, {g1 with events := bballGradFlags, graduationGuest := some .tomoyo, eventRoles := none}]
  let flippedG1Tasks := (optionGroupTasks program c flippedG1).filter fun t =>
    t.key.2 == "apr23_1100/1:Basketball" || t.key.2 == "apr23_1100/1:Graduation"
  let flippedG1Proved ← replayProofs program flippedG1Tasks db
  unless flippedG1Tasks.size == 2 &&
      #["apr23_1100/1:Basketball", "apr23_1100/1:Graduation"].all (fun id =>
        (optionGroupFindings program c flippedG1 db flippedG1Proved).any (fun f =>
          f.id == id && f.status == "EVIDENCE_GAP")) do
    throw (IO.userError "flipped apr23_1100[1] to Basketball/Graduation was accepted")
  -- Negative control 3: point kotomi_0020[0] (Impression) choiceRef to an incompatible branch (apr23_1120).
  let kotomi := c.chapters[c.sectionsByNode["kotomi_0020"]!]!
  let origKotomiGroups := ((kotomi.nodes.find? (·.id == "kotomi_0020")).bind (·.comment) |>.bind (·.optionGroups)).getD #[]
  let kg0 := origKotomiGroups[0]!
  let badChoiceGroup := {kg0 with choices := #[⟨"-", ⟨"public/apr-23", "apr23_1120"⟩⟩]}
  let badKotomi := setGroups kotomi "kotomi_0020" #[badChoiceGroup]
  let badKotomiTasks := (optionGroupTasks program c badKotomi).filter (·.key.2 == "kotomi_0020/0:Impression")
  let kg0Cert ← IO.ofExcept (extract db program ogProved[("optionGroup", "kotomi_0020/0:Impression")]!)
  let badKotomiProved ← replayProofs program badKotomiTasks db
  unless badKotomiTasks.size == 1 &&
      !checkOptionGroup program c badChoiceGroup.choices (eventTargets "Impression") kg0Cert &&
      (optionGroupFindings program c badKotomi db badKotomiProved).any (fun f =>
        f.id == "kotomi_0020/0:Impression" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "incompatible choiceRef in kotomi_0020[0] was accepted")
  -- A genuine Impression witness for another menu must not transfer to this card.
  let borrowed := {kg0 with choices := #[⟨"-", ⟨"kotomi", "kotomi_0270"⟩⟩]}
  let wrongCard := setGroups kotomi "kotomi_0020" #[borrowed]
  let donor ← IO.ofExcept (extract db program ogProved[("optionGroup", "kotomi_0250/0:Impression")]!)
  let some task := (optionGroupTasks program c wrongCard).find? (·.key.2 == "kotomi_0020/0:Impression")
    | throw (IO.userError "missing wrong-card Impression task")
  let some cached := task.acceptsFrom | throw (IO.userError "missing cached Impression checker")
  let some donorStart := replayStart program donor.names donor.history false
    | throw (IO.userError "missing Impression history")
  unless checkOptionGroup program c borrowed.choices (eventTargets "Impression") donor &&
      !task.accepts donor && !cached donor.names donorStart donor.actions donor.target do
    throw (IO.userError "kotomi_0020 reused the Impression witness from kotomi_0250")
  -- This choice reaches the good ending after the affection check has already run.
  let optional := {kg0 with choices := #[⟨"-", ⟨"kotomi", "kotomi_0760"⟩⟩]}
  let unchanged := setGroups kotomi "kotomi_0020" #[optional]
  let optionalTasks := (optionGroupTasks program c unchanged).filter (·.key.2 == "kotomi_0020/0:Impression")
  let optionalProved ← replayProofs program optionalTasks db
  unless optionalTasks.size == 1 && (optionGroupFindings program c unchanged db optionalProved).any
      (fun f => f.id == "kotomi_0020/0:Impression" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "kotomi_0760 was credited for reaching the ending without raising affection")
  -- Negative control 4: invalid choice.style sequences (unknown style, single '+', multi ending '+', multi starting '-').
  let ogError := fun ch id => (optionGroupFindings program c ch db ogProved).any fun f => f.id == id && f.status == "ERROR"
  for badStyle in #["?", "+"] do
    let badChoices := #[{g0.choices[0]! with style := badStyle}]
    let badCh := setGroups apr23 "apr23_1100" #[{g0 with choices := badChoices}, g1]
    unless ogError badCh "apr23_1100/0" &&
        !checkOptionGroup program c badChoices (eventTargets "Basketball") g0Cert do
      throw (IO.userError s!"invalid single-choice style '{badStyle}' was accepted")
  -- Mutate a two-choice group with a checked witness independent of Graduation.
  let apr15 := c.chapters[c.sectionsByNode["apr15_0170"]!]!
  let some pair := (optionGroupClaims apr15).find? (·.nodeId == "apr15_0170")
    | throw (IO.userError "missing two-choice group")
  let pairCert ← IO.ofExcept (extract db program ogProved[("optionGroup", "apr15_0170/0:Baseball")]!)
  for (s0, s1) in #[("+", "+"), ("-", "-")] do
    let badChoices := #[{pair.group.choices[0]! with style := s0}, {pair.group.choices[1]! with style := s1}]
    let badCh := setGroups apr15 "apr15_0170" #[{pair.group with choices := badChoices}]
    unless ogError badCh "apr15_0170/0" &&
        !checkOptionGroup program c badChoices (eventTargets "Baseball") pairCert do
      throw (IO.userError s!"invalid multi-choice styles ({s0}, {s1}) were accepted")
  -- Negative control 5: empty or wrong-length group.events vector.
  for badEvents in #[Array.mkArray 8 false, Array.mkArray 7 true] do
    let badCh := setGroups apr23 "apr23_1100" #[{g0 with events := badEvents}, g1]
    unless ogError badCh "apr23_1100/0" do
      throw (IO.userError s!"invalid group.events (size={badEvents.size}) was accepted")
  -- Negative control 6: wrong Graduation guest metadata on apr15_0170[0] (tomoyo -> twins).
  let wrongGuestCh := setGroups apr15 "apr15_0170" #[{pair.group with graduationGuest := some .twins}]
  let wrongGuestTasks := (optionGroupTasks program c wrongGuestCh).filter (·.key.2 == "apr15_0170/0:Graduation")
  let wrongGuestProved ← replayProofs program wrongGuestTasks db
  unless wrongGuestTasks.size == 2 &&
      (optionGroupFindings program c wrongGuestCh db wrongGuestProved).any (fun f =>
        f.id == "apr15_0170/0:Graduation" && (f.status == "ERROR" || f.status == "EVIDENCE_GAP")) do
    throw (IO.userError "wrong graduationGuest (twins) on apr15_0170[0] was accepted")
  -- Negative control 7: false required role on bypassable groups apr19_0230[0] and nagisa_0300[1].
  let apr19 := c.chapters[c.sectionsByNode["apr19_0230"]!]!
  let some apr19Claim := (optionGroupClaims apr19).find? (·.nodeId == "apr19_0230")
    | throw (IO.userError "missing apr19_0230 group")
  let falseReqApr19 := setGroups apr19 "apr19_0230"
    #[{apr19Claim.group with eventRoles := some #[⟨"64HIT", .required, none⟩]}]
  unless (optionGroupFindings program c falseReqApr19 db ogProved).any (fun f =>
      f.kind == "optionGroupRole" && f.id == "apr19_0230/0:64HIT" && f.status == "ERROR") do
    throw (IO.userError "false required role on bypassable apr19_0230[0] was accepted")
  let nagisa := c.chapters[c.sectionsByNode["nagisa_0300"]!]!
  let origNagisaGroups := ((nagisa.nodes.find? (·.id == "nagisa_0300")).bind (·.comment) |>.bind (·.optionGroups)).getD #[]
  let ng0 := origNagisaGroups[0]!
  let ng1 := origNagisaGroups[1]!
  let falseReqNagisa := setGroups nagisa "nagisa_0300"
    #[ng0, {ng1 with eventRoles := some #[⟨"Graduation", .required, none⟩]}]
  unless (optionGroupFindings program c falseReqNagisa db ogProved).any (fun f =>
      f.kind == "optionGroupRole" && f.id == "nagisa_0300/1:Graduation" && f.status == "ERROR") do
    throw (IO.userError "false required role on bypassable nagisa_0300[1] was accepted")
  -- Negative control 8: coexisting but unrelated Graduation guest on apr15_0290[0] (misae -> tomoyo).
  let some misaeClaim := (optionGroupClaims apr15).find? (·.nodeId == "apr15_0290")
    | throw (IO.userError "missing apr15_0290 group")
  let unrelatedGuestCh := setGroups apr15 "apr15_0290" #[{misaeClaim.group with graduationGuest := some .tomoyo}]
  let unrelatedGuestTasks := (optionGroupTasks program c unrelatedGuestCh).filter (·.key.2 == "apr15_0290/0:Graduation")
  let unrelatedGuestProved ← replayProofs program unrelatedGuestTasks db
  unless unrelatedGuestTasks.size == 1 &&
      (optionGroupFindings program c unrelatedGuestCh db unrelatedGuestProved).any (fun f =>
        f.kind == "optionGroup" && f.id == "apr15_0290/0:Graduation" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "unrelated coexisting graduationGuest (tomoyo) on apr15_0290[0] was accepted")
  -- Negative control 9: required Graduation role must not pass without a checked optionGroupRole witness.
  let withoutGradRole := ogProved.erase ("optionGroupRole", "apr15_0170/0:Graduation")
  unless (optionGroupFindings program c apr15 db withoutGradRole).any (fun f =>
      f.kind == "optionGroupRole" && f.id == "apr15_0170/0:Graduation" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "required Graduation role on apr15_0170[0] passed without a checked witness")
  -- Negative control 10: a route-ending choice (apr15_0260[0], whose sibling exits Nagisa route
  -- without reaching graduationStart and leaves Tomoyo's flags unchanged) must NOT be accepted as
  -- guest-specific attribution evidence (confirming graduationChoiceAffectsGuest rejects `none`).
  let some nagisaEntryClaim := (optionGroupClaims apr15).find? (·.nodeId == "apr15_0260")
    | throw (IO.userError "missing apr15_0260 group")
  let routeEndingGuestCh := setGroups apr15 "apr15_0260"
    #[{nagisaEntryClaim.group with graduationGuest := some .tomoyo}]
  let routeEndingTasks := (optionGroupTasks program c routeEndingGuestCh).filter
    (·.key.2 == "apr15_0260/0:Graduation")
  let routeEndingProved ← replayProofs program routeEndingTasks db
  unless routeEndingTasks.size == 1 &&
      !routeEndingTasks.any (·.accepts cert) &&
      (optionGroupFindings program c routeEndingGuestCh db routeEndingProved).any (fun f =>
        f.kind == "optionGroup" && f.id == "apr15_0260/0:Graduation" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "route-ending choice apr15_0260[0] was accepted as Tomoyo graduation guest attribution")

end Clannad.Verify
