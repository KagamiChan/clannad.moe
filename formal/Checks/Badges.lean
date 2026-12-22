import Clannad.Generated.Program
import Clannad.Verify.Worklist

namespace Clannad.Verify
open Generated

/-- Rebase a Kotomi certificate on the optional menu in seen4508. Both
answers rejoin before the ending, so neither can establish an exit. -/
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
      return checkEndpoints p c src "kotomi_0950" localCert &&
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
    throw (IO.userError "no rejected exit with a surviving Kotomi ending")

end Clannad.Verify
