import Checks.Parallel
import Clannad.Generated.Program
import Clannad.Verify.RouteGuidance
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
      -- Both siblings reach Kotomi on this tape. A fabricated enter badge
      -- must fail even when given the genuine positive endpoint directly.
      let some ch := c.chapters["kotomi"]? | return false
      let forged := {ch with nodes := ch.nodes.map fun n =>
        if n.id == src then {n with routeBadges := #[⟨"right","enter","kotomi"⟩]} else n}
      let some task := (badgeTasks p c forged).find? (·.key.2 == s!"{src}:enter:kotomi") | return false
      let some cached := task.acceptsFrom | return false
      return checkBadgeReachable p c src (routeTargets "kotomi") localCert &&
        !task.accepts localCert && !cached cert.names prefixState localCert.actions cert.target &&
        checkEndpoints p c src "kotomi_0950" localCert &&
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

/-- Put a fork in front of an actual Graduation replay. Both siblings keep
Tomoyo's invitation, but the second returns to the title before the ceremony. -/
private def guestAttributionTests (c : Catalog) (s : State) : IO Unit := do
  let some pos := s.cursor | throw (IO.userError "missing ceremony cursor")
  let fork : Scene := ⟨9999, #[], .flat #[
    ⟨1, .menu ⟨.f,1089⟩ #[⟨2,none⟩,⟨3,none⟩]⟩,
    ⟨4, .test (.read ⟨.f,1089⟩) 3⟩,
    ⟨5, .returnmenu⟩, ⟨6, .jump pos.scene pos.pc⟩]⟩
  let p := {program with sceneTable := SceneTable.ofList (fork :: program.sceneList)}
  let before := {s with cursor := some ⟨9999,0⟩}
  let some left := transition p before (.choose 0) | throw (IO.userError "invalid ceremony fork")
  let some right := transition p before (.choose 1) | throw (IO.userError "invalid ceremony sibling")
  let without := {s with regs := s.regs.write ⟨.f,826⟩ 0}
  let compare := fun alt => guestDifference p c .tomoyo true left alt {} {}
  unless compare without && !compare right && !compare s do
    throw (IO.userError "guest attribution needs a completed ceremony with a changed invitation")
  let together := fun (st : State) => {st with regs := st.regs.write ⟨.f,14⟩ 1}
  if guestDifference p c .twins true (together left) (together without) {} {} then
    throw (IO.userError "Tomoyo's invitation was credited to the co-attending twins")

  -- Change the answer at the same fork. An unconditional invitation, or
  -- a second writer restoring it after the fork, must not get credit.
  let contrast := fun (first : Expr) (second : Op) => Id.run do
    let test : Scene := ⟨9999,#[],.flat #[
      ⟨1,.menu ⟨.f,1089⟩ #[⟨2,none⟩,⟨3,none⟩]⟩,
      ⟨4,.set ⟨.f,826⟩ first⟩, ⟨5,second⟩, ⟨6,.jump pos.scene pos.pc⟩]⟩
    let vm := {program with sceneTable := SceneTable.ofList (test :: program.sceneList)}
    let some yes := transition vm before (.choose 1) | return false
    let some no := transition vm before (.choose 0) | return false
    return guestDifference vm c .tomoyo true yes no {} {}
  let answer := Expr.read ⟨.f,1089⟩
  unless contrast answer (.go 3) && !contrast (.lit 1) (.go 3) &&
      !contrast answer (.set ⟨.f,826⟩ (.lit 1)) do
    throw (IO.userError "Graduation accepted identical attendance or a superseded invitation")

  -- A completed school run on each side is insufficient when both
  -- execute the final archive write. Use the two real save paths.
  let save : State := {cursor := some ⟨6514,351⟩}
  let skip : State := {cursor := some ⟨6514,368⟩}
  unless guestDifference program c .schoolTransfer false save skip {} {} &&
      !guestDifference program c .schoolTransfer false save save {} {} do
    throw (IO.userError "Graduation did not distinguish the school transfer milestone")

private def eventRequirementTests (sections : Array Guide.Section) (c : Catalog)
    (tasks : Array Task) (proved : Proved) (db : Corpus) : IO Unit := do
  let graph := (tags program sections c).graph program
  let groups := sections.flatMap optionGroupClaims
  let get := fun (node : String) => do
    let some claim := groups.find? (·.nodeId == node)
      | throw (IO.userError s!"missing event claim {node}")
    pure claim.group.choices
  let required := EventNecessity.check program graph c
  for (node, event) in #[("apr22_0120", "Baseball"), ("apr24_0780", "Master")] do
    let choices ← get node
    unless required choices event true && !required choices event false do
      throw (IO.userError s!"requirement at {node} must be conditional on visiting its menu")
  let pair ← get "apr15_0170"
  unless required pair "Graduation" false && !required pair.reverse "Graduation" false do
    throw (IO.userError "reversed Graduation choices accepted")
  if required (← get "apr19_0120") "64HIT" false then
    throw (IO.userError "64 HIT can bypass the April 19 menu")
  -- Removing the Koumura clear still permits the scene, but loses the final hit.
  let key := ("optionGroup", "tomoyo_0490/0:64HIT")
  let cert ← IO.ofExcept (extract db program proved[key]!)
  let some start := replayStart program cert.names cert.history false
    | throw (IO.userError "invalid combo prefix")
  let some check := (tasks.find? (·.key == key)).bind (·.acceptsFrom)
    | throw (IO.userError "missing combo task")
  let removeClear := fun (st : State) => {st with regs := st.regs.write ⟨.g,15⟩ 0}
  let short := {start with state := removeClear start.state}
  let target := removeClear cert.target
  unless checkOptionGroupFrom program c (← get "tomoyo_0490") (eventTargets "64HIT")
      cert.names short cert.actions target && !check cert.names short cert.actions target do
    throw (IO.userError "reaching the scene alone must not certify a 64 HIT requirement")

set_option compiler.extract_closed false in
/-- Fast in-memory negative controls for every `EventCast`, `EndingGuidance`, and
    `RouteGuidance` verifier branch against the already-indexed regression corpus. -/
private def routeGuidanceNegativeTests (sections : Array Guide.Section) (table : Guide.Menus)
    (c : Catalog) (graph : Solver.Graph) (db : Corpus) : IO Unit := do
  let base := routeGuidanceFindings program graph c sections table db none
  unless base.size == 17 && base.all (·.status == "PASS") do
    throw (IO.userError s!"unexpected routeGuidance baseline: count={base.size}, failed={(base.filter (·.status != "PASS")).map (·.id)}")
  let some links := table.optionLinks | throw (IO.userError "missing optionLinks")
  let expectReject (label id : String) (c' : Catalog) (secs' : Array Guide.Section)
      (tbl' : Guide.Menus) (sec : Option String) : IO Unit := do
    let rows := routeGuidanceFindings program graph c' secs' tbl' db sec (· == id)
    unless rows.any fun f => f.id == id && f.status == "ERROR" do
      throw (IO.userError s!"{label}: expected {id} to fail with ERROR, got {repr (rows.map fun f => (f.id, f.status))}")
  let mapNode (c0 : Catalog) (nodeId : String) (f : Guide.Node → Guide.Node) : Catalog :=
    match c0.nodes[nodeId]?, c0.sectionsByNode[nodeId]? with
    | some n, some sid =>
      match c0.chapters[sid]? with
      | some ch =>
        let n' := f n
        let ch' := {ch with nodes := ch.nodes.map fun x => if x.id == nodeId then n' else x}
        {c0 with nodes := c0.nodes.insert nodeId n', chapters := c0.chapters.insert sid ch'}
      | none => c0
    | _, _ => c0
  let findBySite (kind : String) (sc ln : Nat) : IO Guide.Node := do
    let .ok cur := atLine program sc ln | throw (IO.userError s!"missing script site {sc}:{ln}")
    let hits := c.nodes.toArray.filterMap fun (id, n) =>
      if n.kind == kind && (c.goals[id]?.getD #[]).any (·.cursor == cur) then some n else none
    let some hit := hits[0]? | throw (IO.userError s!"missing {kind} node at {sc}:{ln}")
    pure hit
  let childrenOf (nodeId : String) : Array Guide.Node :=
    match c.sectionsByNode[nodeId]?.bind (c.chapters[·]?) with
    | some ch => ch.edges.filterMap fun e => if e.fromId == nodeId then c.nodes[e.to]? else none
    | none => #[]

  -- EventCast: storage, basketball, guests, story, combo, master.
  expectReject "cast/storage wrong link" "cast/storage" c sections
    {table with optionLinks := some {links with Storage := links.Spell}}
    (some links.Spell.sectionId)
  let badBballTable := {table with bindings := table.bindings.map fun m =>
    if m.role == "live-choice" && (c.nodes[m.parentId]?.bind (·.eventMark)) == some "Basketball" then
      {m with variants := m.variants.map (·.pop)}
    else m}
  expectReject "cast/basketball dropped variant" "cast/basketball" c sections badBballTable
    (some "nagisa")
  expectReject "cast/guests wrong graduation link" "cast/guests" c sections
    {table with optionLinks := some {links with Graduation := links.Spell}}
    (some links.Spell.sectionId)
  let gradCh := c.chapters[links.Graduation.sectionId]!
  let some storyOwner := gradCh.nodes.find? (fun n =>
    ((n.comment.bind (·.optionGroups)).getD #[]).any fun g =>
      g.graduationGuest == some .koukoStory && g.choices.size > 1)
    | throw (IO.userError "missing koukoStory owner")
  let badStoryC := mapNode c storyOwner.id fun n =>
    {n with comment := n.comment.map fun cm =>
      {cm with optionGroups := cm.optionGroups.map fun gs => gs.map fun g =>
        if g.graduationGuest == some .koukoStory then
          {g with eventRoles := g.eventRoles.map fun rs => rs.map fun r =>
            {r with bypass := some links.Spell}}
        else g}}
  expectReject "cast/story wrong bypass" "cast/story" badStoryC sections table
    (some links.Graduation.sectionId)
  let badComboC := mapNode c links.«64HIT».nodeId fun n =>
    {n with targetRule := n.targetRule.map fun r => match r with
      | .choices gs (some clear) m p => .choices gs (some (clear + 1)) m p
      | other => other}
  expectReject "cast/combo wrong clear flag" "cast/combo" badComboC sections table
    (some links.«64HIT».sectionId)
  expectReject "cast/master wrong link (64HIT)" "cast/master" c sections
    {table with optionLinks := some {links with Master := links.«64HIT»}}
    (some links.«64HIT».sectionId)
  expectReject "cast/master wrong link (Spell)" "cast/master" c sections
    {table with optionLinks := some {links with Master := links.Spell}}
    (some links.Spell.sectionId)

  -- EndingGuidance: forbidden, confession, lodging, cat, hallway.
  expectReject "endings/forbidden missing availability" "endings/forbidden" c sections
    {table with nodeAvailability := {}} (some "public/apr-23")
  let confTest ← findBySite "condition" 3514 4252
  let badConfC := {c with goals := c.goals.insert confTest.id #[]}
  expectReject "endings/confession missing guard site" "endings/confession" badConfC sections table
    (some "fujibayashi")
  let kappeiRecap ← findBySite "condition" 7600 7563
  let some kappeiSkip := (childrenOf kappeiRecap.id).find? (·.includesSkipped == some true)
    | throw (IO.userError "missing kappei skipped arm")
  let badKappeiC := mapNode c kappeiSkip.id fun n => {n with includesSkipped := some false}
  expectReject "endings/lodging cleared includesSkipped" "endings/lodging" badKappeiC sections table
    (some "kappei")
  let catMenu ← findBySite "selection" 2511 1478
  let some catHelp := (childrenOf catMenu.id).find? fun n =>
      (c.goals[n.id]?.getD #[]).any (·.action == some (.choose 0))
    | throw (IO.userError "missing cat help option")
  let some catClear := (childrenOf catHelp.id)[0]?
    | throw (IO.userError "missing cat clear guard")
  let badCatC := mapNode c catClear.id fun n =>
    {n with persistentGuard := n.persistentGuard.map fun g => {g with flag := some 999}}
  expectReject "endings/cat wrong Misae clear flag" "endings/cat" badCatC sections table
    (some "tomoyo")
  let hallwayMenu ← findBySite "selection" 6424 651
  let badHallwayC := mapNode c hallwayMenu.id fun n => {n with endingExclusions := none}
  expectReject "endings/hallway missing endingExclusions" "endings/hallway" badHallwayC sections table
    (some "fuuko")

  -- RouteGuidance: encounter (both primary and alternative) and conditionalEntry.
  let badEncSections := sections.map fun ch =>
    {ch with nodes := ch.nodes.map fun n =>
      if n.id == "apr18_0290" then
        match n.routeGuidance with
        | some (.encounter help meet _) =>
          {n with routeGuidance := some (.encounter help meet ⟨"public/apr-17", "apr17_0450"⟩)}
        | other => {n with routeGuidance := other}
      else n}
  let badEncC := mapNode c "apr17_0450" fun n =>
    {n with comment := n.comment.map fun cm => {cm with optionGroups := some #[]}}
  expectReject "routeGuidance encounter primary" "apr18_0290" badEncC badEncSections table
    (some "public/apr-18")
  expectReject "routeGuidance encounter alternative" "apr17_0450" badEncC badEncSections table
    (some "public/apr-17")
  let badCondSections := sections.map fun ch =>
    {ch with nodes := ch.nodes.map fun n =>
      if n.id == "apr20_0270" then
        {n with routeGuidance := some (.conditionalEntry ⟨"public/apr-20", "apr20_0270"⟩)}
      else n}
  expectReject "routeGuidance conditionalEntry wrong via" "apr20_0270" c badCondSections table
    (some "public/apr-20")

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
  let inherited ← IO.ofExcept (extract db program proved[("badge","apr20_0150:enter:kotomi")]!)
  let checkEnter := fun catalog => checkBadgeEnter program catalog "apr20_0150" "apr20_0140"
    (routeTargets "kotomi") inherited
  unless checkEnter c && !checkEnter missed do
    throw (IO.userError "Kotomi enter must observe the scoped condition on the positive arm")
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
  -- OptionGroup event-contribution verification and negative controls.
  let ogTasks := sections.flatMap (optionGroupTasks program c)
  let ogProved ← replayProofs program ogTasks db
  let ogRows := sections.flatMap (optionGroupFindings program c · ogProved)
  unless ogRows.size == 103 && ogRows.all (·.status == "PASS") do
    throw (IO.userError s!"unexpected optionGroup results: count={ogRows.size}, failed={(ogRows.filter (·.status != "PASS")).map (·.id)}")
  unless (ogRows.filter (fun r => r.kind == "optionGroup" && r.id.endsWith ":Graduation")).size == 18 do
    throw (IO.userError "missing Graduation intervention row")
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
  guestAttributionTests c start.state
  let both ← IO.ofExcept (extract db program ogProved[("optionGroup","apr23_1100/0:Graduation")]!)
  let some pair := replay program {names := both.names} both.history
    | throw (IO.userError "missing Mei and Misae ceremony")
  let meiOnly := {pair with regs := pair.regs.write ⟨.f,21⟩ 0}
  let misaeOnly := {pair with regs := pair.regs.write ⟨.f,17⟩ 0}
  let neither := {meiOnly with regs := meiOnly.regs.write ⟨.f,17⟩ 0}
  let paired := fun alt => guestDifference program c .meiAndMisae true pair alt {} {}
  unless paired neither && !paired meiOnly && !paired misaeOnly do
    throw (IO.userError "the combined invitation must change both guests' attendance")
  eventRequirementTests sections c ogTasks ogProved db
  let some checkFrom := tomoyo.acceptsFrom | throw (IO.userError "missing Graduation replay checker")
  let missingSave := {start with choices := {start.choices with loaded := none}}
  if checkFrom cert.names missingSave cert.actions cert.target then
    throw (IO.userError "Graduation accepted without the inherited school choices")
  -- A positive guest replay must not retire the search for an
  -- independent invitation. Restrict this index to the positive trace.
  let role := ("optionGroupRole", "nagisa_0300/1:Graduation")
  let searches := ogTasks.filter (·.reportKey == role)
  let #[bypass] := searches | throw (IO.userError "missing Graduation bypass search")
  let positive := ogProved[("optionGroup", role.2)]!
  let limited := {db with jumps := db.jumps.map fun _ hs => hs.filter (·.trace == positive.trace)}
  let some source := ogTasks.find? (·.key == ("optionGroup", role.2))
    | throw (IO.userError "missing Graduation source")
  unless source.covered limited && !bypass.covered limited && !bypass.accepts other &&
      !bypass.plans.isEmpty && bypass.covered db do
    throw (IO.userError "positive and independent invitation searches must remain separate")
  -- Supply only a prefix at the start of the other ceremony. The
  -- ordinary gap search must complete and index the missing evidence.
  let alternate := ogProved[bypass.key]!
  let prefixCert ← IO.ofExcept (extract db program alternate)
  let some point := replayStart program prefixCert.names prefixCert.history false
    | throw (IO.userError "missing alternate ceremony checkpoint")
  let moves := prefixCert.history.foldl (fun ms a => Solver.push ms a) []
  let checkpoint : Checkpoint := ⟨⟨point.state, moves⟩, point.choices, alternate, []⟩
  let seed := {limited with titles := #[], newPoints := #[(point.state.cursor.get!, checkpoint)]}
  let idx := tags program sections c table
  let g := idx.graph program
  let expanded ← discoverEntries program g (Solver.callGraph program g) #[source, bypass] idx seed
      (Std.HashSet.ofList [role]) .checkpoint
  unless expanded.traces.size == seed.traces.size + 1 && bypass.covered expanded do
    throw (IO.userError "entry search failed to recover the missing Graduation bypass")
  let school := ogTasks.filter (·.reportKey == ("optionGroupRole", "after_story_0670/0:Graduation"))
  let #[first, second] := school | throw (IO.userError "expected one search per school history")
  let one := ogProved[first.key]!
  let single := {db with jumps := db.jumps.map fun _ hs => hs.filter (·.trace == one.trace)}
  unless first.covered single && !second.covered single && second.covered db do
    throw (IO.userError "one school history hid an uncovered alternative")
  let apr23 := c.chapters[c.sectionsByNode["apr23_1100"]!]!
  let setGroups := fun (ch : Guide.Section) (nodeId : String) (groups : Array Guide.OptionGroup) =>
    -- Mutants exercise one owner. Keep every group on it and resolve references
    -- against the original full catalog, as in the baseline above.
    {ch with nodes := (ch.nodes.filter (·.id == nodeId)).map fun n =>
      {n with comment := n.comment.map fun cm => {cm with optionGroups := some groups}}}
  let getGroup := fun (node : String) (idx : Nat) =>
    (((c.nodes[node]!.comment.bind (·.optionGroups)).getD #[])[idx]!)
  let rejectMetadata := fun (node : String) (event : String) (group : Guide.OptionGroup) => do
    let key := ("optionGroup", s!"{node}/0:{event}")
    let cert ← IO.ofExcept (extract db program ogProved[key]!)
    let chapter := c.chapters[c.sectionsByNode[node]!]!
    let changed := setGroups chapter node #[group]
    let some task := (optionGroupTasks program c changed).find? (·.key == key)
      | throw (IO.userError s!"missing event task at {node}")
    if task.accepts cert then throw (IO.userError s!"accepted incorrect event metadata at {node}")
  let tomoyoGroup := getGroup "apr15_0170" 0
  let unbound := setGroups c.chapters[c.sectionsByNode["apr15_0170"]!]! "apr15_0170"
    #[{tomoyoGroup with graduationGuest := none}]
  unless (optionGroupFindings program c unbound ogProved).any (fun r =>
      r.status == "ERROR" && r.message == "missing or extraneous Graduation effect") do
    throw (IO.userError "a replay masked a missing Graduation effect")
  rejectMetadata "apr15_0170" "Graduation" {tomoyoGroup with graduationGuest := some .twins}
  rejectMetadata "apr15_0170" "Baseball" {tomoyoGroup with participants := some #["fuko"]}
  rejectMetadata "apr15_0170" "Spell" {tomoyoGroup with spellScene := some "storage"}
  rejectMetadata "apr23_0240" "FakeGF" {getGroup "apr23_0240" 0 with sistersScene := some "standard"}
  rejectMetadata "apr23_1100" "Graduation" {getGroup "apr23_1100" 0 with appearances := some #["Graduation"]}
  let graph := (tags program sections c).graph program
  let rejectBypass := fun (catalog : Catalog) (node event : String) (via : Guide.Ref) => do
    let group := {getGroup node 0 with eventRoles := some #[⟨event,"alternative",some via⟩]}
    let changed := setGroups c.chapters[c.sectionsByNode[node]!]! node #[group]
    let checked ← replayProofs program (optionGroupTasks program catalog changed) db
    let rows := eventRoleFindings program graph catalog changed checked
    unless rows.any (fun f => f.id == s!"{node}/0:{event}" && f.status == "EVIDENCE_GAP") do
      throw (IO.userError s!"unrelated or incomplete bypass accepted for {node}")
  let invitation := c.nodes["nagisa_1660"]!
  let some (.any arms) := invitation.conditionFormula | throw (IO.userError "missing Kouko alternatives")
  let partialInvite := {invitation with conditionFormula := some (.any #[arms[1]!])}
  let partialCatalog := {c with nodes := c.nodes.insert invitation.id partialInvite}
  -- The three bypass mutations and guidance checks share only immutable inputs.
  let controls : Array (Unit → IO Unit) := #[
    fun _ => rejectBypass c "apr19_0120" "64HIT" ⟨"public/apr-17","apr17_0550"⟩,
    fun _ => rejectBypass c "nagisa_0830" "Graduation" ⟨"public/apr-23","apr23_1110"⟩,
    fun _ => rejectBypass partialCatalog "after_story_0670" "Graduation" ⟨"nagisa",invitation.id⟩,
    fun _ => routeGuidanceNegativeTests sections table c graph db
  ]
  discard <| runIndexed controls.size (Array.range controls.size) 4 fun i => controls[i]! ()
  let origApr23Groups := ((apr23.nodes.find? (·.id == "apr23_1100")).bind (·.comment) |>.bind (·.optionGroups)).getD #[]
  let g0 := origApr23Groups[0]!
  let g1 := origApr23Groups[1]!
  -- Negative control 1: flip apr23_1100[0] (apr23_1110, Basketball+Graduation) to Baseball.
  let baseballFlags := #[false, false, false, false, false, false, true, false]
  let flippedG0 := setGroups apr23 "apr23_1100" #[{g0 with events := baseballFlags}, g1]
  let flippedG0Tasks := (optionGroupTasks program c flippedG0).filter (·.key.2 == "apr23_1100/0:Baseball")
  let g0Cert ← IO.ofExcept (extract db program ogProved[("optionGroup", "apr23_1100/0:Basketball")]!)
  let flippedG0Proved ← replayProofs program flippedG0Tasks db
  unless flippedG0Tasks.size == 1 &&
      !checkOptionGroup program c g0.choices (eventTargets "Baseball") g0Cert &&
      (optionGroupFindings program c flippedG0 flippedG0Proved).any (fun f =>
        f.id == "apr23_1100/0:Baseball" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "flipped apr23_1100[0] to Baseball was accepted")
  -- Negative control 2: flip apr23_1100[1] (apr23_1120, Baseball) to Basketball and Graduation.
  let bballGradFlags := #[false, false, true, false, false, false, false, true]
  let flippedG1 := setGroups apr23 "apr23_1100" #[g0, {g1 with events := bballGradFlags}]
  let flippedG1Tasks := (optionGroupTasks program c flippedG1).filter fun t =>
    t.key.2 == "apr23_1100/1:Basketball" || t.key.2 == "apr23_1100/1:Graduation"
  let flippedG1Proved ← replayProofs program flippedG1Tasks db
  unless flippedG1Tasks.map (·.key.2) == #["apr23_1100/1:Basketball"] &&
      #["apr23_1100/1:Basketball", "apr23_1100/1:Graduation"].all (fun id =>
        (optionGroupFindings program c flippedG1 flippedG1Proved).any (fun f =>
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
      (optionGroupFindings program c badKotomi badKotomiProved).any (fun f =>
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
  unless optionalTasks.size == 1 && (optionGroupFindings program c unchanged optionalProved).any
      (fun f => f.id == "kotomi_0020/0:Impression" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "kotomi_0760 was credited for reaching the ending without raising affection")
  -- Negative control 4: invalid choice.style sequences (unknown style, single '+', multi ending '+', multi starting '-').
  let ogError := fun ch id => (optionGroupFindings program c ch ogProved).any fun f => f.id == id && f.status == "ERROR"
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
  let apr24 := c.chapters[c.sectionsByNode["apr24_0130"]!]!
  let conflict : Corpus := { observations := #[#[
    .cards "public/apr-24" #["apr24_0140"] 1, .cards "kotomi" #["kotomi_0950"] 2]] }
  unless (commitExclusivityFindings program graph c apr24 conflict).any (fun f =>
      f.id.startsWith "apr24_0130:apr24_0140:" && f.status == "ERROR") do
    throw (IO.userError "a different School Life route followed an exclusive commit")
  -- Ending-exclusion reachability soundness: preserved targets must be reached after source activation,
  -- not merely in an unrelated corpus run (negative control for no-choiceId apr20_0190).
  let eeRows := sections.flatMap (endingExclusionFindings program graph c · db)
  unless eeRows.size == 8 && eeRows.all (·.status == "PASS") do
    throw (IO.userError s!"unexpected endingExclusion results: count={eeRows.size}, failed={(eeRows.filter (·.status != "PASS")).map (·.id)}")
  let apr20 := c.chapters[c.sectionsByNode["apr20_0190"]!]!
  let badReachApr20 := {apr20 with nodes := apr20.nodes.map fun n =>
    if n.id == "apr20_0190" then
      {n with endingExclusions := n.endingExclusions.map fun exs =>
        exs.map fun ex =>
          {ex with reachableTargets := #[⟨"kotomi", "kotomi_0950"⟩, ⟨"kappei", "kappei_0260"⟩]}}
    else n}
  unless (endingExclusionFindings program graph c badReachApr20 db).any (fun f =>
      f.id == "apr20_0190/0:apr20_0190" && f.status == "EVIDENCE_GAP") do
    throw (IO.userError "unrelated reachableTarget kotomi_0950 on apr20_0190 was accepted")

end Clannad.Verify
