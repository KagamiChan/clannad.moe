import Checks.Parallel
import Clannad.Generated.Program
import Clannad.Verify.Planner

namespace Clannad.Verify
open Planner

/-- A source snapshot and the independent VM strict prefix.
A later good occurrence must not hide an earlier contradiction. -/
def plannerObservationTests : IO Unit := do
  let pos : Cursor := ⟨1,0⟩
  let v : State := {cursor := some pos}
  let f := Guide.ConditionFormula.observed ⟨"ch","seen"⟩
  let source := {(default : Guide.Node) with id := "src", conditionFormula := some f}
  let seen := {(default : Guide.Node) with id := "seen"}
  let c := ({nodes := Std.HashMap.ofList [("src",source),("seen",seen)]} : Catalog).add "seen" {cursor := pos}
  let atom : Dispatch.Atom := ⟨⟨"seen",false,["seen"]⟩,"seen","seen",false⟩
  let node := fun id => {(default : Planner.Node) with id}
  let nodes : Nodes := Std.HashMap.ofList [("seen",{node "seen" with seen := some true}),
    ("src",{node "src" with edges := #[{(default : Planner.Edge) with to := "yes"}]}),("yes",node "yes")]
  let card := fun ids => ReplayEvent.cards "ch" ids 0
  let earlier := card #["seen"]
  let snapshot := Dispatch.replay nodes {} {} earlier
  unless Dispatch.checkStage {} [atom] c f v {} {} false [earlier] 1 snapshot &&
      !Dispatch.checkStage {} [atom] c f v {} {} false [earlier] 0 snapshot do
    throw (IO.userError "same-stage card leaked into the strict prefix")
  let corrupt : Dispatch.Picks := Std.HashMap.ofList [("other",("seen","wrong"))]
  let write := fun ps => Dispatch.checkBlock Generated.program nodes ps [atom] c f v .advance {}
    {} false [earlier,card #["other"]]
  unless write {} && !write corrupt do
    throw (IO.userError "non-local overwrite escaped the dispatch block check")
  let interrupted := fun rows => Dispatch.checkBlock Generated.program nodes {} [atom] c f v .interrupt {}
    {school := snapshot.current} false rows
  unless interrupted [] && !interrupted [.transfer false] do
    throw (IO.userError "interruption exposed an uncommitted restore")
  let answer := fun id => (⟨⟨"menu",false,["a","b"]⟩,id,id,true⟩ : Dispatch.Atom)
  let replacement : CardSite := {id := "b",site := {cursor := pos,action := some (.choose 1)}}
  let retry := fun key => Dispatch.checkRetry nodes (.ofList [("b",(key,"b"))]) [answer "a",answer "b"]
    [replacement] v (.choose 1) {} {current := .ofList [("menu","a")]} [card #["b"]]
  unless retry "menu" && !retry "different" do
    throw (IO.userError "retry failed to require a replacement on the same question")
  let log : FormulaHit := ⟨⟨0,1,0⟩,pos,none,{current := {observed := .ofList ["seen"]}},0⟩
  let run := fun rows picks =>
    let db : Corpus := {observations := #[rows],formulaHits := .ofList [("yes",#[log])]}
    let prep := {(default : PreparedCorpus) with
      catalog := c, db, picks,
      forks := .ofList [("src",#["yes","no"]),("otherFork",#["no"])]}
    evalObservationRange prep default nodes [] {} {} 0 1
  let src := card #["src"]
  let dst := card #["yes"]
  let good := #[earlier,src,dst]
  let baseline := run good {}
  unless baseline["src/yes"]?.any (·.status == "PASS") && !baseline.contains "frame/src" do
    throw (IO.userError "missing unambiguous arm witness")
  for (rows,ps) in #[(#[card #["seen","src"],dst],{}), (#[earlier,card #["other"],src,dst],corrupt),
      (#[earlier,src,card #["yes","no"]],{}), (#[earlier,src,card #["unrelated"]],{}),
      (#[earlier,card #["src","otherFork"],dst],{})] do
    unless (run (rows ++ good) ps)["frame/src"]?.any (·.status == "ERROR") do
      throw (IO.userError "ambiguous, dropped or corrupted arm escaped observation audit")

/-- The observed layer can contain several co-located cards. Only one
predecessor continues to the ending. The pick happens before dispatch. -/
private def summarySegmentTest : IO Unit := do
  let clear : Gate := ⟨"clear",none,none,none,some 43,some false,none⟩
  let history : Gate := ⟨"history",some "menu",some #[some "yes"],none,none,none,none⟩
  let edge := fun to gates => {(default : Planner.Edge) with to,gates := some gates}
  let node := fun id edges => {(default : Planner.Node) with id,edges}
  let summary : EndingSummary := {
    id := "end", sectionId := "section", endingKind := "ending", gates := #[],
    conditionCards := #[], awards := #[],
    alternatives := some #[#[{kind := "clear",flag := some 43,«matches» := some false}]] }
  let graph := {(default : Export) with endingSummaries := #[summary]}
  let card := fun ids => ReplayEvent.cards "section" ids 1
  let db : Corpus := {observations := #[#[.enter [], card #["earlier"], card #["unrelated"],
    card #["pick"], card #["dead","live"], card #["end"]]]}
  let check := fun (answer : String) (onNode onEdge : Bool) =>
    let nodes := #[node "earlier" #[edge "unrelated" #[clear]], node "unrelated" #[],
      node "pick" #[edge "dead" #[clear],edge "live" (if onEdge then #[history,clear] else #[history])],
      node "dead" #[], {node "live" #[edge "end" #[]] with gates := if onNode then some #[clear] else none},
      node "end" #[]]
    let hits := summaryWitnesses db (Std.HashMap.ofList [("pick",("menu",answer))]) graph
      (Std.HashMap.ofList (nodes.toList.map fun n => (n.id,n)))
    hits["end"]?.any (·.contains 0)
  unless check "yes" true false && check "yes" false true do
    throw (IO.userError "dispatch missed a destination or edge gate after the source pick")
  if check "yes" false false || check "no" true true then
    throw (IO.userError "unrelated segment, sibling or disabled transition supplied ending evidence")
  -- Only the first visit to live has an incoming clear gate. There is
  -- no live → live edge, so the second visit starts a new segment.
  let revisit : Corpus := {observations := #[#[.enter [], card #["start"], card #["live"],
    card #["live"], card #["end"]]]}
  let nodes := #[node "start" #[edge "live" #[clear]], node "live" #[edge "end" #[]], node "end" #[]]
  if (summaryWitnesses revisit {} graph (Std.HashMap.ofList (nodes.toList.map fun n => (n.id,n)))).contains "end" then
    throw (IO.userError "repeated card spliced ending evidence across a missing edge")
  -- A transition's own award/spend write (like G32 := 1 at seen6429:413
  -- before presentation card nagisa_1330:414) can run between source and
  -- destination. Match evalCardsRow by evaluating gates at the source frame.
  let awardBetween : Corpus := {observations := #[#[.enter [], card #["start"],
    card #["live"], .global 43 1, card #["end"]]]}
  let gNodes := #[node "start" #[edge "live" #[]],
    node "live" #[edge "end" #[clear]], node "end" #[]]
  unless (summaryWitnesses awardBetween {} graph (Std.HashMap.ofList (gNodes.toList.map fun n => (n.id,n)))).contains "end" do
    throw (IO.userError "award write between source and presentation card dropped ending evidence")

/-- Two reverse paths meet at one node with different active requirements.
The last predecessor is visited first, but only the other one can be met. -/
private def reverseHistoryTest : IO Unit := do
  let gate := fun (key : String) (values : Array (Option String)) =>
    (⟨"history", some key, some values, none, none, none, none⟩ : Gate)
  let edge := fun (dest : String) (gates : Array Gate) =>
    {(default : Planner.Edge) with to := dest,gates := some gates}
  let node := fun (id : String) => {(default : Planner.Node) with id}
  let choice := {node "choice" with pick := some ("menu", "yes")}
  let idx : TargetIndex := {
    root := "root"
    nodes := Std.HashMap.ofList [("root",node "root"), ("choice",choice),
      ("join",node "join"), ("goal",node "goal")]
    rev := Std.HashMap.ofList [
      ("goal", #[("join", edge "goal" #[gate "menu" #[some "yes"]]),
                 ("join", edge "goal" #[gate "menu" #[some "no"]])]),
      ("join", #[("choice", edge "join" #[])]), ("choice", #[("root", edge "choice" #[])])]
    keyDesc := Std.HashMap.ofList [("menu",Std.HashSet.ofList ["choice", "join", "goal"])]
    fromRoot := Std.HashSet.ofList ["root", "choice", "join", "goal"]
    events := {} }
  let route := #[gate "menu" #[some "yes", some "no"], gate "absent" #[none]]
  unless findPlannedChoices idx [] "goal" route none 5 == some #["choice"] &&
      (findPlannedChoices idx [] "goal" route none 4).isNone do
    throw (IO.userError "reverse search changed DFS order, step budget or state identity")
  unless (findPlannedChoices idx [] "goal" route (some ("menu", "no"))).isNone &&
      (findPlannedChoices idx [] "goal" (route.push (gate "absent" #[some "value"]))).isNone do
    throw (IO.userError "reverse search ignored a conflicting or unwritable requirement")

/-- Restrict one automatic ending to the first of two reachable progress
states. The same association must pass there and fail when the later
checkpoint is included, even if another witness follows it. -/
private def lateContradiction (c : Catalog) (table : Guide.Menus) (db : Corpus) (g : Export)
    (baseSuggestions : BaseSuggestions) : IO Unit := do
  let pos ← IO.ofExcept (atLine Generated.program 6803 48)
  let points := db.pool[pos]?.getD #[]
  let cleared := fun (pt : Checkpoint) => pt.path.state.regs.read ⟨.g,34⟩ != 0
  let some first := points.find? (!cleared ·) | throw (IO.userError "missing pre-clear checkpoint")
  let some later := points.find? cleared | throw (IO.userError "missing post-clear checkpoint")
  let target := "after_story_1740"
  let sites := c.goals[target]!.map fun o =>
    {o with scope := requireGuard o.scope (.read ⟨.g,34⟩,false)}
  let restricted := {c with goals := c.goals.insert target sites}
  let id := "fork/after_story_1680/after_story_1700/after_story_1860/after_story_1690/after_story_1740"
  let check := fun visits status => do
    let sample : Corpus := {pool := ({} : Std.HashMap Cursor (Array Checkpoint)).insert pos visits,
                            observations := db.observations}
    let samplePrep := Planner.prepareWithSuggestions Generated.program restricted #[] table sample baseSuggestions
    let results := Planner.evaluatePure samplePrep {g with hints := #[]} (.fork id)
    unless results.any (fun f => f.id == id && f.status == status) do
      throw (IO.userError s!"expected {status} for {id}")
  check #[first] "PASS"
  check #[first,later,first] "ERROR"

/-- Generate the independent compiler mutants alongside the Lean controls.
Join even on failure before removing the batch directory. -/
private def withMutants (faults : Array (String × String × EvalScope))
    (run : System.FilePath → _root_.Task (Except IO.Error IO.Process.Output) → IO Unit) : IO Unit :=
  IO.FS.withTempDir fun dir => do
    let mut batchArgs := #["../scripts/planner/planner-negative.ts", "--batch", "planner-graph.json"]
    for i in [:faults.size] do
      let (fault,_,_) := faults[i]!
      let file := dir / s!"candidate-{i}.json"
      batchArgs := batchArgs.push fault |>.push file.toString
    let job ← IO.asTask (prio := .dedicated) (IO.Process.output {cmd := "node", args := batchArgs})
    try run dir job finally discard (IO.wait job)

/-- Observation frames reset per trace and ERROR is sticky. Try the first whole
trace containing a card named in the finding. The index is only a hint:
a miss always falls back to the full evaluation. -/
private def contradiction? (prep : PreparedCorpus) (g : Export) (id : String)
    (scope : EvalScope) : Option Finding := Id.run do
  let rejects := fun (f : Finding) => f.id == id && f.status == "ERROR"
  if scope matches .observation then
    if let some i := (id.splitOn "/").findSome? (fun k => prep.db.cardTraces[k]?.bind (·[0]?)) then
      let observations := (Array.mkArray i #[]).push prep.db.observations[i]!
      let sample := {prep with db := {prep.db with observations}}
      if let some f := (Planner.evaluatePure sample g scope).find? rejects then return some f
  return (Planner.evaluatePure prep g scope).find? rejects

/-- The graph writes its constraints on separate nodes. The save export
must give their conjunction, including the skipped school answer. -/
def saveGateTest : IO Unit := do
  let clear : Gate := ⟨"clear",none,none,none,some 9,some true,none⟩
  let history : Gate := ⟨"history",some "q",some #[some "yes",none],some true,none,none,none⟩
  let orbs := fun (r : Requirement) => (⟨"progress",none,none,none,none,some true,some r⟩ : Gate)
  let cap := orbs {kind := "orbs", maximum := some 7}
  let exactCount := orbs {kind := "orbs", exact := some 5}
  let node := fun id gates (next : Array String) =>
    {(default : Planner.Node) with id, gates := some gates, edges := next.map fun to => {(default : Planner.Edge) with to}}
  let g := {(default : Export) with
    sections := #["after-story"], roots := ⟨"school","entry"⟩
    questions := Lean.RBMap.empty.insert "q" #["yes","no"]
    clears := Lean.RBMap.empty.insert "0" "school_end"
    transfers := ⟨#["q"],#[#[]]⟩
    nodes := #[node "school" #[] #["q_yes","q_no","school_end"],
      {node "q_yes" #[] #["school_end"] with pick := some ("q","yes")},
      {node "q_no" #[] #["school_end"] with pick := some ("q","no")},
      node "school_end" #[] #[],
      node "entry" #[] #["unlock"], node "unlock" #[clear] #["answer"],
      node "answer" #[history] #["cap","exact"], node "cap" #[cap] #[], node "exact" #[exactCount] #[]]
    targets := #["cap","exact"].map fun id => {id, kind := "good"}
    saveRequirements := (Lean.RBMap.empty.insert "cap" #[cap,history,clear]).insert "exact" #[clear,history,exactCount]}
  let pos : Cursor := ⟨1,0⟩
  let writer := {(default : Guide.Node) with id := "answer", dateRole := some "entry"}
  let schoolDay := {(default : Guide.Node) with id := "school", dateRole := some "entry"}
  let c := ({nodes := .ofList [("answer",writer),("school",schoolDay)]} : Catalog).add "answer" {cursor := pos}
  let index := fun id => (default : Tags).withSites (.ofList [(pos,#[⟨"after-story",{id,site := {cursor := pos}},#[]⟩])])
  let dates := (((Lean.RBMap.empty.insert "answer" "answer").insert "school" "school")
    |>.insert "q_yes" "school").insert "q_no" "school"
  let g := {g with saveDates := dates, nodes := g.nodes.map fun n =>
    if n.id == "answer" then {n with seen := some true} else n}
  let audit := fun candidate idx => Save.audit Generated.program c candidate {} {} {} {} idx
  let check := fun candidate => audit candidate (index "answer")
  unless (audit g (index "other"))["save/checkpointTags"]?.any (·.status == "ERROR") do
    throw (IO.userError "accepted a corrupted checkpoint tag")
  unless (check g).isEmpty do throw (IO.userError "rejected conjunctive save gates or skipped answer")
  let broken := (g.saveRequirements.insert "cap" #[cap,clear,{history with accepts := some #[some "yes"]}])
    |>.insert "exact" #[history,exactCount]
  let results := check {g with saveRequirements := broken}
  for id in ["cap","exact"] do
    unless results["save/requirements/" ++ id]?.any (·.status == "ERROR") do
      throw (IO.userError s!"accepted incomplete save conjunction at {id}")

private def saveMetadataTest (idx : Tags) (c : Catalog) (table : Guide.Menus) (g : Export) : IO Unit := do
  let some fuko := g.savePoints.find? (·.menu == "apr24_0780") | throw (IO.userError "missing hug save")
  let some combo := g.savePoints.find? (·.menu == "apr21_0080") | throw (IO.userError "missing combo save")
  let some path := combo.arms.findSome? (·.paths.find? "tomoyo_0520") | throw (IO.userError "missing combo path")
  unless (Save.groups g fuko).any (fun group =>
      group[0]? == some ("apr24_0800","fuuko_1870") && group.contains ("apr24_0790","fuuko_1700")) &&
      Save.allows path (path.prior.push "apr18_0560").contains &&
      !Save.allows path path.prior.contains do
    throw (IO.userError "lost a shared Fuko outcome or treated missing Yukine answers as a pick")
  let points := g.savePoints.map fun point =>
    {point with arms := point.arms.map fun arm =>
      {arm with paths := arm.targets.foldl (fun paths id =>
        match paths.find? id with
        | none => paths
        | some old =>
          let changed := match point.menu,id with
            -- Both edits still satisfy the structural path contract.
            | "apr18_0290","kotomi_0880" => {old with prior := #[], «example» := none}
            | "apr18_0580","gunfight_0760" => {old with outcome := #["apr15_0190"]}
            | "apr24_0780","fuuko_1870" => {old with prior := old.prior.push "apr24_0220"}
            | "apr21_0080","tomoyo_0520" => {old with alternatives := #[#["apr18_0560"]]}
            | "fujibayashi_0200","fujibayashi_0680" => {old with followUp := false}
            | _,_ => old
          paths.insert id changed) arm.paths}}
  let some rows := g.forks.find? "apr16_0420" | throw (IO.userError "missing April 16 forks")
  let some alts := rows.find? "fuuko_1700" | throw (IO.userError "missing conditional fork")
  let forks := g.forks.insert "apr16_0420" (rows.insert "fuuko_1700" (alts.map fun a => {a with conditional := none}))
  let some clear := g.saveRequirements.find? "after_story_1830" | throw (IO.userError "missing clear gate")
  let some full := g.saveRequirements.find? "after_story_1740" | throw (IO.userError "missing orb gate")
  -- Eleven orbs suffice on some transfers, but cannot guarantee the ending.
  let saveRequirements := (g.saveRequirements.erase "after_story_0630").erase "after_story_0560"
    |>.insert "after_story_1830" (clear.map fun k => {k with flag := some 15})
    |>.insert "after_story_1740" (full.map fun k =>
      {k with requirement := k.requirement.map fun r => {r with minimum := some 11}})
  -- The first direct exit must reach the join, not re-enter the panel.
  let baseline := Save.audit Generated.program c g table {} {} {} idx
  if baseline.contains "save/free-retry" then
    throw (IO.userError "rejected the original April 23 panel")
  -- Widen the Ryou fork to a losing free answer and bypass an earlier
  -- requirement on the orb route. Neither fault changes the save inventory.
  let nodes := g.nodes.map fun n =>
    if n.id == "fujibayashi_0470" then
      {n with gates := n.gates.map fun gs => gs.map fun k =>
        {k with accepts := some #[some "fujibayashi_0330",some "fujibayashi_0340"]}}
    else if n.id == "fujibayashi_0580" then {n with gates := none}
    else if n.id == "apr23_1050" then {n with edges := n.edges.map fun e => {e with to := "apr23_1030"}}
    else n
  let results := Save.audit Generated.program c {g with nodes,savePoints := points, forks, saveRequirements} table {} {} {} idx
  unless results["save/free-retry"]?.any (·.status == "ERROR") do
    throw (IO.userError "accepted a looping April 23 exit")
  for id in ["fujibayashi_0490","fujibayashi_0660"] do
    unless results["save/free-rewind/" ++ id]?.any (·.status == "ERROR") do
      throw (IO.userError s!"accepted an unsound answer preimage at {id}")
  for id in ["requirements/after_story_0630", "requirements/after_story_0560", "requirements/after_story_1830",
      "requirements/after_story_1740", "apr18_0290", "apr18_0580"] do
    unless results["save/" ++ id]?.any (·.status == "ERROR") do
      throw (IO.userError s!"accepted incorrect save semantics at {id}")
  for id in ["apr24_0780","apr21_0080","fujibayashi_0200","apr16_0410"] do
    unless results["save/" ++ id]?.any (·.status == "ERROR") do
      throw (IO.userError s!"accepted corrupted save metadata at {id}")
  unless results["save/apr24_0380"]?.any (fun row => row.status == "EVIDENCE_GAP" &&
      (row.message.splitOn "apr23_1120").length > 1 && (row.message.splitOn "apr23_1110").length > 1) do
    throw (IO.userError "empty corpus hid the catalog conflict or supplied a shared save")
  -- Soundness, completeness, and key-set negative controls for School Life transfers.
  if baseline.contains "save/transfers" then
    throw (IO.userError "rejected exact School Life transfers on baseline")
  let some baseRun := g.transfers.runs.find? (·.any fun k =>
      k.key == some "nagisa_1250" && k.accepts == some #[some "nagisa_1250"])
    | throw (IO.userError "missing nagisa_1250 transfer run")
  let impossibleRun := baseRun.map fun k =>
    if k.key == some "nagisa_1280" then {k with accepts := some #[some "nagisa_1280"]} else k
  let some droppedIdx := g.transfers.runs.findIdx? (·.any fun k =>
      k.key == some "nagisa_1280" && k.accepts == some #[some "nagisa_1280"])
    | throw (IO.userError "missing nagisa_1280 transfer run")
  let transferMutants : Array (String × Transfers) := #[
    ("impossible joint nagisa_1250+nagisa_1280 run",
      {g.transfers with runs := g.transfers.runs.push impossibleRun}),
    ("omitted reachable transfer run",
      {g.transfers with runs := g.transfers.runs.eraseIdx! droppedIdx}),
    ("missing consumed transfer key",
      {g.transfers with keys := g.transfers.keys.pop}),
    ("extra unused transfer key",
      {g.transfers with keys := g.transfers.keys.push "apr15_0050"})
  ]
  for (label, transfers) in transferMutants do
    let r := Save.audit Generated.program c {g with transfers} table {} {} {} idx
    unless r["save/transfers"]?.any (·.status == "ERROR") do
      throw (IO.userError s!"accepted corrupted transfers: {label}")

private def exportTests (c : Catalog) (table : Guide.Menus) (saves : Guide.SaveData) (g : Export) : IO Unit := do
  let check := checkExport c table saves
  IO.ofExcept (check g)
  IO.ofExcept (check {g with preferences := {g.preferences with explore := g.preferences.explore.reverse}})
  let reject := fun label candidate => do
    if (check candidate).isOk then throw (IO.userError s!"accepted corrupted planner {label}")
  let some fork := g.savePoints.find? (·.menu == "apr24_0380") | throw (IO.userError "missing save fork")
  let some key := fork.tests.findSome? (·.gate.key) | throw (IO.userError "missing checkpoint history")
  reject "self-writing save menu" {g with nodes := g.nodes.map fun n =>
    if n.id == fork.menu then {n with pick := some (key,"x")} else n}
  reject "section index" {g with sections := g.sections.reverse}
  let some opts := g.questions.find? "fuuko_0190" | throw (IO.userError "missing uncarded exit")
  reject "answer domain" {g with questions := g.questions.insert "fuuko_0190" (opts.filter (· != "fuuko_0190"))}
  reject "shared clear" {g with clearTargets := {}}
  reject "school clear" {g with schoolClear := 2}
  reject "spend" {g with spend := {g.spend with flag := 33}}
  reject "enabled orb" {g with spend := {g.spend with enables := some #[33]}}
  reject "full-orb replay" {g with fullOrbRequirements := g.fullOrbRequirements.insert "after_story_1860" #[]}
  reject "automatic ending" {g with fullOrbRequirements := g.fullOrbRequirements.erase "after_story_1740"}
  reject "preferred option" {g with preferences := {g.preferences with preferred := #["missing"]}}
  reject "exploration" {g with preferences := {g.preferences with explore := #["apr15_0140"]}}
  let p := g.campaignPolicy
  reject "unlock order" {g with campaignPolicy := {p with schoolOrder := p.schoolOrder.reverse}}
  reject "orb order" {g with campaignPolicy := {p with afterOrbOrder := p.afterOrbOrder.reverse}}
  reject "missing archive refresh" {g with campaignPolicy := {p with refresh := ""}}
  reject "wrong wish" {g with campaignPolicy := {p with wish := p.refresh}}
  reject "replay as completion" {g with
    campaignPolicy := {p with completionKey := "clear:43"}
    completionKeys := g.completionKeys.insert p.trueEnd #["clear:43"]}
  reject "extra clear" {g with clears := g.clears.insert "999" p.trueEnd}
  reject "counter owner" {g with clears := g.clears.insert "20" p.trueEnd}
  reject "ending bindings" {g with endings := #[]}
  reject "extra completion key" {g with completionKeys := g.completionKeys.insert "unknown" #["unknown"]}
  reject "duplicate target" {g with targets := g.targets.push g.targets[0]!}
  for id in #["fuuko_0850", "tomoyo_0520", "apr20_0780", "apr22_0870", "apr20_0360"] do
    reject id {g with completionKeys := g.completionKeys.insert id #["wrong"]}
  for id in #["apr20_0360", "apr20_0780"] do
    let keys := g.completionKeys.erase id
    reject s!"missing key {id}" {g with completionKeys := keys}
    reject s!"missing target {id}" {g with targets := g.targets.filter (·.id != id), completionKeys := keys}
  for kind in #["event", "achievement", "good", "orb"] do
    let id := "apr15_0140"
    reject s!"extra {kind}" {g with
      targets := g.targets.push {id, kind},
      completionKeys := g.completionKeys.insert id #[id]}
  reject "achievement flag" {g with targets := g.targets.map fun t =>
    if t.kind == "achievement" then {t with flag := some 101} else t}
  reject "event key" {g with targets := g.targets.map fun t => {t with eventKey := none}}
  reject "missing events" {g with events := #[]}
  reject "duplicate event" {g with events := g.events.push g.events[0]!}
  reject "event flag" {g with events := g.events.map fun e => {e with flag := e.flag + 1}}
  reject "event target" {g with events := g.events.map fun e => {e with target := p.trueEnd}}
  reject "event name" {g with events := g.events.map fun e => {e with key := "wrong"}}
  reject "wish spend as completion" {g with completionKeys := g.completionKeys.insert "nagisa_1330" #["clear:32"]}
  reject "conditional orb as completion" {g with completionKeys := g.completionKeys.insert "tomoyo_0950" #["clear:31"]}
  let cost := c.nodes["nagisa_1330"]!
  let unmarked := {c with nodes := c.nodes.insert cost.id {cost with eventMark := none}}
  if (checkExport unmarked table saves {g with
      targets := g.targets.filter (·.id != cost.id), completionKeys := g.completionKeys.erase cost.id}).isOk then
    throw (IO.userError "omitted light outcome without an event mark")
  let raw ← IO.ofExcept (Lean.Json.parse r#"{"id":"apr20_0020","kind":"condition","asideNoteIds":[],
    "jumps":[],"routeBadges":[],"conditionFormula":{"kind":"not","expr":{"kind":"any",
    "routes":["tomoyo"],"items":[{"kind":"flag","flag":2}]}}}"#)
  let card : Guide.Node ← IO.ofExcept (Lean.fromJson? raw)
  let plainRaw ← IO.ofExcept (Lean.Json.parse r#"{"id":"apr20_0020","kind":"condition","asideNoteIds":[],
    "jumps":[],"routeBadges":[],"conditionFormula":{"kind":"any","items":[{"kind":"flag","flag":2}]}}"#)
  let plainCard : Guide.Node ← IO.ofExcept (Lean.fromJson? plainRaw)
  if plainCard.formulaRoutes.isSome then throw (IO.userError "route-less formula invented route scope")
  let checkScope := checkExport {c with nodes := c.nodes.insert card.id card} table saves
  if (checkScope g).isOk then throw (IO.userError "scoped formula accepted aggregate basis")
  IO.ofExcept (checkScope {g with nodes := g.nodes.map fun n =>
    if n.id == card.id then {n with edges := n.edges.map fun e => {e with basis := some .routeState}} else n})
  reject "event mark" {g with targets := g.targets.map fun t =>
    if t.id == "tomoyo_0520" then {t with eventMark := some "Master"} else t}
  reject "reduced menu" {g with nodes := g.nodes.map fun n => {n with returnsToReducedMenu := none}}
  reject "side target" {g with nodes := g.nodes.map fun n => {n with sideTarget := none}}
  reject "condition basis" {g with nodes := g.nodes.map fun n =>
    {n with edges := n.edges.map fun e => {e with basis := none}}}
  reject "unmodeled guard" {g with nodes := g.nodes.map fun n =>
    {n with edges := n.edges.map fun e => {e with modeled := none}}}
  reject "replay marker" {g with savePoints := g.savePoints.map fun p => {p with replay := none}}

/-- Each model mutation and regenerated compiler mutant must contradict its
own executed witness, even if unrelated findings would also reject a run. -/
def plannerTests (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (g : Export) (saves : Guide.SaveData) : IO Unit := do
  exportTests c table saves g
  reverseHistoryTest
  saveMetadataTest (tags Generated.program book c table) c table g
  summarySegmentTest
  let forkFaultId := "fork/after_story_1680/after_story_1700/after_story_1860/after_story_1690/after_story_1760"
  let faults : Array (String × String × EvalScope) := #[
    ("fork", forkFaultId, .fork forkFaultId),
    ("polarity", "tomoyo_0900/tomoyo_0910", .observation),
    ("repeat", "repeat/tomoyo_0930", .award "tomoyo_0930"),
    ("repeat-orb", "repeat/tomoyo_0930", .award "tomoyo_0930"),
    ("scope", "pick/apr22_0610", .observation),
    ("resume", "resume/tomoyo_0330/tomoyo_0170=tomoyo_0180,tomoyo_0300=-/orbs/0/clears/-", .observation),
    ("fuuko-exclude", "target/fuuko_0850", .target (some "fuuko_0850")),
    ("tomoyo-clear", "target/tomoyo_0520", .target (some "tomoyo_0520")),
    ("tomoyo-wrong-clear", "target/tomoyo_0520", .target (some "tomoyo_0520")),
    ("tomoyo-group", "target/tomoyo_0520", .target (some "tomoyo_0520")),
    ("apr22-exactly-one", "target/apr22_0870", .target (some "apr22_0870")),
    ("apr22-exclude", "target/apr22_0870", .target (some "apr22_0870")),
    ("ending-condition", "endingSummary/after_story_0590", .endingSummary),
    ("event-key", "event/fuuko_0850", .target (some "fuuko_0850")),
    ("event-register", "event/tomoyo_0520", .target (some "tomoyo_0520"))
  ]
  withMutants faults fun dir job => do
    let workerCap := 4
    let prep := {(← Planner.prepare Generated.program c book table db) with saves := some saves}
    -- Verify Guide.Node decoded targetRule and progressRequirement without dropping fields.
    let findGuideNode := fun id => book.findSome? fun ch => ch.nodes.find? (·.id == id)
    match findGuideNode "fuuko_0850" with
    | some n =>
      unless n.progressRequirement == some (.event "Master") &&
          n.targetRule == some (.skills "fuuko_0820" ⟨"public/apr-18","apr18_0620"⟩ (some #["apr24_0800"])) do
        throw (IO.userError "fuuko_0850 decoded targetRule/progressRequirement mismatch")
    | none => throw (IO.userError "missing guide node fuuko_0850")
    match findGuideNode "tomoyo_0520" with
    | some n =>
      let ok := match n.targetRule with
        | some (.choices groups (some 15) none none) => groups.size == 6
        | _ => false
      unless n.progressRequirement == some (.event "64HIT") && ok do
        throw (IO.userError "tomoyo_0520 decoded targetRule/progressRequirement mismatch")
    | none => throw (IO.userError "missing guide node tomoyo_0520")
    match findGuideNode "apr22_0870" with
    | some n =>
      let ok := match n.targetRule with
        | some (.choices groups none (some _) (some excl)) =>
          groups.size == 4 && excl.contains "apr22_0620" && excl.contains "apr21_0070"
        | _ => false
      unless ok do
        throw (IO.userError "apr22_0870 decoded targetRule mismatch")
    | none => throw (IO.userError "missing guide node apr22_0870")
    let baselineFindings ← Planner.evaluate prep g
    let failures := baselineFindings.filter (·.status != "PASS")
    unless failures.isEmpty do
      for f in failures do IO.println s!"{f.status} {f.id}: {f.message}"
      throw (IO.userError "planner baseline failed")
    let summaryPrereqs := Planner.endingSummaryPrereqs baselineFindings
    -- Keep both projections in agreement so only the one-orb spend check rejects them.
    let wish := "nagisa_1360"
    let doubleSpend := {g with
      nodes := g.nodes.map fun n =>
        if n.id == wish then {n with award := n.award.map fun a => {a with orbs := -2}} else n
      endingSummaries := g.endingSummaries.map fun s =>
        if s.id == wish then {s with awards := s.awards.map fun a => {a with orbs := -2}} else s}
    let some finding := (Planner.evaluateEndingSummaries prep doubleSpend summaryPrereqs).find?
        (·.id == "endingSummary/" ++ wish)
      | throw (IO.userError s!"missing ending summary for {wish}")
    unless finding.status == "ERROR" && finding.message == s!"missing wish spend award on {wish}" do
      throw (IO.userError s!"unexpected double spend result: {finding.status} {finding.message}")
    -- Move a shared pick into every conjunction, then omit it from just
    -- the last one. Both variants retain all routes and nonempty arms.
    let distributed := fun (omitLast : Bool) => Id.run do
      let summaries := g.endingSummaries.map fun s =>
        if s.id != "fujibayashi_0670" then s else
        let arms := s.alternatives.getD #[]
        let expanded := arms.mapIdx fun i arm =>
          if omitLast && i + 1 == arms.size then arm else arm.push s.gates.back!
        {s with gates := s.gates.pop, alternatives := some expanded}
      return (Planner.evaluateEndingSummaries prep {g with endingSummaries := summaries} summaryPrereqs).find?
        (·.id == "endingSummary/fujibayashi_0670")
    unless (distributed false).any (·.status == "PASS") &&
        (distributed true).any (fun f => f.status == "ERROR" && f.message.startsWith "missing required choice gate") do
      throw (IO.userError "a distributed ending prerequisite must hold in every arm")
    -- Graph cuts are unchanged. Only two of three alternatives reach the
    -- ending in the same run, even though all three choices are present.
    let sample := fun (split : Bool) => Id.run do
      let card := fun id => ReplayEvent.cards "misae" #[id] 1
      let mut rows : Array ReplayEvent := #[]
      for id in #["misae_0040","misae_0080","misae_0120"] do
        rows := (rows.push (.enter [])).push (card id)
        if split && id == "misae_0120" then rows := rows.push (.enter [])
        rows := rows.push (card "misae_0150")
      let partialPrep := {prep with db := {observations := #[rows]}}
      return (Planner.evaluateEndingSummaries partialPrep g summaryPrereqs).find? (·.id == "endingSummary/misae_0150")
    unless (sample false).any (·.status == "PASS") && (sample true).any (·.status == "EVIDENCE_GAP") do
      throw (IO.userError "ending alternatives require same-run VM evidence")
    -- The VM contradicts the missing first-clear effect in every case.
    -- A bypass absent from the corpus must still invalidate a universal lockout.
    let altered := g.nodes.map fun n =>
      if n.id == "apr17_0220" then {n with edges := n.edges.push {to := "kotomi_0950", gates := none, unresolved := none}}
      else n
    let paths := deadlineFindings Generated.program c book (Std.HashMap.ofList (altered.toList.map fun n => (n.id, n))) db g.roots.school
    unless paths["deadline/apr15_0050/0:apr15_0060:kotomi/lockout"]?.any (·.status == "ERROR") do
      throw (IO.userError "a planner bypass of the later route lockout was accepted")
    -- A missing prior or fork prevents a repeat check, while a missing
    -- continuation contradicts the witnessed bypass.
    let card := "tomoyo_0930"
    let some ch := book.find? (fun ch => (ch.clearAwards.getD #[]).any (·.cardId == card))
      | throw (IO.userError s!"missing award {card}")
    let broken := {g with hints := #[], forks := {}, nodes := g.nodes.map fun n =>
      if n.id == card then {n with award := none} else n}
    let checkMissingEdge := fun target repeatStatus => do
      let partialChapter := {ch with edges := ch.edges.filter (·.to != target)}
      let sample := Planner.prepareWithSuggestions Generated.program c #[partialChapter] table
        {db with observations := #[]} prep.baseSuggestions
      let results ← IO.lazyPure fun _ => Planner.evaluatePure sample broken (.award card)
      unless results.any (fun f => f.id == "award/" ++ card && f.status == "ERROR") &&
          results.any (fun f => f.id == "repeat/" ++ card && f.status == repeatStatus) do
        throw (IO.userError s!"incorrect award verdicts without edge to {target}")
    let missingEdgeTargets : Array (String × String) := #[
      (card, "EVIDENCE_GAP"),
      ("tomoyo_0922", "EVIDENCE_GAP"),
      ("tomoyo_0931", "ERROR")
    ]
    -- A matching After Story history cannot witness a probe that supplies
    -- zero orbs or no clears. Neither default is a wildcard.
    let some after := g.resumes.find? (·.start == "after_story_0430")
      | throw (IO.userError "missing After Story progress probe")
    let probes := #[{after with orbs := 0}, {after with clears := #[]}]
    let checkProgress : IO Unit := do
      let probePrep := Planner.prepareWithSuggestions Generated.program c #[] table
        {observations := db.observations} prep.baseSuggestions
      let progress ← IO.lazyPure fun _ => Planner.evaluatePure probePrep {g with resumes := probes, hints := #[]} .observation
      for probe in probes do
        unless progress.any (fun f => f.id == resumeId probe && f.status == "EVIDENCE_GAP") do
          throw (IO.userError s!"unexpected progress witness for {resumeId probe}")
    let rejectMsg := fun (candidate : Export) (id : String) (scope : EvalScope) => do
      let some f ← IO.lazyPure (fun _ => match scope with
        | .endingSummary => (Planner.evaluateEndingSummaries prep candidate summaryPrereqs).find?
            (fun (f : Finding) => f.id == id && f.status == "ERROR")
        | _ => contradiction? prep candidate id scope)
        | throw (IO.userError s!"missing planner contradiction: {id}")
      return s!"Rejected {id}: {f.message}"
    let mutate := fun (id : String) (change : Array Edge → Array Edge) =>
      {g with nodes := g.nodes.map fun n => if n.id != id then n else {n with edges := change n.edges}}
    let reversed := mutate "tomoyo_0900" fun edges => edges.map fun e =>
      {e with gates := e.gates.map fun gates => gates.map fun gate =>
        {gate with «matches» := gate.matches.map (!·)}}
    let some r := g.resumes.find? (fun r =>
      r.current == #[("apr16_0080",some "apr16_0090"),("apr22_0600",none)])
      | throw (IO.userError "missing shared-menu join probe")
    let mutations : Array (Export × String × EvalScope) := #[
      ({g with nodes := g.nodes.map fun n =>
        if n.id == "fuuko_0190" then {n with seen := none} else n}, "exit/fuuko_0190", .observation),
      (reversed, "tomoyo_0900/tomoyo_0910", .observation),
      (mutate "tomoyo_0921" (·.filter (·.to != "tomoyo_0923")), "repeat/tomoyo_0930", .award "tomoyo_0930"),
      (mutate "apr22_0610" (·.filter (·.to != "apr22_0630")), "apr22_0610/apr22_0630", .observation),
      (mutate "fuuko_0820" (·.map fun e => {e with gates := none}), "fuuko_0820/fuuko_0830", .observation),
      (mutate "after_story_1540" (·.map fun e => {e with gates := none}), "after_story_1540/after_story_1550", .observation),
      ({g with resumes := #[{r with accepted := true}]}, resumeId r, .observation),
      ({g with events := g.events.map fun ev => if ev.target == "fuuko_0850" then {ev with flag := 23} else ev},
        "event/fuuko_0850", .target (some "fuuko_0850")),
      ({g with events := g.events.map fun ev => if ev.target == "tomoyo_0520" then {ev with key := "Master"} else ev},
        "event/tomoyo_0520", .target (some "tomoyo_0520")),
      ({g with endingSummaries := g.endingSummaries.filter (·.id != "after_story_0590")},
        "endingSummary/after_story_0590", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "fujibayashi_0680" then {s with endingKind := "bad"} else s},
        "endingSummary/fujibayashi_0680", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_0590" then {s with awards := s.awards.map fun a => {a with flag := a.flag + 1}} else s},
        "endingSummary/after_story_0590", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_2010" then {s with awards := #[]} else s},
        "endingSummary/nagisa_2010", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "tomoyo_0950" then {s with awards := s.awards.filter (·.cardId != "tomoyo_0930")} else s},
        "endingSummary/tomoyo_0950", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with awards := s.awards.push {cardId := "after_story_0630", flag := 8, orbs := 1, conditional := some true}}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "sunohara_0570" then {s with repeatOnlyFlag := none} else s},
        "endingSummary/sunohara_0570", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "misae_0140" then {s with awards := s.awards.map fun a => {a with spend := some true}} else s},
        "endingSummary/misae_0140", .endingSummary),
      -- The last shot can be bypassed, but only one answer can lead
      -- to this ending if the choice is offered.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_1710" then
          {s with gates := s.gates.map fun gt =>
            if gt.menuId == some "nagisa_1630" then
              {gt with choiceIds := some #[none, some "nagisa_1650"]}
            else gt}
        else s},
        "endingSummary/nagisa_1710", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_1710" then
          {s with gates := s.gates.map fun gt =>
            if gt.menuId == some "nagisa_1630" then
              {gt with choiceIds := some #[some "nagisa_1640"]}
            else gt}
        else s},
        "endingSummary/nagisa_1710", .endingSummary),
      -- Both optional orbs need the school wish and the park choice.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with awards := s.awards.map fun a =>
            if a.cardId == "after_story_1830" then
              {a with via := some #[("after_story_1770", "after_story_1780"),
                                    ("after_story_1800", "after_story_1820")]}
            else a}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      -- The orb on Tomoyo's route depends on an earlier, separate clear.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "tomoyo_0950" then
          {s with awards := s.awards.map fun a => {a with requiredEnding := none}}
        else s},
        "endingSummary/tomoyo_0950", .endingSummary),
      -- Remove the spend guard at both the choice and the condition.
      ({g with nodes := g.nodes.map fun n =>
        let keep := fun (gate : Gate) => gate.kind != "clear" || gate.flag != some 32
        if n.id == "nagisa_1330" || n.id == "nagisa_1270" then
          {n with gates := n.gates.map (·.filter keep)
                  edges := n.edges.map fun ed => {ed with gates := ed.gates.map (·.filter keep)}}
        else n},
        "endingSummary/nagisa_1330", .endingSummary),
      -- A real observation shares the history representation of a
      -- choice, but is neither a menu nor an answer to that menu.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "gunfight_0760" then
          {s with gates := s.gates.map fun gt =>
            if gt.kind == "observed" then
              {kind := "choice", menuId := some "gunfight_0270", choiceIds := some #[some "gunfight_0270"]}
            else gt}
        else s},
        "endingSummary/gunfight_0760", .endingSummary),
      ({g with menus := g.menus.map fun m =>
        if m.parentId == "after_story_0430" then
          {m with choiceNodes := m.choiceNodes.filter (· != some "after_story_0450")}
        else m},
        "endingSummary/after_story_0590", .endingSummary),
      ({g with nodes := g.nodes.map fun n =>
        if n.id == "gunfight_0270" then {n with seen := none} else n},
        "endingSummary/gunfight_0760", .endingSummary),
      -- Removing a prerequisite can only make the surviving VM witnesses easier.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_1330" then {s with gates := s.gates.filter (·.kind != "orbs")} else s},
        "endingSummary/nagisa_1330", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "misae_0140" then {s with gates := s.gates.pop} else s},
        "endingSummary/misae_0140", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_1710" then {s with conditionCards := #[]} else s},
        "endingSummary/nagisa_1710", .endingSummary),
      -- Only the third alternative must pass this condition.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "fuuko_1700" then {s with conditionCards := s.conditionCards.filter (·.alternative.isNone)}
        else s}, "endingSummary/fuuko_1700", .endingSummary),
      -- Cover both deleting the field and leaving a well-formed but incomplete disjunction.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "tomoyo_0470" then {s with alternatives := none} else s},
        "endingSummary/tomoyo_0470", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "fuuko_1850" then
          {s with alternatives := s.alternatives.map fun arms =>
            arms.filter fun arm => !arm.any (·.menuId == some "apr24_0780")}
        else s}, "endingSummary/fuuko_1850", .endingSummary),
      -- Reject fake choice gate using existing nodes not on paths to target
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "kappei_0270" then
          {s with gates := s.gates.push {kind := "choice", menuId := some "kappei_0180", choiceIds := some #[some "kappei_0190"]}}
        else s},
        "endingSummary/kappei_0270", .endingSummary),
      -- Reject non-global boundary orbs gate on Ushio Ending (replay path has 13 orbs)
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with gates := s.gates.push {kind := "orbs", exact := some 13, «matches» := some false}}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      -- Reject incomplete clearTargets on shared clear flag 2
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_1330" then
          {s with gates := s.gates.map fun gt =>
            if gt.kind == "clear" && gt.flag == some 2 then {gt with targetIds := some #["fuuko_1700"]} else gt}
        else s},
        "endingSummary/nagisa_1330", .endingSummary),
      -- Reject conditionCard that exists in the same section but is not on any path to target
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "kotomi_0890" then
          {s with conditionCards := s.conditionCards.push {cardId := "kotomi_0650", branchId := "kotomi_0660"}}
        else s},
        "endingSummary/kotomi_0890", .endingSummary),
      -- A path through kotomi_0640 reaches this ending without testing the condition.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "kotomi_0920" then
          {s with conditionCards := s.conditionCards.push {cardId := "kotomi_0650", branchId := "kotomi_0660"}}
        else s},
        "endingSummary/kotomi_0920", .endingSummary),
      -- A mandatory condition still needs the correct arm.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "nagisa_1710" then
          {s with conditionCards := #[{cardId := "nagisa_1660", branchId := "nagisa_1680"}]}
        else s},
        "endingSummary/nagisa_1710", .endingSummary),
      -- Reject ambiguous conditionCard polarity on Ushio Ending (both Yes 1630 and No 1640 reach after_story_1860)
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with conditionCards := s.conditionCards.push {cardId := "after_story_1620", branchId := "after_story_1640"}}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      -- Reaching the replay menu through an unguarded second edge is
      -- different from simply observing the clear guard somewhere.
      (mutate "after_story_1650" (fun edges =>
        edges.push {to := "after_story_1680", gates := none, unresolved := none}),
        "endingSummary/after_story_1860", .endingSummary),
      -- The first clear cannot be automatic if another choice intervenes.
      ({g with nodes := g.nodes.map fun n =>
        if n.id == "after_story_1710" then {n with pick := some ("after_story_1680", "after_story_1690")}
        else n}, "endingSummary/after_story_1740", .endingSummary),
      -- Reject replay-only choice gate presented as unconditional on Ushio Ending
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with gates := s.gates.push {kind := "choice", menuId := some "after_story_1680", choiceIds := some #[some "after_story_1700"]}}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      -- Reject replay-only choice gate presented as unconditional on True Ending
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1740" then
          {s with gates := s.gates.push {kind := "choice", menuId := some "after_story_1680", choiceIds := some #[some "after_story_1690"]}}
        else s},
        "endingSummary/after_story_1740", .endingSummary),
      -- All three menus can lead to this ending, but the first ends the route
      -- before the later menus. Appending them as a joint path is unsound.
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "misae_0150" then
          {s with alternatives := s.alternatives.map fun alts => alts.push (alts.flatMap id)}
        else s},
        "endingSummary/misae_0150", .endingSummary),
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1740" then {s with replayBranchFlag := none} else s},
        "endingSummary/after_story_1740", .endingSummary),
      -- Reject incomplete alternatives that omit a reachable ending path on Ushio Ending
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with alternatives := some #[#[{kind := "choice", menuId := some "after_story_1680", choiceIds := some #[some "after_story_1700"]}],
            #[{kind := "choice", menuId := some "after_story_1800", choiceIds := some #[some "after_story_1810"]}]]}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      -- Reject conditional orb award (Fuko's orb) falsely marked unconditional on Ushio Ending
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "after_story_1860" then
          {s with awards := s.awards.map fun a =>
            if a.cardId == "after_story_1830" then {a with conditional := none, firstClearOnly := some true} else a}
        else s},
        "endingSummary/after_story_1860", .endingSummary),
      -- Reject conditional orb award (Misae's orb) falsely marked unconditional on Tomoyo Good Ending
      ({g with endingSummaries := g.endingSummaries.map fun s =>
        if s.id == "tomoyo_0950" then
          {s with awards := s.awards.map fun a =>
            if a.cardId == "tomoyo_0930" then {a with conditional := none, firstClearOnly := some true} else a}
        else s},
        "endingSummary/tomoyo_0950", .endingSummary)
    ]
    -- Declaration-level necessity negative controls (wrong shared targetRule where
    -- guide declaration and compiled routes are in structural parity, plus unestablished
    -- necessity -> EVIDENCE_GAP and silent-fallback replay choice verification).
    let mutateBookRule (targetId : String) (f : Option Guide.TargetRule → Option Guide.TargetRule) :=
      book.map fun ch => {ch with nodes := ch.nodes.map fun n =>
        if n.id == targetId then {n with targetRule := f n.targetRule} else n}
    let mutateTargetRoutes (targetId : String) (f : Array (Array Gate) → Array (Array Gate)) :=
      {g with targets := g.targets.map fun t =>
        if t.id == targetId then {t with routes := t.routes.map f} else t}
    -- Keep every sibling intact. Without a title witness the second
    -- Combo route must still reject an unreachable mandatory menu.
    let rejectLast := fun (target : String) (change : Array Gate → Array Gate) => do
      let graph := mutateTargetRoutes target fun routes =>
        routes.mapIdx fun i route => if i + 1 == routes.size then change route else route
      let rows := Planner.evaluatePure {prep with db := {}} graph (.target (some target))
      unless rows.any (fun f => f.id == "target/" ++ target && f.status == "ERROR") do
        throw (IO.userError s!"accepted a corrupt final route for {target} without corpus evidence")
    rejectLast "tomoyo_0520" (·.push (Gate.mk "history" (some "after_story_1680")
      (some #[some "after_story_1700"]) none none none none))
    -- The final skill schedule cannot train the first skill a third time.
    rejectLast "fuuko_0850" fun route => route.map fun gate =>
      if gate.key == some "apr22_0760" then {gate with accepts := some #[some "apr22_0770"]} else gate
    rejectLast "fuuko_0850" (·.filter (·.key != some "apr23_1030"))
    let histGate (k : String) (acc : Array (Option String)) : Gate :=
      { kind := "history", key := some k, accepts := some acc,
        school := none, flag := none, «matches» := none, requirement := none }
    let clearGate (flag : Nat) : Gate :=
      { kind := "clear", key := none, accepts := none,
        school := none, flag := some flag, «matches» := some true, requirement := none }
    let hasSubstr (haystack needle : String) : Bool :=
      (haystack.splitOn needle).length > 1
    let declChecks : Array (String × Array Guide.Section × Export × String × String × String) := #[
      -- 1. Spurious clear gate on apr22_0870 (declaration + routes agree on clear: 15).
      ("decl-spurious-clear",
        mutateBookRule "apr22_0870" fun
          | some (.choices groups _ eo excl) => some (.choices groups (some 15) eo excl)
          | r => r,
        mutateTargetRoutes "apr22_0870" (·.map (·.push (clearGate 15))),
        "apr22_0870", "ERROR", "clear gate G[15] is not necessary"),
      -- Both flags are set in the passing save. Substituting one in both inputs
      -- must produce a VM contradiction, even though a fresh start locks out both.
      ("decl-correlated-clear",
        mutateBookRule "tomoyo_0520" fun
          | some (.choices groups _ eo excl) => some (.choices groups (some 14) eo excl)
          | r => r,
        mutateTargetRoutes "tomoyo_0520" (·.map (·.map fun gate =>
          if gate.kind == "clear" && gate.flag == some 15 then clearGate 14 else gate)),
        "tomoyo_0520", "ERROR", "clear gate G[14] is not necessary"),
      -- 2. Spurious exclusion on apr22_0870 (declaration + routes agree on excluding apr15_0040).
      ("decl-spurious-exclude",
        mutateBookRule "apr22_0870" fun
          | some (.choices groups clr eo excl) =>
            some (.choices groups clr eo (some ((excl.getD #[]).push "apr15_0040")))
          | r => r,
        mutateTargetRoutes "apr22_0870" (·.map (·.push (histGate "apr15_0020" #[some "apr15_0030", none]))),
        "apr22_0870", "ERROR", "exclusion apr15_0040 is not necessary"),
      -- 3. Spurious group on apr22_0870 (declaration + routes agree on requiring [apr15_0030]).
      ("decl-spurious-group",
        mutateBookRule "apr22_0870" fun
          | some (.choices groups clr eo excl) =>
            some (.choices (groups.push #["apr15_0030"]) clr eo excl)
          | r => r,
        mutateTargetRoutes "apr22_0870" (·.map (·.push (histGate "apr15_0020" #[some "apr15_0030"]))),
        "apr22_0870", "ERROR", "group #[\"apr15_0030\"] is not necessary"),
      -- 4. Spurious exactlyOne on tomoyo_0520 (declaration + routes agree on exactlyOne (apr15_0030, apr15_0060)).
      ("decl-spurious-exactly-one",
        mutateBookRule "tomoyo_0520" fun
          | some (.choices groups clr _ excl) =>
            some (.choices groups clr (some ("apr15_0030", "apr15_0060")) excl)
          | r => r,
        mutateTargetRoutes "tomoyo_0520" fun routes =>
          routes.mapIdx fun idx route =>
            if idx % 2 == 0 then
              route.push (histGate "apr15_0020" #[some "apr15_0030"])
                |>.push (histGate "apr15_0050" #[some "apr15_0070", none])
            else
              route.push (histGate "apr15_0020" #[some "apr15_0040", none])
                |>.push (histGate "apr15_0050" #[some "apr15_0060"]),
        "tomoyo_0520", "ERROR", "exactlyOne (apr15_0030, apr15_0060) is not necessary"),
      -- 5. Unestablished exclusion necessity (unreachable After Story choice) -> EVIDENCE_GAP.
      ("decl-unestablished-exclude",
        mutateBookRule "apr22_0870" fun
          | some (.choices groups clr eo excl) =>
            some (.choices groups clr eo (some ((excl.getD #[]).push "after_story_1700")))
          | r => r,
        mutateTargetRoutes "apr22_0870" (·.map (·.push (histGate "after_story_1680" #[none]))),
        "apr22_0870", "EVIDENCE_GAP", "unestablished exclusion after_story_1700"),
      -- 6. Declaration-removal negative control: removing a required group from BOTH
      -- tomoyo_0520's guide targetRule and compiled routes must still fail via independent probing.
      ("decl-omit-tomoyo-group",
        mutateBookRule "tomoyo_0520" fun
          | some (.choices groups clr eo excl) =>
            some (.choices (groups.filter fun grp => !grp.contains "apr15_0270") clr eo excl)
          | r => r,
        mutateTargetRoutes "tomoyo_0520" (·.map (·.filter fun gate => !(gate.kind == "history" && gate.key == some "apr15_0260"))),
        "tomoyo_0520", "ERROR", "omits constraint at apr15_0260"),
      -- 7. Declaration-removal negative control: removing a required group from BOTH
      -- apr22_0870's guide targetRule and compiled routes must still fail via VM replay.
      ("decl-omit-apr22-group",
        mutateBookRule "apr22_0870" fun
          | some (.choices groups clr eo excl) =>
            some (.choices (groups.filter fun grp => !grp.contains "apr22_0520") clr eo excl)
          | r => r,
        mutateTargetRoutes "apr22_0870" (·.map (·.filter fun gate => !(gate.kind == "history" && gate.key == some "apr22_0500"))),
        "apr22_0870", "ERROR", "failed VM unlock"),
      -- 8. Declaration-removal negative control: removing exactlyOne from BOTH
      -- apr22_0870's guide targetRule and compiled routes must still fail via independent probing.
      ("decl-omit-apr22-exactly-one",
        mutateBookRule "apr22_0870" fun
          | some (.choices groups clr _ excl) =>
            some (.choices groups clr none excl)
          | r => r,
        mutateTargetRoutes "apr22_0870" (·.map (·.filter fun gate =>
          !(gate.kind == "history" && (gate.key == some "apr17_0050" || gate.key == some "apr17_0080")))),
        "apr22_0870", "ERROR", "failed VM unlock")
    ]
    -- Verify step-limit truncation and interrupted replays (even with off-cone cards in taken)
    -- are never accepted as witnessed lockout evidence.
    let truncated := guidedTarget Generated.program c prep.idx {} #[]
      (prepareCardSites (sitesFor c "fuuko_0850")) (some 22) (some 5)
    unless truncated.stop == .stepLimit && !isWitnessedLockout truncated do
      throw (IO.userError s!"step-limit replay unexpectedly counted as witnessed lockout: {truncated.detail}")
    let interruptedWithOffCone : TargetReplay := {
      reachedCard := false
      wroteFlag := false
      stop := .stepLimit
      fallbackChoices := 0
      firstFallbackTaken := none
      firstFallbackPos := none
      leftTargetSceneNoFallback := false
      taken := #["after_story_1700"]
      detail := "interrupted replay with off-cone card"
    }
    unless !isWitnessedLockout interruptedWithOffCone &&
        !isWitnessedLockout { interruptedWithOffCone with stop := .transitionFailed } &&
        !isWitnessedLockout { interruptedWithOffCone with stop := .inputFailed } &&
        !isWitnessedLockout { interruptedWithOffCone with stop := .enterFailed } do
      throw (IO.userError "interrupted replay with off-cone card unexpectedly counted as witnessed lockout")
    let checkDecl := fun (label : String) (modBook : Array Guide.Section) (modExport : Export)
        (targetId expectedStatus expectedReason : String) => do
      let modPrep := {prep with book := modBook}
      let fid := "target/" ++ targetId
      let some f ← IO.lazyPure fun _ => (Planner.evaluatePure modPrep modExport (.target (some targetId))).find? (·.id == fid)
        | throw (IO.userError s!"{label}: missing finding {fid}")
      unless f.status == expectedStatus && hasSubstr f.message expectedReason do
        throw (IO.userError s!"{label}: expected {expectedStatus} containing '{expectedReason}' for {fid}, got {f.status} ({f.message})")
      return s!"Declaration control {label}: {f.status} {fid}: {f.message}"
    -- 6. Silent-fallback replay choice verification: if guidedTarget falls back at a route-required
    -- menu (missing catalog hint for the non-fallback index-1 option apr15_0070), reaching the target must NOT PASS.
    let checkFallback : IO String := do
      let modCatalog := {c with goals := c.goals.insert "apr15_0070" #[]}
      let modPrep := {prep with catalog := modCatalog}
      let modExport := mutateTargetRoutes "tomoyo_0520" (·.map (·.push (histGate "apr15_0050" #[some "apr15_0070"])))
      let fid := "target/tomoyo_0520"
      let some f ← IO.lazyPure fun _ => (Planner.evaluatePure modPrep modExport (.target (some "tomoyo_0520"))).find? (·.id == fid)
        | throw (IO.userError s!"replay-fallback: missing finding {fid}")
      unless f.status == "ERROR" && hasSubstr f.message "VM replay choices did not satisfy compiled route" do
        throw (IO.userError s!"replay-fallback: expected replay-choice ERROR for {fid}, got {f.status} ({f.message})")
      return s!"Replay fallback control: {f.status} {fid}: {f.message}"
    -- Run all Lean negative controls in a single bounded worker pool (capped at 4 workers),
    -- scheduling target-heavy checks first, then observation/award checks, then lightweight endingSummary checks.
    let mut leanJobs : Array (IO (Option String)) := #[]
    let mut targetIndices : Array Nat := #[]
    let mut mediumIndices : Array Nat := #[]
    let mut lightIndices : Array Nat := #[]
    for (target, repeatStatus) in missingEdgeTargets do
      mediumIndices := mediumIndices.push leanJobs.size
      leanJobs := leanJobs.push (do checkMissingEdge target repeatStatus; pure none)
    mediumIndices := mediumIndices.push leanJobs.size
    leanJobs := leanJobs.push (do lateContradiction c table db g prep.baseSuggestions; pure none)
    mediumIndices := mediumIndices.push leanJobs.size
    leanJobs := leanJobs.push (do checkProgress; pure none)
    for (candidate, id, scope) in mutations do
      let idx := leanJobs.size
      match scope with
      | .target _ => targetIndices := targetIndices.push idx
      | .endingSummary => lightIndices := lightIndices.push idx
      | _ => mediumIndices := mediumIndices.push idx
      leanJobs := leanJobs.push (some <$> rejectMsg candidate id scope)
    for (label, modBook, modExport, targetId, expectedStatus, expectedReason) in declChecks do
      targetIndices := targetIndices.push leanJobs.size
      leanJobs := leanJobs.push (some <$> checkDecl label modBook modExport targetId expectedStatus expectedReason)
    targetIndices := targetIndices.push leanJobs.size
    leanJobs := leanJobs.push (some <$> checkFallback)
    let leanOutputs ← runIndexed leanJobs.size (targetIndices ++ mediumIndices ++ lightIndices) workerCap fun i => leanJobs[i]!
    for msg? in leanOutputs do
      if let some msg := msg? then IO.println msg

    let result ← IO.wait job >>= IO.ofExcept
    unless result.exitCode == 0 do throw (IO.userError s!"fault regeneration failed: {result.stderr}")
    let (targetFaults, otherFaults) := (Array.range faults.size).partition fun i =>
      match faults[i]!.2.2 with
      | .target _ => true
      | _ => false
    let outputs ← runIndexed faults.size (targetFaults ++ otherFaults) workerCap fun i => do
      let (fault,id,scope) := faults[i]!
      let file := dir / s!"candidate-{i}.json"
      let candidate ← Planner.load file
      if ← file.pathExists then IO.FS.removeFile file
      let some f := contradiction? prep candidate id scope
        | throw (IO.userError s!"missing planner contradiction: {id}")
      return s!"Regenerated {fault}: Rejected {id}: {f.message}"
    for line in outputs do IO.println line

end Clannad.Verify
