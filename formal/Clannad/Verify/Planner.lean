import Clannad.Verify.SaveBindings
import Clannad.SafeTagSemantics
import Clannad.SaveFork
import Clannad.PlannerDispatch
import Clannad.PlannerResume
import Clannad.PlannerTarget
import Clannad.SkillPanels
import Clannad.RouteExclusion
import Clannad.RouteDeadline
import Clannad.Verify.Corpus
import Clannad.PlannerEntry
import Clannad.PlannerEffect

namespace Clannad.Verify.Planner
open Lean

structure Transfers where
  keys : Array String
  runs : Array (Array Gate)
  deriving FromJson, Inhabited

structure Resume where
  start : String
  current : Array (String × Option String)
  school : Array (String × Option String)
  orbs : Int
  clears : Array Nat
  accepted : Bool
  deriving FromJson, Inhabited

structure Binding where
  scriptMenuId : String
  parentId : String
  choiceNodes : Array (Option String)
  scope : Option Guide.ScriptGuard
  additionalScope : Option (Array Guide.ScriptGuard)
  dateWrites : Option (Array Guide.SourceLine)
  round : Option Guide.Round
  deriving FromJson, Inhabited

structure SaveArm where
  choice : String
  targets : Array String
  paths : RBMap String SavePath compare
  deriving FromJson, Inhabited

structure SavePoint where
  tests : Array Save.Test
  menu : String
  «section» : String
  scope : String
  arms : Array SaveArm
  replay : Option Bool := none
  deriving FromJson, Inhabited

structure SaveChoice where
  pick : String × String
  order : Nat
  deriving FromJson, Inhabited

structure Alternative where
  conditional : Option (Array String) := none
  choice : String
  targets : Array String
  deriving FromJson, Inhabited

structure Target where
  id : String
  kind : String
  flag : Option Nat := none
  eventKey : Option String := none
  eventMark : Option String := none
  routes : Option (Array (Array Gate)) := none
  deriving FromJson, Inhabited

structure EventBinding where
  key : String
  target : String
  flag : Nat
  deriving FromJson, Inhabited

structure Roots where
  school : String
  after : String
  deriving FromJson, Inhabited

structure EndingSummaryGate where
  kind : String
  menuId : Option String := none
  choiceIds : Option (Array (Option String)) := none
  nodeId : Option String := none
  present : Option Bool := none
  school : Option Bool := none
  minimum : Option Int := none
  maximum : Option Int := none
  exact : Option Int := none
  flag : Option Nat := none
  targetIds : Option (Array String) := none
  «matches» : Option Bool := none
  deriving FromJson, Inhabited, BEq

structure EndingSummaryAward where
  cardId : String
  flag : Nat
  orbs : Int
  spend : Option Bool := none
  firstClearOnly : Option Bool := none
  conditional : Option Bool := none
  requiredEnding : Option String := none
  via : Option (Array (String × String)) := none
  deriving FromJson, Inhabited

structure EndingSummaryConditionCard where
  alternative : Option Nat := none
  cardId : String
  branchId : String
  deriving FromJson, Inhabited, BEq

structure EndingSummary where
  id : String
  sectionId : String
  endingKind : String
  gates : Array EndingSummaryGate
  alternatives : Option (Array (Array EndingSummaryGate)) := none
  conditionCards : Array EndingSummaryConditionCard
  awards : Array EndingSummaryAward
  repeatOnlyFlag : Option Nat := none
  replayBranchFlag : Option Nat := none
  deriving FromJson, Inhabited

/-- A slot describes a discriminant within its ending family. Match the
complete answer set (including a bypass) at the physical menu. The
remaining approach conditions still belong to the full summary. -/
def tagAgrees (table : Guide.Menus) (s : EndingSummary) (tag : SafeTag.Label) : Bool :=
  let picked := fun (site : String) (i : Nat) (skip : Bool) => table.bindings.any fun m =>
    m.role == "live-choice" && m.scriptMenuId == site && m.choices.any fun opt =>
      opt.index == i && opt.nodeId.isSome && s.gates.any fun gt =>
        gt.kind == "choice" && gt.menuId == some m.parentId && gt.school != some true &&
        gt.choiceIds.any fun cs => cs.size == (if skip then 2 else 1) &&
          cs.contains opt.nodeId && cs.contains none == skip
  let held := fun (low full : Option Int) => s.gates.any fun gt =>
    gt == {kind := "orbs", minimum := low, exact := full, «matches» := some true}
  let roster := fun (f y : Bool) =>
    picked "0428:867" (if f then 0 else 1) (!f) && picked "0428:1261" (if y then 0 else 1) (!y)
  match tag.slot with
  | "withMei" | "withoutMei" =>
    let solo := tag.slot == "withoutMei"
    s.endingKind == "wish" && held (some 1) none && picked "6426:1929" solo.toNat solo
  | "minimum" => tag.count.isSome && held tag.count none
  | "exact" => tag.count.isSome && held none tag.count
  | "firstClear" => s.awards.any (fun a => a.flag == 9 && a.firstClearOnly == some true)
  | "repeatClear" => s.repeatOnlyFlag == some 9
  | "noEmbrace" => picked "6424:651" 0 true
  | "embrace" => picked "6424:651" 1 false
  | "kiss" => picked "1516:860" 0 false
  | "noCarving" => picked "1418:288" 0 true
  | "bothRecruits" => roster true true
  | "fukoOnly" => roster true false
  | "yoshinoOnly" => roster false true
  | "skipCourtyard" | "visitCourtyard" =>
    roster false false && picked "0415:1341" (tag.slot == "skipCourtyard").toNat false
  | "site" | "presentation" => true
  | _ => SafeTag.picks.any fun x => x.slot == tag.slot &&
      (Generated.program.fetch x.menu).any fun ins => picked (scriptKey x.menu.scene ins.line) x.index false

structure Preferences where
  preferred : Array String
  explore : Array String
  deriving FromJson, Inhabited

structure CampaignPolicy where
  schoolOrder : Array Nat
  afterOrbOrder : Array Nat
  refresh : String
  wish : String
  trueEnd : String
  completionKey : String
  deriving FromJson, Inhabited

structure Export where
  sections : Array String
  questions : RBMap String (Array String) compare
  clearTargets : RBMap String (Array String) compare
  schoolClear : Nat
  spend : Guide.SaveClear
  fullOrbRequirements : RBMap String (Array Gate) compare
  preferences : Preferences
  campaignPolicy : CampaignPolicy
  saveRequirements : RBMap String (Array Gate) compare
  savePoints : Array SavePoint
  saveChoices : RBMap String SaveChoice compare
  saveDates : RBMap String String compare
  roots : Roots
  targets : Array Target
  events : Array EventBinding
  hints : Array (Array String)
  clears : RBMap String String compare
  menus : Array Binding
  forks : RBMap String (RBMap String (Array Alternative) compare) compare
  nodes : Array Node
  school : Guide.SchoolSave
  transfers : Transfers
  endings : Array (String × Nat)
  completionKeys : RBMap String (Array String) compare
  resumes : Array Resume
  replayClear : Nat
  safeTags : RBMap String SafeTag.Label compare
  endingSummaries : Array EndingSummary
  deriving FromJson, Inhabited

def load (file : System.FilePath := "planner-graph.json") : IO Export := do
  unless ← file.pathExists do
    throw (IO.userError s!"missing {file}, run node ../scripts/planner/export-planner-graph.ts {file}")
  IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)

def eventFlagMap (g : Export) : EventFlags :=
  Std.HashMap.ofList (g.events.toList.map fun e => (e.key, e.flag))

abbrev Results := Std.HashMap String Finding

def record (out : Results) (id : String) (ok : Bool) (msg : String) : Results :=
  if out[id]?.any (fun f => (ok && f.status == "PASS") || f.status == "ERROR") then out else
  out.insert id (finding "planner" id (if ok then "PASS" else "ERROR") msg none)

def expect (out : Results) (id : String) : Results :=
  out.insertIfNew id (finding "planner" id "EVIDENCE_GAP" "no checked VM occurrence" none)

private def recordGap (out : Results) (id : String) (msg : String) : Results :=
  if out[id]?.any (fun f => f.status == "ERROR") then out else
  out.insert id (finding "planner" id "EVIDENCE_GAP" msg none)

private def transfer (g : Export) (events : EventFlags) (gates : List Gate)
    (s : Frame) (out : Results) : Results := Id.run do
  let mut out := out
  let mut decoded : History := {}
  for r in g.school.records do
    let value := Dispatch.answer s r
    if let some v := value then decoded := decoded.insert r.question v
    -- A zero bit can represent both absence and the fallback option.
    -- They must agree on every consuming school gate.
    let agrees := fun (gate : Gate) => gate.key != some r.question ||
      permits s gate events == permits {s with school := decoded} gate events
    out := record out ("school/" ++ r.question) (g.school.requires == 1 && s.g 1 == 1 &&
      g.transfers.keys.contains r.question &&
      (value == s.school[r.question]? || (s.school[r.question]?.isNone && value == r.fallback &&
        gates.all agrees)))
      s!"archive {value} vs School Life {s.school[r.question]?}"
  return record out "school/runs" ([s.school,decoded].all fun h => g.transfers.runs.any fun run =>
    run.all (permits {s with current := h} · events)) "joint School Life answers at VM load"

def resumeId (r : Resume) : String :=
  let fields := fun (h : Array (String × Option String)) =>
    String.intercalate "," ((h.qsort (·.1 < ·.1)).toList.map fun (k,v) => k ++ "=" ++ v.getD "-")
  s!"resume/{r.start}/{fields r.current}" ++
    (if r.school.isEmpty then "" else "/school/" ++ fields r.school) ++
    s!"/orbs/{r.orbs}/clears/" ++
    (if r.clears.isEmpty then "-" else String.intercalate "," ((r.clears.qsort (· < ·)).toList.map toString))

abbrev Picks := Dispatch.Picks

private def mergeFinding (prev next : Finding) : Finding :=
  if prev.status == "ERROR" then prev
  else if next.status == "ERROR" then next
  else if prev.status == "PASS" then prev
  else if next.status == "PASS" then next
  else prev

private def mergeResults (left right : Results) : Results :=
  right.fold (fun acc id f =>
    match acc[id]? with
    | some prev => acc.insert id (mergeFinding prev f)
    | none => acc.insert id f) left

private inductive FrameEvent where
  | enter
  | card (id : String)
  | transfer
  deriving Inhabited

/-- Replay a path on the VM once without consulting candidate `nodes`, recording
only the corpus-level frame events needed to rebuild `Frame` for any candidate. -/
private def traceFrameEvents (p : Program) (idx : Tags) (names : NameMode)
    (history : List Action) : Option (State × Array FrameEvent) := Id.run do
  let mut s : State := {names}
  let mut events : Array FrameEvent := #[]
  let mut mem : Choices := {}
  for a in history do
    if a matches .enter _ then events := events.push .enter
    if let some pos := s.cursor then
      for tag in idx.ordered[pos]?.getD #[] do
        if tag.card.matches s a mem then events := events.push (.card tag.card.id)
      if a == .advance && schoolTransfer p pos true then events := events.push .transfer
    mem := idx.record p mem s a
    let some t := transition p s a | return none
    s := t
  return some (s, events)

private def replayFrame (nodes : Nodes) (picks : Picks) (regs : Store)
    (events : Array FrameEvent) : Frame := Id.run do
  let mut frame : Frame := {}
  for ev in events do
    match ev with
    | .enter => frame := {school := frame.school}
    | .card id => frame := Dispatch.observe nodes picks frame id
    | .transfer => frame := {frame with school := frame.current}
  return {frame with regs}

/-- Repeat a witnessed run from a reachable title. Timing can change after
a clear, so consume inputs only when the VM actually asks for them. -/
private def revisit (p : Program) (title : Solver.Path) (inputs : List Action) (gate : Cursor)
    (fuel : Nat) : Option Solver.Path := Id.run do
  let mut s := title
  let mut pending := inputs
  let mut left := fuel
  while left > 0 do
    if s.state.cursor == some gate then return some s
    if let some pos := s.state.cursor then
      let n := p.narrationRoom pos
      if n > 0 then
        s := s.afterNarrations pos n
        left := left-n
        continue
    if let some next := s.step p .advance then s := next
    else
      let a :: rest := pending | return none
      let some next := s.step p a | return none
      s := next
      pending := rest
    left := left-1
  return none

private def repeatState (p : Program) (db : Corpus) (gate : Cursor) (flag : Nat)
    (history : List Action) : Option Solver.Path := Id.run do
  let cleared := fun (s : State) => s.regs.read ⟨.g,flag⟩ == 1
  for pt in db.pool[gate]?.getD #[] do
    if cleared pt.path.state then return some pt.path
  let mut inputs := []
  for a in history do
    if a matches .enter _ then inputs := []
    if a != .advance then inputs := a :: inputs
  for path in db.titles do
    if !cleared path.state then continue
    if let some s := revisit p path inputs.reverse gate (history.length*2) then
      if cleared s.state then return some s
  return none

private structure RepeatAwardWitness where
  repeatRegs : Store
  repeatEvents : Array FrameEvent
  repeatDelta : Int
  nextMatchesExit : Bool
  bypass : Option String
  deriving Inhabited

private structure FirstAwardWitness where
  priorFrom : String
  explicit : Bool
  origin : String
  repeatCheck : Option RepeatAwardWitness
  deriving Inhabited

private structure AwardWitness where
  startRegs : Store
  postRegs : Store
  firstEvents : Array FrameEvent
  firstDelta : Int
  firstCheck : Option FirstAwardWitness
  deriving Inhabited

private structure PreparedAward where
  ch : Guide.Section
  award : Guide.ClearAward
  cost : Bool
  witness : Option AwardWitness
  deriving Inhabited

private def prepareAward (p : Program) (c : Catalog) (idx : Tags) (db : Corpus)
    (ch : Guide.Section) (a : Guide.ClearAward) : PreparedAward := Id.run do
  let cost := (ch.lightOutcomes.getD #[]).any (·.cardId == a.cardId)
  let .ok (w,bs) := clearAwardBindings p c ch a | return ⟨ch,a,cost,none⟩
  let some hit := db.writes[w]? | return ⟨ch,a,cost,none⟩
  let tape := db.traces[hit.trace]!
  let history := tape.slice 0 (hit.start-1)
  let some (start,firstEvents) := traceFrameEvents p idx tape.names history | return ⟨ch,a,cost,none⟩
  let gate := Cursor.mk w.scene (w.pc-1)
  if start.cursor != some gate then return ⟨ch,a,cost,none⟩
  let some post := replay p start (List.replicate bs[0]!.span .advance) | return ⟨ch,a,cost,none⟩
  let delta := fun (s t : State) => t.regs.read ⟨.g,0⟩ - s.regs.read ⟨.g,0⟩
  let witness : AwardWitness := ⟨start.regs,post.regs,firstEvents,delta start post,none⟩
  let firstOnly : PreparedAward := ⟨ch,a,cost,some witness⟩
  if cost then return firstOnly
  let some prior := ch.edges.find? (·.to == a.cardId) | return firstOnly
  let some fork := ch.edges.find? (·.to == prior.fromId) | return firstOnly
  let explicit := (c.goals[fork.fromId]?.getD #[]).any (·.cursor == gate) ||
    c.nodes[fork.fromId]?.any fun n => (n.scriptPoints.getD #[]).any fun pt =>
      pt.predicate.any fun guard => (sceneId guard.scene).toOption == some gate.scene &&
        (p.fetch gate).any (·.line == guard.line)
  let origin := fork.fromId
  let repeatCheck : Option RepeatAwardWitness := do
    let path ← repeatState p db gate a.flag history
    let (repeated,repeatEvents) ← traceFrameEvents p idx path.state.names (Solver.expand path.moves)
    let next ← transition p repeated .advance
    let some ⟨_,.test _ exitPC⟩ := p.fetch gate | none
    let bypass := (ch.edges.find? fun e => e.fromId == origin && e.to != prior.fromId).map (·.to)
    return ⟨repeated.regs,repeatEvents,delta repeated next,
      next.cursor == some ⟨gate.scene,exitPC⟩,bypass⟩
  let firstCheck := some (FirstAwardWitness.mk prior.fromId explicit origin repeatCheck)
  return ⟨ch,a,cost,some {witness with firstCheck}⟩

private def evalAward (nodes : Nodes) (picks : Picks) (events : EventFlags) (pa : PreparedAward) (out : Results) : Results := Id.run do
  let a := pa.award
  let first := "award/" ++ a.cardId
  let again := "repeat/" ++ a.cardId
  let out := expect out first
  let out := if pa.cost then out else expect out again
  let some aw := pa.witness | return out
  let op := nodes[a.cardId]?.bind (·.award)
  let valid := op.any fun effect => effect.flag == a.flag && effect.orbs == aw.firstDelta &&
    aw.postRegs.read ⟨.g,effect.flag⟩ == 1 && aw.startRegs.read ⟨.g,effect.flag⟩ == 0
  let out := record out first valid s!"VM G[{a.flag}] set, orb delta {aw.firstDelta}"
  if pa.cost then return out
  let some fc := aw.firstCheck | return out
  let firstFrame := replayFrame nodes picks aw.startRegs aw.firstEvents
  let steps := enabled nodes firstFrame fc.origin events
  let out := record out first (fc.explicit && enabled nodes firstFrame fc.priorFrom events == [a.cardId] &&
    steps == [fc.priorFrom]) s!"first award blocked at {fc.origin}: {steps}"
  let some rc := fc.repeatCheck | return out
  let frame := replayFrame nodes picks rc.repeatRegs rc.repeatEvents
  let enabledAgain := enabled nodes frame fc.origin events
  -- Entering a bypass card still runs its compiled first-clear update.
  let compiledDelta := match enabledAgain with
    | [id] => match nodes[id]?.bind (·.award) with
      | some effect => if frame.g effect.flag == 0 then effect.orbs else 0
      | none => 0
    | _ => 0
  let ok := fc.explicit && compiledDelta == rc.repeatDelta && rc.nextMatchesExit && rc.repeatDelta == 0 &&
    enabledAgain == rc.bypass.toList && rc.bypass.any fun arm =>
      (pa.ch.edges.find? (·.fromId == arm)).any fun edge =>
        enabled nodes frame arm events == [edge.to]
  return record out again ok s!"VM G[{a.flag}] bypass at {fc.origin}, delta {rc.repeatDelta}, compiled delta {compiledDelta}, enabled {enabledAgain}"

/-- Resolve a physical answer independently of the compiled pick update.
A chapter alias may share the answer only within the same occurrence. -/
private def answers (table : Guide.Menus) : Std.HashMap String (String × String) := Id.run do
  let live := (table.bindings.filter (·.role == "live-choice")).qsort (·.parentId < ·.parentId)
  let mut picks := {}
  for m in live do
    let some first := live.find? (fun k => k.scriptMenuId == m.scriptMenuId &&
      k.scope == m.scope && k.additionalScope == m.additionalScope &&
      k.dateWrites == m.dateWrites && k.round == m.round) | continue
    for opt in m.choices do
      let some id := opt.nodeId | continue
      if opt.extra == some true then continue
      let value := (first.choices[opt.index]?.bind (·.nodeId)).getD id
      picks := picks.insert id (first.parentId,value)
  return picks

namespace Save

/-- Fast search is untrusted. Recheck the successful tape from the shared
state with full choice memory before recording any result. -/
private def propose (p : Program) (s : State) (d : Destination) (tape : InputTape) :
    Option Suffix := Id.run do
  let some start := fastTransition p (Solver.FastState.ofState s p.sceneTable.slotTable) (.choose d.option)
    | return none
  let mut u := start
  let mut moves := []
  let mut counts := {}
  let mut progress := RunProgress.start u.cursor u.stack
  repeat
    let some pos := u.cursor | return none
    let n := d.sites.foldl (fun n z => PackedReplay.before pos z.site.cursor n) (p.narrationRoom pos)
    if n > 0 then
      moves := Solver.push moves .advance n
      progress := progress.skip n
      u := {u with cursor := some ⟨pos.scene,pos.pc+n⟩}
      continue
    let some (a,next) := inputAt p tape counts pos | return none
    if d.sites.any (fun z => u.matches z.site a) then return some ⟨moves,a⟩
    let some v := fastTransition p u a | return none
    let some more := progress.input pos u.stack a v.cursor tape counts | return none
    progress := more
    counts := next
    moves := Solver.push moves a
    u := v
  return none

end Save

structure Fork where
  menu : String
  choice : String
  goal : String
  other : String
  target : String
  deriving Inhabited

def Fork.id (f : Fork) := s!"fork/{f.menu}/{f.choice}/{f.goal}/{f.other}/{f.target}"

private def associations (g : Export) : Array Fork := Id.run do
  let mut result := #[]
  for (choice,goals) in g.forks.toList do
    let menu := (g.menus.find? (·.choiceNodes.contains (some choice))).map (·.parentId)
    for (goal,alts) in goals.toList do
      for alt in alts do
        for target in alt.targets do
          result := result.push ⟨menu.getD "?",choice,goal,alt.choice,target⟩
  return result

/-- Check the two named answers at the same physical question. The
exported binding itself is checked separately by evalForkMenu. -/
private def paired (p : Program) (c : Catalog) (m : Guide.Menu) (f : Fork) : Bool := Id.run do
  unless m.role == "live-choice" && m.parentId == f.menu do return false
  let .ok pos := sceneId m.scene >>= (atLine p · m.menuLine) | return false
  let some (.menu _ opts) := (p.fetch pos).map Instr.op | return false
  let some i := (m.choices.find? (·.nodeId == some f.choice)).map (·.index) | return false
  let some j := (m.choices.find? (·.nodeId == some f.other)).map (·.index) | return false
  let bound := fun id k => (sitesFor c id).any fun z =>
    z.site.cursor == pos && z.site.action == some (.choose k)
  return i != j && opts.size == m.choices.size &&
    m.choices.toList.enum.all (fun (k,o) => o.index == k) && bound f.choice i && bound f.other j

/-- Contradictions only. Neither a failed exclusion search nor a successful
negative certificate supplies the concrete evidence required by the report.
Merge these diagnostics last so replay errors retain their trace details. -/
def auditPrefixes (p : Program) (c : Catalog) (table : Guide.Menus)
    (resumes : Array Resume) (claims : Array Fork) : Results := Id.run do
  let mut out : Results := {}
  if resumes.isEmpty && claims.isEmpty then return out
  let graph := Solver.buildGraph p #[]
  let picks := answers table
  for r in resumes do
    let bound := r.current.all fun (key,value) =>
      let sites := sitesFor c (value.getD key)
      value.all (fun id => picks[id]? == some (key,id)) && !sites.isEmpty &&
        sites.all fun z => match (p.fetch z.site.cursor).map Instr.op,z.site.action,value with
        | some (.menu _ opts),some (.choose i),some _ => i < opts.size
        | some (.menu ..),none,none => true
        | _,_,_ => false
    let impossible := bound && PlannerResume.excludes p graph c r.start r.current
    if r.accepted && impossible then
      out := record out (resumeId r) false "declared history is excluded at the scoped start"
    else if !r.accepted && !r.current.isEmpty && r.school.isEmpty && !impossible then
      out := record out (resumeId r) false "rejected history lacks a VM exclusion certificate"
  let mut checked : Std.HashMap (String × String) Bool := {}
  for f in claims do
    unless table.bindings.any (paired p c · f) do
      out := record out f.id false "fork requires distinct answers at one live VM menu"
      continue
    for (src,dst) in [(f.choice,f.goal),(f.other,f.target)] do
      let targets := sitesFor c dst
      if targets.isEmpty then continue
      if targets.any (fun z => (p.fetch z.site.cursor).isNone) then
        out := record out f.id false s!"missing VM target for {dst}"
        continue
      unless checked.contains (src,dst) do
        checked := checked.insert (src,dst) (RouteExclusion.certify p graph c src #[dst])
      if checked[(src,dst)]! then
        out := record out f.id false s!"VM excludes {dst} after {src} in the same run"
  return out

structure BaseSuggestions where
  nextSeq : Std.HashMap (Nat × Cursor × Action) Nat := {}
  nextId : Nat := 1
  byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  deriving Inhabited

private structure SuggestionChunk where
  nodes : Array (Nat × Cursor × Action) := #[(0, ⟨0,0⟩, .advance)]
  byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  deriving Inhabited

@[noinline] private def recordChunkCards (ids : Array String) (seqId : Nat) (tape : InputTape)
    (seen : Std.HashMap String (Std.HashSet Nat))
    (byCard : Std.HashMap String (Array (Nat × InputTape))) :
    Std.HashMap String (Std.HashSet Nat) × Std.HashMap String (Array (Nat × InputTape)) := Id.run do
  let mut seen := seen
  let mut byCard := byCard
  for id in ids do
    if (seen[id]?).any (·.contains seqId) then continue
    seen := seen.alter id fun s => some ((s.getD {}).insert seqId)
    byCard := byCard.alter id fun arr => some ((arr.getD #[]).push (seqId, tape))
  return (seen, byCard)

private def prepareSuggestionChunk (db : Corpus) (start stop : Nat) : SuggestionChunk := Id.run do
  let mut nodes : Array (Nat × Cursor × Action) := #[(0, ⟨0,0⟩, .advance)]
  let mut nextSeq : Std.HashMap (Nat × Cursor × Action) Nat := {}
  let mut seen : Std.HashMap String (Std.HashSet Nat) := {}
  let mut byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  for traceIdx in [start:stop] do
    let rows := db.observations[traceIdx]!
    let mut tape : InputTape := {}
    let mut seqId : Nat := 0
    for row in rows do
      match row with
      | .enter _ => tape := {}; seqId := 0
      | .input pos a =>
        tape := tape.alter pos fun arr => some ((arr.getD #[]).push a)
        let key := (seqId, pos, a)
        match nextSeq[key]? with
        | some nid => seqId := nid
        | none =>
          let nid := nodes.size
          nodes := nodes.push key
          nextSeq := nextSeq.insert key nid
          seqId := nid
      | .cards _ ids _ =>
        let (s', b') := recordChunkCards ids seqId tape seen byCard
        seen := s'
        byCard := b'
      | _ => pure ()
  return ⟨nodes, byCard⟩

private def mergeSuggestionChunks (chunks : Array SuggestionChunk) : BaseSuggestions := Id.run do
  let mut nextSeq : Std.HashMap (Nat × Cursor × Action) Nat := {}
  let mut nextId : Nat := 1
  let mut seen : Std.HashMap String (Std.HashSet Nat) := {}
  let mut byCard : Std.HashMap String (Array (Nat × InputTape)) := {}
  for chunk in chunks do
    let mut remap : Array Nat := Array.mkArray chunk.nodes.size 0
    for i in [1:chunk.nodes.size] do
      let (parent, pos, a) := chunk.nodes[i]!
      let gp := remap[parent]!
      let key := (gp, pos, a)
      match nextSeq[key]? with
      | some gid => remap := remap.set! i gid
      | none =>
        let gid := nextId
        nextId := nextId + 1
        nextSeq := nextSeq.insert key gid
        remap := remap.set! i gid
    for (id, entries) in chunk.byCard do
      for (localSeqId, tape) in entries do
        let gid := remap[localSeqId]!
        if (seen[id]?).any (·.contains gid) then continue
        seen := seen.alter id fun s => some ((s.getD {}).insert gid)
        byCard := byCard.alter id fun arr => some ((arr.getD #[]).push (gid, tape))
  return ⟨nextSeq, nextId, byCard⟩

/-- Precompute deduplicated corpus input tapes once per card ID. Reuse inputs
only by physical position, never the donor's registers, history or reachability. -/
private def prepareSuggestions (db : Corpus) : BaseSuggestions :=
  mergeSuggestionChunks #[prepareSuggestionChunk db 0 db.observations.size]

private def launchPrepareSuggestions (db : Corpus) :
    IO (Array (_root_.Task (Except IO.Error SuggestionChunk))) := do
  let n := db.observations.size
  if n == 0 then return #[]
  if n <= 64 then
    return #[← IO.asTask (IO.lazyPure fun _ => prepareSuggestionChunk db 0 n)]
  let chunkSize := max 1 ((n + 7) / 8)
  let mut jobs := #[]
  let mut pos := 0
  while pos < n do
    let start := pos
    let stop := min n (pos + chunkSize)
    jobs := jobs.push (← IO.asTask (IO.lazyPure fun _ => prepareSuggestionChunk db start stop))
    pos := stop
  return jobs

private def joinPrepareSuggestions (jobs : Array (_root_.Task (Except IO.Error SuggestionChunk))) :
    IO BaseSuggestions := do
  let mut chunks := Array.mkEmpty jobs.size
  for job in jobs do
    chunks := chunks.push (← IO.wait job >>= IO.ofExcept)
  return mergeSuggestionChunks chunks

@[noinline] private def recordGoalCards (goals : Std.HashSet String) (ids : Array String)
    (seqId : Nat) (tape : InputTape)
    (seen : Std.HashMap String (Std.HashSet Nat))
    (result : Std.HashMap String (Array InputTape)) :
    Std.HashMap String (Std.HashSet Nat) × Std.HashMap String (Array InputTape) := Id.run do
  let mut seen := seen
  let mut result := result
  for id in ids do
    if !goals.contains id || (seen[id]?).any (·.contains seqId) then continue
    seen := seen.alter id fun s => some ((s.getD {}).insert seqId)
    result := result.alter id fun arr => some ((arr.getD #[]).push tape)
  return (seen, result)

/-- Merge candidate guided observations ahead of precomputed corpus suggestions,
preserving the exact ordering and deduplication of `extra.observations ++ db.observations`. -/
private def mergeSuggestions (extra : Corpus) (base : BaseSuggestions) (goals : Std.HashSet String) :
    Std.HashMap String (Array InputTape) := Id.run do
  let mut result : Std.HashMap String (Array InputTape) := {}
  let mut seen : Std.HashMap String (Std.HashSet Nat) := {}
  let mut nextSeq := base.nextSeq
  let mut nextId := base.nextId
  for rows in extra.observations do
    let mut tape : InputTape := {}
    let mut seqId : Nat := 0
    for row in rows do
      match row with
      | .enter _ => tape := {}; seqId := 0
      | .input pos a =>
        tape := tape.alter pos fun arr => some ((arr.getD #[]).push a)
        let key := (seqId, pos, a)
        match nextSeq[key]? with
        | some nid => seqId := nid
        | none =>
          let nid := nextId
          nextId := nextId + 1
          nextSeq := nextSeq.insert key nid
          seqId := nid
      | .cards _ ids _ =>
        let (s', r') := recordGoalCards goals ids seqId tape seen result
        seen := s'
        result := r'
      | _ => pure ()
  for id in goals do
    for (seqId, tape) in base.byCard[id]?.getD #[] do
      if (seen[id]?).any (·.contains seqId) then continue
      seen := seen.alter id fun s => some ((s.getD {}).insert seqId)
      result := result.alter id fun arr => some ((arr.getD #[]).push tape)
  return result

-- Hot replay helpers (`Reached`, `fastTransition`, `PreparedCardSites`, `prepareCardSites`,
-- `recordChoiceFast`, `runArm`, `guided`) live in `Clannad.Verify.PlannerHot` so they stay at `-O3`.

@[noinline] private def initForkGroupState (c : Catalog) (awards : Array Guide.ClearAward)
    (entries : Array (Guide.Menu × Array Fork)) :
    Results × Std.HashMap String PreparedCardSites × Std.HashMap String Guide.ClearAward := Id.run do
  let mut out : Results := {}
  let mut sitesByCard : Std.HashMap String PreparedCardSites := {}
  let mut awardByCard : Std.HashMap String Guide.ClearAward := {}
  for a in awards do
    unless awardByCard.contains a.cardId do awardByCard := awardByCard.insert a.cardId a
  let cacheSites := fun (m : Std.HashMap String PreparedCardSites) (id : String) =>
    if m.contains id then m else m.insert id (prepareCardSites (sitesFor c id))
  for (_, claims) in entries do
    for f in claims do
      out := expect out f.id
      sitesByCard := cacheSites (cacheSites (cacheSites (cacheSites sitesByCard f.choice) f.other) f.goal) f.target
  return (out, sitesByCard, awardByCard)

@[noinline] private def evalForkClaim (p : Program) (m : Guide.Menu)
    (sitesByCard : Std.HashMap String PreparedCardSites)
    (awardByCard : Std.HashMap String Guide.ClearAward)
    (tapes : Std.HashMap String (Array InputTape))
    (pt : Checkpoint) (n guidedCount : Nat) (f : Fork)
    (cache : Std.HashMap (String × String) Reached) (out : Results) :
    Std.HashMap (String × String) Reached × Results := Id.run do
  let some i := (m.choices.find? (·.nodeId == some f.choice)).map (·.index) | return (cache, out)
  let some j := (m.choices.find? (·.nodeId == some f.other)).map (·.index) | return (cache, out)
  let s := pt.path.state
  let visible := fun id idx =>
    ((sitesByCard[id]?.map (·.sites)).getD #[]).any (·.matches s (.choose idx) pt.memory) &&
    (transition p s (.choose idx)).isSome
  if i == j || !visible f.choice i || !visible f.other j then return (cache, out)
  let mut cache := cache
  let mut out := out
  -- After a witness, only a deterministic exclusion can change the
  -- verdict. Check that arm first and stop at the next player input.
  if out[f.id]!.status == "PASS" then
    let key := (f.other, f.target)
    if !cache.contains key then
      let result := runArm p pt (.choose j) (sitesByCard[f.target]?.getD {})
        awardByCard[f.target]? {} true
      unless result matches .excluded _ do return (cache, out)
      cache := cache.insert key result
    unless cache[key]! matches .excluded _ do return (cache, out)
  let source := if n < guidedCount then "guided" else "corpus"
  let origin := s!"{m.scriptMenuId} {source} trace {pt.hit.trace} step {pt.hit.start}, orbs {s.regs.read ⟨.g, 0⟩}"
  for (opt, id, k) in [(f.choice, f.goal, i), (f.other, f.target, j)] do
    if !cache.contains (opt, id) then
      let sites := sitesByCard[id]?.getD {}
      let award := awardByCard[id]?
      let mut result := Reached.unknown
      for tape in tapes[id]?.getD #[{}] do
        result := runArm p pt (.choose k) sites award tape
        unless result matches .unknown do break
      cache := cache.insert (opt, id) result
    unless cache[(opt, id)]! matches .hit _ do break
  let .hit left := cache[(f.choice, f.goal)]! | return (cache, out)
  match cache[(f.other, f.target)]! with
  | .hit right => out := record out f.id true s!"{origin}: {left}, {right}"
  | .excluded msg => out := record out f.id false s!"{origin}: {left}, option {j} {msg}"
  | .unknown => pure ()
  return (cache, out)

@[noinline] private def evalForkMenu (p : Program) (g : Export)
    (sitesByCard : Std.HashMap String PreparedCardSites)
    (awardByCard : Std.HashMap String Guide.ClearAward)
    (extra db : Corpus) (tapes : Std.HashMap String (Array InputTape))
    (m : Guide.Menu) (initPending : Array Fork) (out : Results) : Results := Id.run do
  let mut out := out
  let mut pending := initPending
  let binding := g.menus.find? (fun b => b.parentId == m.parentId && b.scriptMenuId == m.scriptMenuId)
  unless binding.any (fun b => b.scriptMenuId == m.scriptMenuId && b.scope == m.scope &&
      b.additionalScope == m.additionalScope && b.dateWrites == m.dateWrites && b.round == m.round &&
      b.choiceNodes == m.choices.map (·.nodeId)) do
    for f in pending do out := record out f.id false s!"{m.scriptMenuId} scoped binding differs from source"
    return out
  let .ok pos := sceneId m.scene >>= (atLine p · m.menuLine) | return out
  let guidedPoints := extra.pool[pos]?.getD #[]
  let points := guidedPoints ++ (db.pool[pos]?.getD #[])
  for pt in points, n in [:points.size] do
    let mut cache : Std.HashMap (String × String) Reached := {}
    for f in pending do
      let (nextCache, nextOut) := evalForkClaim p m sitesByCard awardByCard tapes pt n guidedPoints.size f cache out
      cache := nextCache
      out := nextOut
    pending := pending.filter fun f => out[f.id]!.status != "ERROR"
    if pending.isEmpty then break
  return out

/-- Evaluate all live-choice bindings that share one `parentId` sequentially so
any shared menu claims preserve exact sequential precedence. -/
private def evalForkGroup (p : Program) (c : Catalog) (g : Export) (awards : Array Guide.ClearAward)
    (extra db : Corpus) (tapes : Std.HashMap String (Array InputTape))
    (entries : Array (Guide.Menu × Array Fork)) : Results := Id.run do
  let (initOut, sitesByCard, awardByCard) := initForkGroupState c awards entries
  let mut out := initOut
  for (m, initPending) in entries do
    out := evalForkMenu p g sitesByCard awardByCard extra db tapes m initPending out
  return out

private def groupForkMenus (table : Guide.Menus) (claims : Array Fork) :
    Array (Array (Guide.Menu × Array Fork)) := Id.run do
  let mut order : Array String := #[]
  let mut grouped : Std.HashMap String (Array (Guide.Menu × Array Fork)) := {}
  for m in table.bindings do
    if m.role != "live-choice" then continue
    let pending := claims.filter fun f => f.menu == m.parentId &&
      [f.choice,f.other].all fun id => m.choices.any (·.nodeId == some id)
    if pending.isEmpty then continue
    unless grouped.contains m.parentId do order := order.push m.parentId
    grouped := grouped.insert m.parentId ((grouped[m.parentId]?.getD #[]).push (m,pending))
  return order.map fun parentId => grouped[parentId]!

/-- Immutable, corpus-only planner facts shared across candidate evaluations.
Contains no candidate-dependent verdicts (`nodes`, `edges`, `gates`, `resumes`,
`hints`, `forks`, or `awards` effects). -/
structure PreparedCorpus where
  program : Program
  catalog : Catalog
  book : Array Guide.Section
  table : Guide.Menus
  db : Corpus
  picks : Picks
  idx : Tags
  forks : Std.HashMap String (Array String)
  shared : Std.HashSet String
  exits : Std.HashSet String
  baseExpected : Results
  awards : Array PreparedAward
  clearAwards : Array Guide.ClearAward
  baseSuggestions : BaseSuggestions
  targetCfg : Option (Std.HashSet Cursor × Solver.Graph) := none
  saves : Option Guide.SaveData := none
  deriving Inhabited

private def prepareSkeleton (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (baseIdx : Option Tags := none) :
    Picks × Tags × Std.HashMap String (Array String) × Std.HashSet String ×
      Std.HashSet String × Results × Array (Guide.Section × Guide.ClearAward) × Array Guide.ClearAward := Id.run do
  let picks := answers table
  let idx := baseIdx.getD (tags p book c)
  let mut forks : Std.HashMap String (Array String) := {}
  let mut shared : Std.HashSet String := {}
  let mut exits : Std.HashSet String := {}
  let mut baseExpected : Results := {}
  for m in table.bindings do
    if m.role == "live-choice" && m.choices.any (fun opt =>
        opt.nodeId.isNone && opt.outcome.any (·.kind == "exit")) then
      exits := exits.insert m.parentId
      baseExpected := expect baseExpected ("exit/" ++ m.parentId)
    if m.role != "live-choice" || !(table.bindings.any fun other =>
        other.scriptMenuId == m.scriptMenuId && other.additionalScope.isSome) then continue
    shared := shared.insert m.parentId
    for opt in m.choices do
      if let some id := opt.nodeId then shared := shared.insert id
  let mut awardPairs := #[]
  let mut clearAwards := #[]
  for ch in book do
    for a in ch.clearAwards.getD #[] do
      awardPairs := awardPairs.push (ch,a)
      clearAwards := clearAwards.push a
    for n in ch.nodes do
      if exits.contains n.id then
        forks := forks.insert n.id ((ch.edges.filter (·.fromId == n.id)).map (·.to))
        continue
      if n.kind != "condition" && !shared.contains n.id then continue
      let arms := (ch.edges.filter (·.fromId == n.id)).map (·.to)
      if arms.isEmpty then continue
      forks := forks.insert n.id arms
      for arm in arms do baseExpected := expect baseExpected (n.id ++ "/" ++ arm)
  return (picks,idx,forks,shared,exits,baseExpected,awardPairs,clearAwards)

private def buildTargetCfg (p : Program) (c : Catalog) (book : Array Guide.Section) :
    Option (Std.HashSet Cursor × Solver.Graph) := Id.run do
  let mut targetObs : Array Observation := #[]
  let mut anchors : Std.HashSet Cursor := {}
  let mut seenIds : Std.HashSet String := {}
  for ch in book do
    for n in ch.nodes do
      if n.targetRule.isSome && !seenIds.contains n.id then
        seenIds := seenIds.insert n.id
        for site in sitesFor c n.id do
          targetObs := targetObs.push site.site
          anchors := anchors.insert site.site.cursor
  if targetObs.isEmpty then
    return none
  return some (anchors, Solver.buildGraph p targetObs)

def prepareWithSuggestions (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseSuggestions : BaseSuggestions) (baseIdx : Option Tags := none) : PreparedCorpus :=
  let (picks,idx,forks,shared,exits,baseExpected,awardPairs,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let awards := awardPairs.map fun (ch,a) => prepareAward p c idx db ch a
  ⟨p,c,book,table,db,picks,idx,forks,shared,exits,baseExpected,awards,clearAwards,baseSuggestions,none,none⟩

def preparePure (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) : PreparedCorpus :=
  prepareWithSuggestions p c book table db (prepareSuggestions db) baseIdx

def prepare (p : Program) (c : Catalog) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) : IO PreparedCorpus := do
  let (picks,idx,forks,shared,exits,baseExpected,awardPairs,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let suggestionTasks ← launchPrepareSuggestions db
  let targetCfgTask ← IO.asTask (IO.lazyPure fun _ => buildTargetCfg p c book)
  let awardTasks ← awardPairs.mapM fun (ch,a) =>
    IO.asTask (IO.lazyPure fun _ => prepareAward p c idx db ch a)
  let mut awards := Array.mkEmpty awardTasks.size
  for task in awardTasks do
    awards := awards.push (← IO.wait task >>= IO.ofExcept)
  let baseSuggestions ← joinPrepareSuggestions suggestionTasks
  let targetCfg ← IO.wait targetCfgTask >>= IO.ofExcept
  return ⟨p,c,book,table,db,picks,idx,forks,shared,exits,baseExpected,awards,clearAwards,baseSuggestions,targetCfg,none⟩

private abbrev Monitors := Std.HashMap String (Guide.ConditionFormula × List Dispatch.Atom)

-- Table certificates and replay must use identical domains, including
-- the seen-only value of a question that can also be answered.
private def writerValues (nodes : Nodes) (ps : Picks) : Dispatch.Values :=
  nodes.fold (fun m id a => if a.seen == some true && m.contains id then
    m.insert id (id :: m[id]?.getD []) else m) (Dispatch.values ps)

private def monitors (prep : PreparedCorpus) (nodes : Nodes) : Monitors := Id.run do
  let vs := writerValues nodes prep.picks
  let mut out := {}
  for (id,_) in prep.forks do
    let some n := prep.catalog.nodes[id]? | continue
    let some f := n.conditionFormula | continue
    unless FormulaTruth.localOnly f do continue
    if let some atoms := Dispatch.atoms prep.picks vs prep.catalog n f then
      out := out.insert id (f,atoms)
  return out

@[noinline] private def evalCardsRow (prep : PreparedCorpus) (watch : Monitors) (nodes : Nodes) (events : EventFlags)
    (flags : List Nat) (endings : Std.HashMap String Nat)
    (resumesByStart : Std.HashMap String (Array Resume))
    (trace : Nat) (ch : String) (ids : Array String) (step : Nat)
    (s : Frame) (reached0 : Std.HashSet String) (forced0 : Std.HashMap String String)
    (last0 : Std.HashMap String (String × Frame)) (out0 : Results) :
    Frame × Std.HashSet String × Std.HashMap String String ×
      Std.HashMap String (String × Frame) × Results := Id.run do
  let c := prep.catalog
  let picks := prep.picks
  let forks := prep.forks
  let shared := prep.shared
  let exits := prep.exits
  let mut reached := reached0
  let mut forced := forced0
  let mut last := last0
  let mut out := out0
  if let some (src, before) := last[ch]? then
    last := last.erase ch
    let arms := forks[src]!
    let actual := ids.filter arms.contains
    if actual.size != 1 then
      out := record out ("frame/" ++ src) false
        s!"VM trace {trace} step {step}, expected one next arm from {arms}, saw {ids}"
    if let #[dst] := actual then
      let choices := enabled nodes before src events
      if let some (f,atoms) := watch[src]? then
        let log := (prep.db.formulaHits[dst]?.getD #[]).find? fun h =>
          h.hit.trace == trace && h.hit.start == step
        match log with
        | none => out := recordGap out ("frame/" ++ src) "missing VM arm observation"
        | some h =>
          unless Dispatch.compatibleLog atoms before f h.events do
            out := record out ("frame/" ++ src) false
              s!"VM trace {trace} step {step}, planner history differs from the earlier formula observations"
      let menu := exits.contains src || (shared.contains src && !picks.contains src)
      let ok := if menu then choices.contains dst else choices == [dst]
      if let some ref := c.nodes[src]?.bind (·.conditionRef) then
        if let #[edge] := c.chapters[ch]!.edges.filter (·.fromId == dst) then
          forced := forced.insert edge.to ref.nodeId
      -- A direct continuation without a choice card retains the
      -- menu visit. A bypass would have no answer at all.
      if exits.contains src && !picks.contains dst then
        out := record out ("exit/" ++ src) (ok && s.current[src]? == some src)
          s!"VM trace {trace} step {step}, direct exit to {dst}"
      out := record out (src ++ "/" ++ dst) ok
        s!"VM trace {trace} step {step}, enabled {choices}"
  for id in ids do
    if forks.contains id then
      if let some (other,_) := last[ch]? then
        out := record out ("frame/" ++ other) false
          s!"VM trace {trace} step {step}, simultaneous forks {other} and {id} in {ch}"
      else
        last := last.insert ch (id, s)
    if endings.contains id then reached := reached.insert id
    for r in resumesByStart[id]?.getD #[] do
      if !r.school.all (fun (k, v) => s.school[k]? == v) ||
          s.g 0 != r.orbs || flags.any (fun flag => r.clears.contains flag != (s.g flag != 0)) then continue
      let differences := r.current.filter fun (k, v) => s.current[k]? != v
      -- Require all other supplied facts and an executed forcing
      -- arm. A different answer alone never refutes a partial map.
      let contradiction := differences.any fun (question, choice) =>
        let observed := s.current[question]?
        let dst := if observed.isSome then question else id
        observed.isSome != choice.isSome && forced[dst]?.any fun key =>
          r.current.contains (key, s.current[key]?)
      if differences.isEmpty || (differences.size == 1 && contradiction) then
        out := record out (resumeId r) (r.accepted == differences.isEmpty)
          s!"VM trace {trace} step {step}, mismatches {reprStr differences}, accepted={r.accepted}"
    let compiled := nodes[id]?.bind (·.pick)
    if compiled != picks[id]? then
      out := record out ("pick/" ++ id) false s!"VM choice {picks[id]?}, compiled {compiled}"
  return (Dispatch.replay nodes picks s (.cards ch ids step), reached, forced, last, out)

@[noinline] private def evalObservationTrace (prep : PreparedCorpus) (watch : Monitors)
    (loadSchool : Frame → Results → Results) (nodes : Nodes)
    (events : EventFlags) (flags : List Nat) (endings : Std.HashMap String Nat)
    (resumesByStart : Std.HashMap String (Array Resume))
    (trace : Nat) (out0 : Results) : Results := Id.run do
  let rows := prep.db.observations[trace]!
  let mut out := out0
  let mut s : Frame := {}
  let mut written : Std.HashSet Nat := {}
  let mut reached : Std.HashSet String := {}
  let mut forced : Std.HashMap String String := {}
  let mut last : Std.HashMap String (String × Frame) := {}
  for row in rows do
    match row with
    | .input .. => continue
    | .enter regs =>
      last := {}
      written := {}
      reached := {}
      forced := {}
      s := Dispatch.replay nodes prep.picks s (.enter regs)
    | .global i v =>
      s := Dispatch.replay nodes prep.picks s (.global i v)
      if v == 1 then written := written.insert i
    | .transfer save =>
      if save then s := Dispatch.replay nodes prep.picks s (.transfer true)
      else out := loadSchool s out
    | .cards ch ids step =>
      let (s', reached', forced', last', out') :=
        evalCardsRow prep watch nodes events flags endings resumesByStart trace ch ids step s reached forced last out
      s := s'
      reached := reached'
      forced := forced'
      last := last'
      out := out'
    -- The clear write can precede or follow its presentation card.
    for id in reached do
      let flag := endings[id]!
      if written.contains flag then
        let op := nodes[id]?.bind (·.award)
        out := record out ("clear/" ++ id) (op.any fun a => a.flag == flag && a.orbs == 0)
          s!"VM trace {trace} wrote G[{flag}] in the ending run"
  return out

def evalObservationRange (prep : PreparedCorpus) (g : Export) (nodes : Nodes)
    (flags : List Nat) (endings : Std.HashMap String Nat)
    (resumesByStart : Std.HashMap String (Array Resume)) (start stop : Nat) : Results := Id.run do
  let events := eventFlagMap g
  let mut out : Results := {}
  let watch := monitors prep nodes
  let loadSchool := transfer g events (schoolGates g.nodes)
  for trace in [start:stop] do
    out := evalObservationTrace prep watch loadSchool nodes events flags endings resumesByStart trace out
  return out

/-- Walk forward from an award independently of the producer's reverse
outcome labels. An award shared by divergent endings or an exit from this
section does not belong to either ending's summary. -/
private def exclusiveToEnding (nodes : Nodes) (onPath : Std.HashSet String)
    (award ending : String) (automatic : Bool := false) : Bool := Id.run do
  let mut todo := [award]
  let mut seen : Std.HashSet String := {}
  while !todo.isEmpty do
    let id :: rest := todo | break
    todo := rest
    if !onPath.contains id then return false
    if id == ending || seen.contains id then continue
    seen := seen.insert id
    let some n := nodes[id]? | return false
    if automatic && (n.pick.isSome || n.edges.size != 1 || !(n.gates.getD #[]).isEmpty ||
        n.edges.any fun e => !(e.gates.getD #[]).isEmpty || e.unresolved == some true) then return false
    for edge in n.edges do todo := edge.to :: todo
  return true

-- All projections use the same worklist. Each caller chooses the admissible
-- edges, including whether unresolved links are meaningful for that query.
private def reachableIds (starts : Array String) (next : String → Array String)
    (stop : Option String := none) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut queue : Array String := #[]
  for s in starts do
    if !seen.contains s then
      seen := seen.insert s
      queue := queue.push s
  let mut head : Nat := 0
  while head < queue.size do
    let u := queue[head]!
    head := head + 1
    if stop == some u then break
    for v in next u do
      unless seen.contains v do
        seen := seen.insert v
        queue := queue.push v
  return seen

private structure EndingPaths where
  nodes : Nodes
  entries : Array String
  onPath : Std.HashSet String
  ending : String

-- A predicate is compulsory exactly when deleting its matches disconnects
-- the entries from the target. An empty entry set cannot establish a claim.
private def EndingPaths.holdsUntil (p : EndingPaths) (target : String)
    (nodePred : Node → Bool) (edgePred : Node → Edge → Bool) : Bool := Id.run do
  if p.entries.isEmpty then return false
  let allowed := fun id => !(p.nodes[id]?.any nodePred)
  let next := fun id => match p.nodes[id]? with
    | none => #[]
    | some n => n.edges.filterMap fun e =>
      if p.onPath.contains e.to && !edgePred n e && allowed e.to then some e.to else none
  return !(reachableIds (p.entries.filter allowed) next (some target)).contains target

private def EndingPaths.every (p : EndingPaths) (np : Node → Bool) (ep : Edge → Bool) :=
  p.holdsUntil p.ending np (fun _ => ep)

private def EndingPaths.anyMatch (p : EndingPaths) (np : Node → Bool) (ep : Edge → Bool) : Bool :=
  p.onPath.toList.any fun id => p.nodes[id]?.any fun n =>
    np n || n.edges.any fun e => p.onPath.contains e.to && ep e

private def gateTests (pred : Gate → Bool) : (Node → Bool) × (Edge → Bool) :=
  (fun n => (n.gates.getD #[]).any pred, fun e => (e.gates.getD #[]).any pred)

private def EndingPaths.requiresGate (p : EndingPaths) (pred : Gate → Bool) :=
  let (np,ep) := gateTests pred
  p.every np ep

private def EndingPaths.hasGate (p : EndingPaths) (pred : Gate → Bool) :=
  let (np,ep) := gateTests pred
  p.anyMatch np ep

private def gateMatchers (gt : EndingSummaryGate) : (Node → Bool) × (Edge → Bool) :=
  match gt.kind with
  | "choice" =>
    match gt.menuId, gt.choiceIds with
    | some m, some cs =>
      let wantSchool := gt.school.getD false
      let matchHist (pg : Gate) : Bool :=
        pg.kind == "history" && pg.key == some m && (pg.school.getD false) == wantSchool &&
        (pg.accepts.getD #[]).all (cs.contains ·)
      let nodePred (pn : Node) : Bool :=
        let isPick := !wantSchool && (pn.pick.any fun (pm, pc) => pm == m && cs.contains (some pc))
        isPick || (pn.gates.getD #[]).any matchHist
      (nodePred, fun ed => (ed.gates.getD #[]).any matchHist)
    | _, _ => (fun _ => false, fun _ => false)
  | "observed" =>
    match gt.nodeId, gt.present with
    | some nid, some pres =>
      let wantSchool := gt.school.getD false
      let matchHist (pg : Gate) : Bool :=
        pg.kind == "history" && pg.key == some nid && (pg.school.getD false) == wantSchool &&
        pg.accepts.any fun arr => !arr.isEmpty && arr.all (·.isSome == pres)
      gateTests matchHist
    | _, _ => (fun _ => false, fun _ => false)
  | "orbs" =>
    let matchOrbs (pg : Gate) : Bool :=
      pg.kind == "progress" && pg.matches == gt.matches &&
      pg.requirement.any fun r =>
        r.kind == "orbs" && r.minimum == gt.minimum && r.maximum == gt.maximum && r.exact == gt.exact
    gateTests matchOrbs
  | "clear" =>
    let matchClear (pg : Gate) : Bool :=
      pg.kind == "clear" && pg.flag == gt.flag && pg.matches == gt.matches
    gateTests matchClear
  | _ => (fun _ => false, fun _ => false)

private def EndingPaths.checkGate (p : EndingPaths) (g : Export)
    (endingsByFlag : Std.HashMap Nat (Array String)) (gt : EndingSummaryGate)
    (requireUniversal : Bool) : Array String := Id.run do
  let nodes := p.nodes
  let onPath := p.onPath
  let mut gErrs : Array String := #[]
  let (nodePred, edgePred) := gateMatchers gt
  let witnessed := fun _ : Unit =>
    if requireUniversal then p.every nodePred edgePred else p.anyMatch nodePred edgePred
  match gt.kind with
  | "choice" =>
    match gt.menuId, gt.choiceIds with
    | some m, some cs =>
      -- History also records observations as (node, node). Only a
      -- bound menu can justify a choice label. A skipped menu has no
      -- physical answer and needs a separate history witness below.
      let menus := g.menus.filter (·.parentId == m)
      let valid := fun c => nodes.contains c && menus.any (·.choiceNodes.contains (some c))
      if !nodes.contains m || menus.isEmpty || cs.isEmpty || !cs.all (·.all valid) then
        gErrs := gErrs.push s!"invalid choice gate menu={m}"
      else
        let wantSchool := gt.school.getD false
        -- A direct menu can be absent without a downstream history
        -- check. Require a real bypass and verify the only viable
        -- answer on every path through that menu.
        let optionalPick := requireUniversal && !wantSchool && cs.contains none &&
          cs.size == 2 && onPath.contains m &&
          !p.every (fun n => n.id == m) (fun _ => false) &&
          nodes[m]?.any fun n =>
            n.edges.size > 1 && (n.edges.filter fun ed => onPath.contains ed.to).size == 1 &&
            n.edges.all fun ed =>
              nodes[ed.to]?.bind (·.pick) == some (m, ed.to) &&
              onPath.contains ed.to == cs.contains (some ed.to)
        for opt in cs do
          let direct := match opt with
            | some c => !wantSchool && onPath.contains c && nodes[c]?.bind (·.pick) == some (m, c)
            | none => optionalPick
          unless direct || p.hasGate (fun pg =>
              pg.kind == "history" && pg.key == some m && (pg.school.getD false) == wantSchool &&
              pg.accepts.any (·.contains opt)) do
            gErrs := gErrs.push s!"choice gate {m} -> {opt.getD "null"} not witnessed on paths to {p.ending}"
        if requireUniversal && !optionalPick && !p.every nodePred edgePred then
          gErrs := gErrs.push s!"choice gate {m} does not hold on all paths to {p.ending}"
    | _, _ => gErrs := gErrs.push "malformed choice gate"
  | "observed" =>
    match gt.nodeId, gt.present with
    | some nid, some _ =>
      if !(nodes[nid]?.any (·.seen == some true)) then
        gErrs := gErrs.push s!"untracked observed gate node {nid}"
      else unless witnessed () do
        gErrs := gErrs.push s!"observed gate {nid} failed path check for {p.ending}"
    | _, _ => gErrs := gErrs.push "malformed observed gate"
  | "orbs" =>
    unless witnessed () do gErrs := gErrs.push s!"orbs gate failed path check for {p.ending}"
  | "clear" =>
    match gt.flag, gt.targetIds with
    | some f, some tids =>
      let fromEndings := endingsByFlag[f]?.getD #[]
      let expTids := if !fromEndings.isEmpty then fromEndings else
        match g.clears.find? (toString f) with | some t => #[t] | none => #[]
      if tids.isEmpty || tids.size != expTids.size ||
          !expTids.all (tids.contains ·) || !tids.all (expTids.contains ·) then
        gErrs := gErrs.push s!"clear gate flag {f} targetIds mismatch"
      unless witnessed () do gErrs := gErrs.push s!"clear gate flag {f} failed path check for {p.ending}"
    | _, _ => gErrs := gErrs.push "malformed clear gate"
  | other => gErrs := gErrs.push s!"unknown gate kind {other}"
  return gErrs

-- Only facts expressible in the summary are candidates for a path cut.
-- Repeat, replay and collection guards have dedicated summary fields.
private def summaryFact (g : Export) (s : EndingSummary) (pg : Gate) : Option EndingSummaryGate := do
  match pg.kind with
  | "clear" =>
    let flag ← pg.flag
    if flag == g.replayClear || (pg.matches == some true && s.repeatOnlyFlag == some flag) ||
        (pg.matches == some false && s.awards.any (·.flag == flag)) then failure
    return {kind := "clear", flag := some flag, «matches» := pg.matches}
  | "progress" =>
    let r ← pg.requirement
    guard (r.kind == "orbs")
    return {kind := "orbs", minimum := r.minimum, maximum := r.maximum, exact := r.exact, «matches» := pg.matches}
  | "history" =>
    let key ← pg.key
    let cs ← pg.accepts
    guard (!cs.isEmpty)
    if let some domain := g.questions.find? key then
      guard (!(cs.contains none && domain.all fun c => cs.contains (some c)))
      return {kind := "choice", menuId := some key, choiceIds := some cs, school := pg.school}
    let present := !cs.contains none
    guard (cs.all (·.isSome == present))
    return {kind := "observed", nodeId := some key, present := some present, school := pg.school}
  | _ => none

private def EndingPaths.checkCompleteness (p : EndingPaths) (g : Export) (s : EndingSummary) :
    Array String := Id.run do
  let mut errs := #[]
  let arms := s.alternatives.getD #[]
  let mut facts : Array EndingSummaryGate := #[]
  let mut formulas : Std.HashSet String := {}
  let mut boundary : Std.HashSet (String × String) := {}
  let basin := p.onPath.filter fun id => id == p.ending ||
    (s.endingKind != "wish" && exclusiveToEnding p.nodes p.onPath id p.ending)
  for id in p.onPath.toList do
    let some n := p.nodes[id]? | continue
    let viable := n.edges.filter fun e => p.onPath.contains e.to
    if let some (m,c) := n.pick then
      facts := facts.push {kind := "choice", menuId := some m, choiceIds := some #[some c]}
    -- Parallel history clauses are represented by the condition card. Do
    -- not count those clauses as independent menu checks in a path cut.
    if viable.size > 1 && viable.all (fun e => e.basis.isSome && e.to == viable[0]!.to) then
      formulas := formulas.insert id
    -- Entry guards select the section itself.
    unless p.entries.contains id do
      facts := facts ++ (n.gates.getD #[]).filterMap (summaryFact g s)
    for e in viable do
      for pg in e.gates.getD #[] do
        if formulas.contains id && pg.kind == "history" then continue
        if let some gt := summaryFact g s pg then facts := facts.push gt
      -- Parallel clauses of one condition are a single transition.
      if !basin.contains id && basin.contains e.to then boundary := boundary.insert (id,e.to)
    if let some e := viable[0]? then
      if n.menu == some true && n.edges.size > 1 && viable.size == 1 &&
          n.edges.all (fun ed => p.nodes[ed.to]?.bind (·.pick) == some (id,ed.to)) &&
          !p.every (·.id == id) (fun _ => false) then
        let shown := arms.flatten.any fun gt =>
          gt.kind == "choice" && gt.menuId == some id && gt.choiceIds.any (·.contains (some e.to))
        unless shown || s.gates.any (fun gt => gt.kind == "choice" && gt.menuId == some id &&
            gt.school != some true && gt.choiceIds.any fun cs => cs.contains none && cs.contains (some e.to)) do
          errs := errs.push s!"missing optional choice {id} -> {e.to}"
  for gt in facts.toList.eraseDups do
    let covered := fun (br : Array EndingSummaryGate) => br.any fun other =>
      other.kind == gt.kind && match gt.kind with
      | "choice" => other.menuId == gt.menuId && other.school.getD false == gt.school.getD false &&
        other.choiceIds.any fun cs => gt.choiceIds.any fun want => want.all cs.contains
      | "observed" => other.nodeId == gt.nodeId && other.present == gt.present &&
        other.school.getD false == gt.school.getD false
      | "clear" => other.flag == gt.flag && other.matches == gt.matches
      | _ => other.minimum == gt.minimum && other.maximum == gt.maximum && other.exact == gt.exact &&
        other.matches == gt.matches
    -- A shared requirement may be factored out or repeated in every arm.
    unless covered s.gates || (!arms.isEmpty && arms.all covered) do
      let (np,ep) := gateMatchers gt
      let history := gt.kind == "choice" || gt.kind == "observed"
      if p.holdsUntil p.ending np (fun n e => !(history && formulas.contains n.id) && ep e) then
        errs := errs.push s!"missing required {gt.kind} gate {gt.menuId.orElse (fun _ => gt.nodeId) |>.getD ""}"
  if boundary.size > 1 && arms.isEmpty then
    errs := errs.push s!"missing alternatives for {boundary.size} transitions into {p.ending}"
  return errs

private def EndingPaths.checkAlternatives (p : EndingPaths) (s : EndingSummary)
    (abstracted : Std.HashSet String) (replay : Nat)
    (initial : Array String) : Array String := Id.run do
  let alts := s.alternatives.getD #[#[]]
  -- Track the taken condition transitions alongside the matched gates.
  -- Intersect at the terminal separately for each satisfied conjunction.
  let mut cards : Array EndingSummaryConditionCard := #[]
  for id in abstracted.toList do
    unless p.onPath.contains id do continue
    let some n := p.nodes[id]? | continue
    let branches := (n.edges.toList.map (·.to)).eraseDups
    if branches.length < 2 then continue
    let guardOnly := n.edges.all fun ed => (ed.gates.getD #[]).all fun pg =>
      pg.kind == "clear" && pg.flag.any fun f => f == replay ||
        s.repeatOnlyFlag == some f || s.awards.any (·.flag == f)
    unless guardOnly do
      for dst in branches do
        if p.onPath.contains dst then cards := cards.push {cardId := id, branchId := dst}
  let mut errs := initial
  -- Keep matched gates path-local at joins. Each advertised conjunction
  -- needs a single witness, and every terminal path must satisfy one.
  let matchers := (alts.flatMap id).map gateMatchers
  let mut masks : Array Nat := #[]
  let mut offset := 0
  for br in alts do
    masks := masks.push (((1 <<< br.size) - 1) <<< offset)
    offset := offset + br.size
  let mut queue : Array (String × Nat × Nat) := p.entries.map (·, 0, 0)
  let mut visited : Std.HashMap (String × Nat) Nat := {}
  let mut common : Std.HashMap Nat Nat := {}
  let mut index := 0
  let mut covered := true
  while index < queue.size do
    let (id, prev, taken) := queue[index]!
    index := index + 1
    let some pn := p.nodes[id]? | continue
    let mut here := prev
    for (i, (np, _)) in matchers.toList.enum do
      if np pn then here := here ||| (1 <<< i)
    -- Equal gate histories admit identical suffixes. Propagate only
    -- conditions still compulsory after joining those histories.
    let old := visited[(id,here)]?
    let shared := (old.getD taken) &&& taken
    if old == some shared then continue
    visited := visited.insert (id,here) shared
    if id == p.ending then
      let satisfied := masks.filter fun mask => here &&& mask == mask
      if satisfied.isEmpty then covered := false
      for mask in satisfied do
        common := common.insert mask ((common[mask]?.getD shared) &&& shared)
      continue
    for ed in pn.edges do
      if !p.onPath.contains ed.to then continue
      let mut next := here
      for (i, (_, ep)) in matchers.toList.enum do
        if ep ed then next := next ||| (1 <<< i)
      let mut taken := shared
      for (i,c) in cards.toList.enum do
        if c.cardId == id && c.branchId == ed.to then taken := taken ||| (1 <<< i)
      queue := queue.push (ed.to, next, taken)
  unless covered do
    errs := errs.push s!"alternatives do not cover all paths to {p.ending}"
  unless masks.all common.contains do
    errs := errs.push s!"no single path witnesses an alternative to {p.ending}"
  let mut required := #[]
  for (i,c) in cards.toList.enum do
    let uses := fun mask => common[mask]?.any fun bits => bits.testBit i
    if masks.all uses then
      if cards.any (fun other => other.cardId == c.cardId && other.branchId != c.branchId) then
        errs := errs.push s!"ambiguous conditionCard polarity for {c.cardId}"
      required := required.push c
    else
      for (j,mask) in masks.toList.enum do
        if uses mask then required := required.push {c with alternative := some j}
  for c in required do
    unless s.conditionCards.contains c do
      errs := errs.push s!"missing decisive condition {c.cardId} -> {c.branchId} (arm {c.alternative})"
  for c in s.conditionCards do
    unless required.contains c do
      errs := errs.push s!"invalid conditionCard {c.cardId} -> {c.branchId} (arm {c.alternative})"
  return errs

private abbrev ObservedLayers := List (Array (String × Edge))

/-- Search backwards through consecutive observed layers, starting at the
actual ending. Keep obligations together at joins so that two parallel
predecessors cannot jointly discharge a single conjunction. -/
private def observedSegment (nodes : Nodes) (s : EndingSummary)
    (layers : ObservedLayers) (gates : Array EndingSummaryGate) (arm : Nat) : Bool := Id.run do
  let applicable := s.conditionCards.filter fun c => c.alternative.all (· == arm)
  let mut checks : Array (String → Edge → Bool) := applicable.map fun c src e =>
    src == c.cardId && e.to == c.branchId
  for gt in gates do
    if gt.kind == "clear" || gt.kind == "orbs" then
      let (np,ep) := gateMatchers gt
      checks := checks.push fun _ e => ep e || nodes[e.to]?.any np
  if checks.isEmpty then return true
  let mut pending := [(s.id, List.range checks.size)]
  for layer in layers do
    let mut next := []
    for (src,e) in layer do
      for (dst,needed) in pending do
        if e.to != dst then continue
        let rest := needed.filter fun i => !checks[i]! src e
        if rest.isEmpty then return true
        unless next.contains (src,rest) do next := (src,rest) :: next
    if next.isEmpty then return false
    pending := next
  return false

/-- One replay prefix per alternative. Choice facts come from the VM menu
bindings. Persistent tests must hold at the observed dispatch, before any
later award or spend. A title entry discards all local evidence. -/
def summaryWitnesses (db : Corpus) (ps : Picks) (g : Export) (nodes : Nodes) :
    Std.HashMap String (Std.HashSet Nat) := Id.run do
  let summaries := Std.HashMap.ofList (g.endingSummaries.toList.map fun s => (s.id,s))
  let events := eventFlagMap g
  let mut hits : Std.HashMap String (Std.HashSet Nat) := {}
  for rows in db.observations do
    unless rows.any (fun row => match row with
        | .cards _ ids _ => ids.any (summaries.contains ·)
        | _ => false) do continue
    let mut frame : Frame := {}
    let mut last : Std.HashMap String (Array String × Frame × ObservedLayers) := {}
    for row in rows do
      let after := Dispatch.replay nodes ps frame row
      match row with
      | .enter _ => last := {}
      | .cards ch ids _ =>
        let mut layers := []
        if let some (prev,before,earlier) := last[ch]? then
          let mut layer := #[]
          for src in prev do
            let some n := nodes[src]? | continue
            for e in n.edges do
              -- Match evalCardsRow: evaluate transition gates at the source
              -- dispatch frame before any intervening award/spend write
              -- (e.g. G32 := 1 at seen6429:413 before nagisa_1330 at :414).
              if ids.contains e.to && (destination nodes before events e).isSome then
                layer := layer.push (src,e)
          layers := if layer.isEmpty then [] else layer :: earlier
        last := last.insert ch (ids,after,layers)
        for id in ids do
          let some s := summaries[id]? | continue
          let holds := fun (gt : EndingSummaryGate) =>
            let h := if gt.school == some true then frame.school else frame.current
            match gt.kind with
            | "choice" => gt.menuId.any fun k => gt.choiceIds.any (·.contains h[k]?)
            | "observed" => gt.nodeId.any fun k => gt.present == some (h.contains k)
            | "orbs" | "clear" => true
            | _ => false
          unless s.sectionId == ch do continue
          let alts := s.alternatives.getD #[#[]]
          for i in [:alts.size] do
            let gates := s.gates ++ alts[i]!
            if gates.all holds && observedSegment nodes s layers gates i then
              hits := hits.insert id ((hits[id]?.getD {}).insert i)
      | _ => pure ()
      frame := after
  return hits

private def evalEndingSummaries (db : Corpus) (ps : Picks) (book : Array Guide.Section) (g : Export) (nodes : Nodes)
    (endings : Std.HashMap String Nat) (out : Results) : Results := Id.run do
  let hits := summaryWitnesses db ps g nodes
  let mut expected : Std.HashMap String (String × String) := {}
  let mut clearAwardFlags : Std.HashMap String Nat := {}
  let mut lightOutcomeSet : Std.HashSet String := {}
  let mut abstractedCards : Std.HashSet String := {}
  let mut nodeSection : Std.HashMap String String := {}
  for ch in book do
    for a in ch.clearAwards.getD #[] do
      clearAwardFlags := clearAwardFlags.insert a.cardId a.flag
    let mut sectionLightOutcomes : Std.HashSet String := {}
    for lo in ch.lightOutcomes.getD #[] do
      lightOutcomeSet := lightOutcomeSet.insert lo.cardId
      sectionLightOutcomes := sectionLightOutcomes.insert lo.cardId
    for n in ch.nodes do
      nodeSection := nodeSection.insert n.id ch.sectionId
      if n.conditionFormula.isSome || n.conditionBasis.any (· != .retired) then
        abstractedCards := abstractedCards.insert n.id
      if let some ek := n.endingKind then
        expected := expected.insert n.id (ch.sectionId, ek.toString)
      else if sectionLightOutcomes.contains n.id then
        expected := expected.insert n.id (ch.sectionId, "wish")
  let mut inSectionRev : Std.HashMap String (Array String) := {}
  let mut hasInSecIncoming : Std.HashSet String := {}
  let mut hasCrossSecIncoming : Std.HashSet String := {}
  for n in g.nodes do
    let some fromSec := nodeSection[n.id]? | continue
    for e in n.edges do
      if nodeSection[e.to]? == some fromSec then
        hasInSecIncoming := hasInSecIncoming.insert e.to
        inSectionRev := inSectionRev.insert e.to ((inSectionRev[e.to]?.getD #[]).push n.id)
      else
        hasCrossSecIncoming := hasCrossSecIncoming.insert e.to
  let mut sectionEntries : Std.HashMap String (Array String) := {}
  for n in g.nodes do
    let some sid := nodeSection[n.id]? | continue
    if !hasInSecIncoming.contains n.id || hasCrossSecIncoming.contains n.id then
      sectionEntries := sectionEntries.insert sid ((sectionEntries[sid]?.getD #[]).push n.id)
  let mut endingsByFlag : Std.HashMap Nat (Array String) := {}
  for (eid, flag) in g.endings do
    endingsByFlag := endingsByFlag.insert flag ((endingsByFlag[flag]?.getD #[]).push eid)
  let mut out := out
  for (id, _) in expected.toList do
    out := expect out ("endingSummary/" ++ id)
  let mut seen : Std.HashSet String := {}
  for s in g.endingSummaries do
    let fid := "endingSummary/" ++ s.id
    if seen.contains s.id then
      out := record out fid false s!"duplicate endingSummary for {s.id}"
      continue
    seen := seen.insert s.id
    let some (expSec, expKind) := expected[s.id]?
      | out := record out fid false s!"unexpected endingSummary for non-ending {s.id}"
        continue
    let mut errs : Array String := #[]
    if s.sectionId != expSec then
      errs := errs.push s!"sectionId mismatch ({s.sectionId} != {expSec})"
    if s.endingKind != expKind then
      errs := errs.push s!"endingKind mismatch ({s.endingKind} != {expKind})"
    -- Compute in-section nodes that lie on at least one path from section entries to s.id.
    let canReach := reachableIds #[s.id] (fun id => inSectionRev[id]?.getD #[])
    let entries := (sectionEntries[expSec]?.getD #[]).filter (canReach.contains ·)
    if entries.isEmpty then errs := errs.push s!"no section entry reaches {s.id}"
    let onPath := reachableIds entries fun id =>
      match nodes[id]? with
      | none => #[]
      | some n => n.edges.filterMap fun e => if canReach.contains e.to then some e.to else none
    let paths : EndingPaths := ⟨nodes,entries,onPath,s.id⟩
    let mut repeats := #[]
    for (card, flag) in clearAwardFlags.toList do
      if nodeSection[card]? != some expSec || lightOutcomeSet.contains card then continue
      let belongs := expKind != "wish" && exclusiveToEnding nodes onPath card s.id
      if (s.awards.any (·.cardId == card)) != belongs then
        errs := errs.push s!"wrong ending award membership for {card}"
      if flag != g.replayClear && paths.requiresGate (fun pg =>
          pg.kind == "clear" && pg.flag == some flag && pg.matches == some true) then
        repeats := repeats.push flag
    if s.repeatOnlyFlag != (if repeats.size == 1 then repeats[0]? else none) then
      errs := errs.push s!"incorrect repeat-only flag for {s.id}"
    let mut awardIds : Std.HashSet String := {}
    for a in s.awards do
      if awardIds.contains a.cardId then errs := errs.push s!"duplicate award {a.cardId}"
      awardIds := awardIds.insert a.cardId
      unless onPath.contains a.cardId do
        errs := errs.push s!"award {a.cardId} not on paths to {s.id}"
      match nodes[a.cardId]?.bind (·.award) with
      | none => errs := errs.push s!"missing planner award on {a.cardId}"
      | some op =>
        if op.flag != a.flag || op.orbs != a.orbs then
          errs := errs.push s!"award mismatch on {a.cardId}"
      let mut prerequisites := #[]
      if a.conditional == some true && a.orbs > 0 then
        for (flag, owners) in endingsByFlag.toList do
          let #[owner] := owners | continue
          if nodeSection[owner]? == some expSec then continue
          let needed := fun (pg : Gate) =>
            pg.kind == "clear" && pg.flag == some flag && pg.matches == some true
          if paths.holdsUntil a.cardId (fun pn => (pn.gates.getD #[]).any needed)
              (fun _ ed => (ed.gates.getD #[]).any needed) then
            prerequisites := prerequisites.push owner
      if a.requiredEnding != (if prerequisites.size == 1 then prerequisites[0]? else none) then
        errs := errs.push s!"incorrect prior ending for award {a.cardId}"
      -- An award-specific step must separate the award from the section
      -- entries while leaving a path to the ending without that step.
      let mut steps : Std.HashSet (String × String) := {}
      if a.conditional == some true then
        let prior := a.requiredEnding.bind fun owner => endings[owner]?
        for src in onPath.toList do
          let some n := nodes[src]? | continue
          if n.edges.size < 2 || !exclusiveToEnding nodes onPath src s.id then continue
          for edge in n.edges do
            if (edge.gates.getD #[]).any (fun pg =>
                pg.kind == "clear" && (pg.flag == some a.flag || pg.flag == prior)) then continue
            let uses := fun (target : String) =>
              paths.holdsUntil target (fun _ => false) (fun pn ed => pn.id == src && ed.to == edge.to)
            if uses a.cardId && !uses s.id then steps := steps.insert (src, edge.to)
      let shown := a.via.getD #[]
      if shown.size != steps.size || !steps.toList.all (shown.contains ·) then
        errs := errs.push s!"wrong conditional steps for award {a.cardId}"
      if a.orbs != 0 then
        if clearAwardFlags[a.cardId]? != some a.flag then
          errs := errs.push s!"award {a.cardId} flag {a.flag} not in section clearAwards"
        let isLight := lightOutcomeSet.contains a.cardId
        if isLight && (expKind != "wish" || s.id != a.cardId) then
          errs := errs.push s!"misplaced wish spend {a.cardId}"
        if isLight && !(paths.requiresGate fun pg =>
            pg.kind == "clear" && pg.flag == some a.flag && pg.matches == some false) then
          errs := errs.push s!"wish can repeat without an absent spend flag on {a.cardId}"
        if (a.spend == some true) != isLight then
          errs := errs.push s!"award {a.cardId} spend mismatch"
        unless out["award/" ++ a.cardId]?.any (·.status == "PASS") do
          errs := errs.push s!"award/{a.cardId} did not PASS"
        if a.orbs > 0 && a.spend != some true then
          let isRepeatBypass (pg : Gate) : Bool :=
            pg.kind == "clear" && pg.flag == some a.flag && pg.matches == some true
          let isUnconditionalAward := paths.every
            (fun pn => pn.id == a.cardId || (pn.gates.getD #[]).any isRepeatBypass)
            (fun ed => (ed.gates.getD #[]).any isRepeatBypass)
          if a.conditional == some true then
            if isUnconditionalAward then
              errs := errs.push s!"award {a.cardId} is unconditional and should not be marked conditional"
            if a.firstClearOnly == some true then
              errs := errs.push s!"conditional award {a.cardId} cannot be marked firstClearOnly"
          else
            unless isUnconditionalAward do
              errs := errs.push s!"conditional award {a.cardId} is not earned on all paths to {s.id}"
            unless a.firstClearOnly == some true do
              errs := errs.push s!"unconditional orb award {a.cardId} must be marked firstClearOnly"
          unless out["repeat/" ++ a.cardId]?.any (·.status == "PASS") do
            errs := errs.push s!"repeat/{a.cardId} did not PASS"
        else if a.firstClearOnly == some true || a.conditional == some true then
          errs := errs.push s!"invalid award modifiers for spend {a.cardId}"
      else
        if a.spend == some true || a.conditional == some true || a.firstClearOnly == some true then
          errs := errs.push s!"invalid award modifiers for clear {a.cardId}"
        if a.cardId != s.id then
          errs := errs.push s!"clear award cardId {a.cardId} != {s.id}"
        if endings[s.id]? != some a.flag then
          errs := errs.push s!"clear flag {a.flag} does not match endings[{s.id}]"
        unless out["clear/" ++ s.id]?.any (·.status == "PASS") do
          errs := errs.push s!"clear/{s.id} did not PASS"
    if let some flag := endings[s.id]? then
      unless s.awards.any (fun a => a.cardId == s.id && a.flag == flag && a.orbs == 0) do
        errs := errs.push s!"missing ending clear award for flag {flag}"
    if expKind == "wish" then
      unless s.awards.any (fun a => a.cardId == s.id && a.spend == some true &&
          a.flag == g.spend.flag && a.orbs == -1) do
        errs := errs.push s!"missing wish spend award on {s.id}"
    errs := errs ++ paths.checkCompleteness g s
    for gt in s.gates do
      errs := errs ++ paths.checkGate g endingsByFlag gt true
    if let some alts := s.alternatives then
      if alts.size < 2 then
        errs := errs.push s!"alternatives for {s.id} must have at least 2 branches"
      else
        for br in alts do
          if br.isEmpty then
            errs := errs.push s!"empty alternative branch in {s.id}"
          for gt in br do
            errs := errs ++ paths.checkGate g endingsByFlag gt false
    errs := paths.checkAlternatives s abstractedCards g.replayClear errs
    if let some f := s.repeatOnlyFlag then
      match g.clears.find? (toString f) with
      | none => errs := errs.push s!"unknown repeatOnlyFlag {f}"
      | some cardId =>
        if clearAwardFlags[cardId]? != some f then
          errs := errs.push s!"repeatOnlyFlag {f} not a clearAward"
        unless out["repeat/" ++ cardId]?.any (·.status == "PASS") do
          errs := errs.push s!"repeat/{cardId} did not PASS for repeatOnlyFlag"
    let replayOnPath := paths.hasGate fun pg => pg.kind == "clear" && pg.flag == some g.replayClear
    if s.replayBranchFlag != (if replayOnPath then some g.replayClear else none) then
      errs := errs.push s!"incorrect replay branch flag for {s.id}"
    if let some f := s.replayBranchFlag then
      let owners := endingsByFlag[f]?.getD #[]
      if owners.size != 1 || g.clears.find? (toString f) != owners[0]? then
        errs := errs.push s!"unknown or shared replayBranchFlag {f}"
      let replayGate := fun (value : Bool) (pg : Gate) =>
        pg.kind == "clear" && pg.flag == some f && pg.matches == some value
      let alternatives := (s.alternatives.getD #[]).flatMap id
      let choices := alternatives.filter (·.kind == "choice")
      if choices.isEmpty then errs := errs.push s!"missing replay choice for {s.id}"
      for choice in choices do
        let some menu := choice.menuId | continue
        unless onPath.contains menu &&
            paths.holdsUntil menu (fun pn => (pn.gates.getD #[]).any (replayGate true))
              (fun _ ed => (ed.gates.getD #[]).any (replayGate true)) do
          errs := errs.push s!"replay menu {menu} does not require a prior clear"
      -- The first visit is automatic only if the absent-flag arm
      -- proceeds straight to the ending with no intervening choice.
      if owners[0]? == some s.id then
        let automatic := onPath.toList.any fun nid =>
          nodes[nid]?.any fun n =>
            n.edges.size == 2 &&
            n.edges.any (fun e => (e.gates.getD #[]).any (replayGate true)) &&
            n.edges.any (fun e => (e.gates.getD #[]).size == 1 &&
              (e.gates.getD #[]).any (replayGate false) && exclusiveToEnding nodes onPath e.to s.id true) &&
            paths.every (fun pn => pn.id == nid) (fun _ => false)
        unless automatic && alternatives.any (fun gt =>
            gt.kind == "clear" && gt.flag == some f && gt.matches == some false) do
          errs := errs.push s!"unverified automatic first clear for {s.id}"
    let count := (hits[s.id]?.getD {}).size
    let total := (s.alternatives.getD #[#[]]).size
    if errs.isEmpty && (count < total || total == 0) then
      out := recordGap out fid s!"graph cuts checked, only {count}/{total} arms witnessed in a single VM run per arm"
    else if errs.isEmpty then
      out := record out fid true s!"verified {expKind} summary ({s.gates.size} gates, {s.awards.size} awards), graph cuts and {count}/{total} VM-witnessed arms"
    else
      out := record out fid false (String.intercalate "; " errs.toList)
  for (id, _) in expected.toList do
    unless seen.contains id do
      out := record out ("endingSummary/" ++ id) false s!"missing endingSummary for {id}"
  return out

inductive EvalScope where
  | all
  | award (cardId : String)
  | observation
  | fork (id : String)
  | target (id : Option String := none)
  | endingSummary
  deriving BEq, Repr, Inhabited

private def buildNodes (g : Export) : Nodes :=
  Std.HashMap.ofList (g.nodes.toList.map fun n => (n.id,n))

private def reverseAdjEdges (g : Export) : Std.HashMap String (Array (String × Edge)) := Id.run do
  let mut rev : Std.HashMap String (Array (String × Edge)) := {}
  for n in g.nodes do
    for e in n.edges do
      if e.unresolved != some true then
        rev := rev.alter e.to fun arr => some ((arr.getD #[]).push (n.id, e))
  return rev

private def descendantsOfMany (nodes : Nodes) (starts : Array String) : Std.HashSet String :=
  reachableIds starts fun id =>
    match nodes[id]? with
    | none => #[]
    | some n => n.edges.filterMap fun e => if e.unresolved == some true then none else some e.to

private def buildKeyDescendants (g : Export) (nodes : Nodes) : Std.HashMap String (Std.HashSet String) := Id.run do
  let mut writers : Std.HashMap String (Array String) := {}
  for n in g.nodes do
    if let some (k, _) := n.pick then
      writers := writers.alter k fun arr => some ((arr.getD #[]).push n.id)
    if n.seen == some true then
      writers := writers.alter n.id fun arr => some ((arr.getD #[]).push n.id)
  let mut desc : Std.HashMap String (Std.HashSet String) := {}
  for (k, ws) in writers do
    desc := desc.insert k (descendantsOfMany nodes ws)
  return desc

private def pickTitleState (db : Corpus) (route : Array Gate) (events : EventFlags)
    (unlockFlag : Option Nat) (omitFlag : Option Nat := none) : Option State := Id.run do
  let clearGates := route.filter fun gate =>
    gate.kind == "clear" && !omitFlag.any (fun f => gate.flag == some f)
  if clearGates.isEmpty then return some {}
  let mut best : Option (Nat × State) := none
  for path in db.titles do
    let s := path.state
    if omitFlag.any (fun f => s.regs.read ⟨.g, f⟩ != 0) then continue
    let frame : Frame := { regs := s.regs }
    unless clearGates.all (permits frame · events) do continue
    if unlockFlag.any (fun f => s.regs.read ⟨.g, f⟩ != 0) then continue
    let mut score := 0
    for i in [:60] do
      if s.regs.read ⟨.g, i⟩ != 0 then score := score + 1
    match best with
    | none => best := some (score, s)
    | some (bestScore, _) => if score < bestScore then best := some (score, s)
  return best.map Prod.snd

private def replayTargetFrame (nodes : Nodes) (picks : Picks) (startRegs : Store)
    (taken : Array String) : Frame :=
  taken.foldl (Dispatch.observe nodes picks) { regs := startRegs }

private def overrideRouteHistory (route : Array Gate)
    (overrides : Std.HashMap String (Array (Option String))) : Array Gate := Id.run do
  let mut out := route.filter fun gate =>
    !(gate.kind == "history" && gate.school != some true && gate.key.any overrides.contains)
  for (mk, acc) in overrides.toList do
    out := out.push {
      kind := "history", key := some mk, accepts := some acc,
      school := none, flag := none, «matches» := none, requirement := none
    }
  return out

private def mergeChoicePrefix (nodes : Nodes) (prefixChoices baseChoices : Array String) : Array String := Id.run do
  let mut seenMenus : Std.HashSet String := {}
  for c in prefixChoices do
    if let some (mk, _) := nodes[c]?.bind (·.pick) then
      seenMenus := seenMenus.insert mk
  let mut out := prefixChoices
  for c in baseChoices do
    let skip := match nodes[c]?.bind (·.pick) with
      | some (mk, _) => seenMenus.contains mk
      | none => false
    if !skip then
      out := out.push c
  return out

private def routeForSubgoal (keyDesc : Std.HashMap String (Std.HashSet String)) (subgoal : String)
    (route : Array Gate) : Array Gate :=
  route.filter fun gate =>
    if gate.kind == "history" && gate.school != some true then
      match gate.key with
      | some k => keyDesc[k]?.any (·.contains subgoal)
      | none => false
    else true

private def routeHasClearGate (route : Array Gate) (flag : Nat) : Bool :=
  route.any fun gate => gate.kind == "clear" && gate.flag == some flag && gate.matches == some true

private def routeClearFlags (route : Array Gate) : Array Nat := Id.run do
  let mut out : Array Nat := #[]
  for gate in route do
    if gate.kind == "clear" && gate.matches == some true then
      if let some f := gate.flag then
        unless out.contains f do out := out.push f
  return out

private def substituteChoice (nodes : Nodes) (baseChoices : Array String) (mk altId : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut replaced := false
  for c in baseChoices do
    let sameMenu := match nodes[c]?.bind (·.pick) with
      | some (k, _) => k == mk
      | none => false
    if sameMenu then
      out := out.push altId
      replaced := true
    else
      out := out.push c
  if !replaced then out := out.push altId
  return out

private def routePermitsChoice (nodes : Nodes) (rHist : Std.HashMap String (Array (Option String)))
    (choiceId : String) : Bool :=
  match nodes[choiceId]?.bind (·.pick) with
  | some (k, val) => (rHist[k]?).all (·.contains (some val))
  | none => false

private def backwardCone (rev : Std.HashMap String (Array (String × Edge))) (goal : String) : Std.HashSet String :=
  reachableIds #[goal] fun id => (rev[id]?.getD #[]).map Prod.fst

def isWitnessedLockout (res : TargetReplay) : Bool :=
  if res.stop == .controlCycle || res.stop == .stepLimit || (res.reachedCard && res.wroteFlag) then false
  else if (res.stop == .returnedToTitle || res.stop == .vmDeadEnd) && res.fallbackChoices == 0 then true
  else res.reachedCard && !res.wroteFlag && res.leftTargetSceneNoFallback

private inductive LockoutOutcome where
  | unlocked (res : TargetReplay)
  | lockedOut (res : TargetReplay)
  | gap (res : TargetReplay)

private def verifyCounterfactualLockout (prep : PreparedCorpus) (nodes : Nodes)
    (title : State) (altChoices : Array String)
    (targetSites : PreparedCardSites) (unlockFlag : Option Nat) (res : TargetReplay)
    (fuel : Nat := 2) : LockoutOutcome := Id.run do
  if res.reachedCard && res.wroteFlag then
    return .unlocked res
  if isWitnessedLockout res then
    return .lockedOut res
  match fuel with
  | 0 => return .gap res
  | fuel' + 1 =>
    if let some fbPos := res.firstFallbackPos then
      let mut optIds : Array String := #[]
      for tag in prep.idx.ordered[fbPos]?.getD #[] do
        let cid := tag.card.id
        if (nodes[cid]?.bind (·.pick)).isSome && !optIds.contains cid then
          optIds := optIds.push cid
      if !optIds.isEmpty then
        let mut allLocked := true
        let mut lastGap := res
        for optId in optIds do
          let nextChoices := altChoices.push optId
          let res' := guidedTarget prep.program prep.catalog prep.idx title nextChoices targetSites unlockFlag
          match verifyCounterfactualLockout prep nodes title nextChoices targetSites unlockFlag res' fuel' with
          | .unlocked u => return .unlocked u
          | .lockedOut _ => pure ()
          | .gap gRes =>
            allLocked := false
            lastGap := gRes
            break
        if allLocked then
          return .lockedOut res
        return .gap lastGap
    return .gap res

private def buildTargetIndex (g : Export) (nodes : Nodes) : TargetIndex :=
  ⟨g.roots.school, nodes, reverseAdjEdges g, buildKeyDescendants g nodes,
    descendantsOfMany nodes #[g.roots.school], eventFlagMap g⟩

private def forcesGroup (nodes : Nodes) (hist : Std.HashMap String (Array (Option String)))
    (group : Array String) :=
  group.any fun cid =>
    match nodes[cid]?.bind (·.pick) with
    | some (mk, _) =>
      match hist[mk]? with
      | some acc => !acc.isEmpty && !acc.contains none && acc.all fun opt =>
        group.any fun gcid => nodes[gcid]?.bind (·.pick) == some (mk, opt.getD "")
      | none => false
    | none => false

/- Bind every positive gate to a single physical answer. Optional answers
still constrain the policy if their menu appears. Clear gates are checked
against the award's admission predicate in staticTarget. -/
open PlannerTarget in
private def routePolicy (prep : PreparedCorpus) (nodes : Nodes) (a : PlannerTarget.Award)
    (route : Array Gate) : Bool := Id.run do
  let mut pending : Policy.Pending := []
  let mut overrides : Group := []
  for gate in route do
    if gate.kind == "clear" then continue
    unless gate.kind == "history" && gate.school != some true do return false
    let some menu := gate.key | return false
    let some accepted := gate.accepts | return false
    if accepted == #[none] then
      -- An absence-only gate forbids reaching the physical menu. An
      -- out-of-range answer leaves Policy.children without a successor.
      let writers := prep.picks.toList.filter (·.2.1 == menu)
      if writers.isEmpty then return false
      for (writer,_) in writers do
        let sites := sitesFor prep.catalog writer
        if sites.isEmpty then return false
        for z in sites do
          let c := z.site.cursor
          let some (_,os) := menuShape prep.program c | return false
          overrides := (c,os.size) :: overrides
      continue
    let #[id] := accepted.filterMap id | return false
    unless prep.picks[id]? == some (menu,id) && (nodes[id]?.bind (·.pick)) == some (menu,id) do
      return false
    let sites := sitesFor prep.catalog id
    let some site := sites[0]? | return false
    let c := site.site.cursor
    let some (.choose i) := site.site.action | return false
    unless (overrides.lookup c).isNone && sites.all (fun z =>
        z == {id,site := {cursor := c,action := some (.choose i),scope := z.site.scope}}) do
      return false
    overrides := (c,i) :: overrides
    unless accepted.contains none do
      pending := ⟨(c,i),sites.toList.map (·.site.scope)⟩ :: pending
  if a == .master then
    unless SkillPanels.panels.all (fun panel => pending.any (·.pick.1 == panel.pos)) do return false
  let π := fun c => (overrides.lookup c).getD (Policy.answer a c)
  return Policy.check prep.program a π pending

/- Bind obligations to physical answers independently of guide IDs and
route ordering. Check every strategy even when no title witness exists. -/
open PlannerTarget in
def staticTarget (prep : PreparedCorpus) (cfg : Solver.Graph) (nodes : Nodes)
    (t : Target) (routes : Array (Array Gate)) (rule : Guide.TargetRule)
    (flag : Nat) (event : Option (String × Nat)) : Bool := Id.run do
  let p := prep.program
  let c := prep.catalog
  let some a := [Award.combo,.master,.jet].find? (·.flag == flag) | return false
  unless t.eventKey == a.event && event == a.event.map (·,flag) &&
      t.flag == (if a.event.isSome then none else some flag) && bound p c t.id a do return false
  let answers := fun (ids : Array String) => ids.toList.filterMap (answer p c ·)
  let mut excluded := #[]
  let mut required := #[]
  let mut xorPair := none
  match rule with
  | .skills condition afterRoom excl =>
    unless a == .master && masterCondition p c condition &&
        c.sectionsByNode[afterRoom.nodeId]? == some afterRoom.sectionId &&
        answer p c afterRoom.nodeId == some (⟨5418,218⟩,0) do return false
    excluded := excl.getD #[]
    -- These answers are necessary across all skill combinations.
    for pick in (groups a).flatMap Prod.fst ++ skills do
      let ids := nodes.toList.filterMap fun (id,n) =>
        if n.pick.isSome && answer p c id == some pick then some id else none
      let [id] := ids | return false
      required := required.push #[id]
  | .choices gs clear exactly excl =>
    unless a != .master && clear == (if a == .combo then some 15 else none) do return false
    let resolved := gs.toList.map answers
    unless gs.all (fun ids => (answers ids).length == ids.size) &&
        resolved.length == (groups a).length &&
        (groups a).all (fun (ps,_) => resolved.any (fun xs => decide (xs.Perm ps))) do return false
    required := gs
    excluded := excl.getD #[]
    xorPair := exactly
    match exactly with
    | none => if a == .jet then return false
    | some (x,y) => unless a == .jet && decide ((answers #[x,y]).Perm pair) do return false
  let referenced := required.flatten ++ excluded ++ xorPair.toArray.flatMap (fun (x,y) => #[x,y])
  unless referenced.all (fun id => prep.picks.contains id &&
      (nodes[id]?.bind (·.pick)) == prep.picks[id]?) do return false
  let bans := blocked a
  unless bans.all (fun pick => excluded.any fun id => answer p c id true == some pick) do return false
  for id in excluded do
    let some pick := answer p c id true | return false
    unless bans.contains pick || RouteExclusion.certify p cfg c id #[t.id] do return false
  for route in routes do
    let hist := routeHistoryMap route
    let clears := route.filter (·.kind == "clear")
    unless (if a == .combo then clears.size == 1 && routeHasClearGate route 15 else clears.isEmpty) &&
        required.all (forcesGroup nodes hist) &&
        excluded.all (fun id => (nodes[id]?.bind (·.pick)).isSome && !routePermitsChoice nodes hist id) do
      return false
    if let some (x,y) := xorPair then
      unless routePermitsChoice nodes hist x != routePermitsChoice nodes hist y &&
          (forcesGroup nodes hist #[x] || forcesGroup nodes hist #[y]) do return false
    unless routePolicy prep nodes a route do return false
  return !routes.isEmpty && certify p cfg a

private def evalTargets (prep : PreparedCorpus) (g : Export) (targetFilter : Option String := none)
    (index : TargetIndex := buildTargetIndex g (buildNodes g)) : Results := Id.run do
  let mut out : Results := {}
  let ⟨_, nodes, rev, keyDesc, fromRoot, events⟩ := index
  let mut targetsById : Std.HashMap String Target := {}
  for t in g.targets do
    if !targetsById.contains t.id || t.routes.isSome then
      targetsById := targetsById.insert t.id t
  let mut eventsByTarget : Std.HashMap String EventBinding := {}
  for ev in g.events do
    eventsByTarget := eventsByTarget.insert ev.target ev
  -- 1. Collect all event progressRequirement nodes and all targetRule / routed targets.
  let mut eventReqs : Array (String × String) := #[]
  let mut targetIds : Array String := #[]
  let mut targetIdSet : Std.HashSet String := {}
  let mut targetRules : Std.HashMap String Guide.TargetRule := {}
  for ch in prep.book do
    for n in ch.nodes do
      if let some (.event key) := n.progressRequirement then
        if targetFilter.all (· == n.id) then
          eventReqs := eventReqs.push (n.id, key)
          out := expect out ("event/" ++ n.id)
      if let some rule := n.targetRule then
        targetRules := targetRules.insert n.id rule
        if targetFilter.all (· == n.id) && !targetIdSet.contains n.id then
          targetIdSet := targetIdSet.insert n.id
          targetIds := targetIds.push n.id
          out := expect out ("target/" ++ n.id)
  for t in g.targets do
    if t.routes.any (!·.isEmpty) then
      if targetFilter.all (· == t.id) && !targetIdSet.contains t.id then
        targetIdSet := targetIdSet.insert t.id
        targetIds := targetIds.push t.id
        out := expect out ("target/" ++ t.id)
  -- 2. Check event progressRequirement bindings & permits semantics.
  let mut validEventTargets : Std.HashMap String (String × Nat) := {}
  for (id, key) in eventReqs do
    let fid := "event/" ++ id
    let evOk := match eventsByTarget[id]?, targetsById[id]? with
      | some ev, some t =>
        if ev.key == key && t.eventKey == some key then
          let gate : Gate := {
            kind := "progress", key := none, accepts := none, school := none, flag := none,
            «matches» := some true,
            requirement := some { kind := "event", key := some key }
          }
          let emptyRegs : Store := []
          let low := permits { regs := emptyRegs } gate events
          let high := permits { regs := emptyRegs.write ⟨.g, ev.flag⟩ 1 } gate events
          if !low && high then some ev.flag else none
        else none
      | _, _ => none
    match evOk with
    | some flag => validEventTargets := validEventTargets.insert id (key, flag)
    | none =>
      out := record out fid false s!"event progressRequirement {key} on {id} mismatches Export.events/targets"
  -- Build menu -> options map once for targetRule necessity checks.
  let mut menuOptions : Std.HashMap String (Array (String × String)) := {}
  for n in g.nodes do
    if let some (k, val) := n.pick then
      menuOptions := menuOptions.alter k fun arr => some ((arr.getD #[]).push (n.id, val))
  -- Build static VM CFG once for all target sites to witness independent VM dead ends,
  -- reusing the prepared baseline CFG whenever every requested site cursor is anchored.
  let mut targetObs : Array Observation := #[]
  for id in targetIds do
    for site in sitesFor prep.catalog id do
      targetObs := targetObs.push site.site
  let targetCfg := match prep.targetCfg with
    | some (anchors, cfg) =>
      if targetObs.all (fun o => anchors.contains o.cursor) then cfg
      else Solver.buildGraph prep.program targetObs
    | none => Solver.buildGraph prep.program targetObs
  -- 3. Verify every compiled route and targetRule necessity against the Siglus VM.
  for id in targetIds do
    let fid := "target/" ++ id
    let some t := targetsById[id]? |
      out := record out fid false s!"missing Export.targets entry for {id}"
      continue
    let some routes := t.routes |
      out := record out fid false s!"missing target.routes for {id}"
      continue
    if routes.isEmpty then
      out := record out fid false s!"empty target.routes for {id}"
      continue
    let unlockFlag : Option Nat :=
      match t.eventKey with
      | some k => events[k]?
      | none => t.flag
    if t.eventKey.isSome && unlockFlag.isNone then
      out := record out fid false s!"missing Export.events register for eventKey {t.eventKey.getD "?"}"
      if validEventTargets.contains id then
        out := record out ("event/" ++ id) false s!"missing Export.events register for {id}"
      continue
    let targetSites := prepareTargetCardSites targetCfg (sitesFor prep.catalog id)
    let targetCone := backwardCone rev id
    let mut allOk := true
    let mut gapMsg : Option String := none
    let mut errMsg := ""
    let mut witnessedRoutes := 0
    let mut witnessedChoices : Array (State × Array String × Array String) := #[]
    -- Sufficiency: every compiled route must unlock the target on the Siglus VM,
    -- and the actual choices taken during replay must satisfy the route's gates.
    for (rIdx, route) in routes.toList.enum do
      let some title := pickTitleState prep.db route events unlockFlag |
        gapMsg := some s!"no reachable title state satisfying route #{rIdx} clear gates"
        break
      let some choices := findPlannedChoices index title.regs id route none 15000 |
        allOk := false
        errMsg := s!"no planner-valid path for route #{rIdx}"
        break
      let res := guidedTarget prep.program prep.catalog prep.idx title choices targetSites unlockFlag
      unless res.reachedCard && res.wroteFlag do
        allOk := false
        errMsg := s!"route #{rIdx} failed VM unlock: {res.detail}"
        break
      let replayFrame := replayTargetFrame nodes prep.picks title.regs res.taken
      unless route.all (permits replayFrame · events) do
        allOk := false
        errMsg := s!"route #{rIdx} VM replay choices did not satisfy compiled route ({res.detail})"
        break
      witnessedRoutes := witnessedRoutes + 1
      witnessedChoices := witnessedChoices.push (title, choices, res.taken)
    -- A witnessed contradiction has priority over a certificate failure.
    -- Missing witnesses must never suppress the independent VM check.
    let certified := allOk && match targetRules[id]?, unlockFlag with
      | some rule, some flag => staticTarget prep targetCfg nodes t routes rule flag validEventTargets[id]?
      -- A plain reachability target has no unlock or gate claim.
      | none, none => t.eventKey.isNone && !eventsByTarget.contains id && routes.all (·.isEmpty)
      | _, _ => false
    let rejection := "uncertified VM target rule, route policy, unlock write or gate"
    if allOk && gapMsg.isSome && certified then
      let msg := gapMsg.getD "missing title state"
      out := recordGap out fid msg
      if validEventTargets.contains id then
        out := recordGap out ("event/" ++ id) msg
      continue
    if allOk && gapMsg.isSome then
      allOk := false
      errMsg := rejection
    -- Omitted-constraint check (independent of targetRule):
    -- For every menu in the target's reachable backward cone, any alternative option
    -- permitted by a compiled route that still has a planner-valid path to `id`
    -- must also unlock `id` on the Siglus VM.
    if allOk then
      let mut coneMenus : Array String := #[]
      for n in g.nodes do
        if menuOptions.contains n.id && targetCone.contains n.id && fromRoot.contains n.id then
          coneMenus := coneMenus.push n.id
      let mut probedUnconstrained : Std.HashSet (String × String) := {}
      for (rIdx, route) in routes.toList.enum do
        if !allOk then break
        let (title, _, taken) := witnessedChoices[rIdx]!
        let rHist := routeHistoryMap route
        let mut takenSet : Std.HashSet String := {}
        for cid in taken do takenSet := takenSet.insert cid
        for mk in coneMenus do
          if !allOk then break
          for (altId, altVal) in menuOptions[mk]?.getD #[] do
            if !allOk then break
            if takenSet.contains altId then continue
            unless routePermitsChoice nodes rHist altId do continue
            if probedUnconstrained.contains (mk, altId) then continue
            probedUnconstrained := probedUnconstrained.insert (mk, altId)
            let some altChoices :=
              findPlannedChoices index title.regs id route (some (mk, altVal)) 6000 | continue
            let altRes := guidedTarget prep.program prep.catalog prep.idx title altChoices targetSites unlockFlag
            let altFrame := replayTargetFrame nodes prep.picks title.regs altRes.taken
            let tookAlt := altFrame.current[mk]? == some altVal || altRes.taken.contains altId
            unless altRes.reachedCard && altRes.wroteFlag && tookAlt && route.all (permits altFrame · events) do
              allOk := false
              errMsg := s!"route #{rIdx} omits constraint at {mk}: permitted choice {altId} failed VM unlock ({altRes.detail})"
              break
    -- Necessity: verify structural parity AND independent counterfactual VM lockouts
    -- for exclusions, clear gates, choice groups, and exactlyOne constraints.
    if allOk then
      -- 1. Independent clear-gate necessity for all clear gates declared on rule or routes.
      if let some (.choices _ (some cf) _ _) := targetRules[id]? then
        for (rIdx, route) in routes.toList.enum do
          unless routeHasClearGate route cf do
            allOk := false
            errMsg := s!"route #{rIdx} omits required clear gate G[{cf}]"
            break
      if allOk then
        -- A second reachable save can lose several correlated flags at once.
        -- First isolate each flag on the passing replay, keeping all other inputs
        -- fixed. This intervention does not establish reachability of a save.
        let mut clearFlagsToCheck : Array Nat := #[]
        for (rIdx, route) in routes.toList.enum do
          if !allOk then break
          let flags := routeClearFlags route
          if flags.isEmpty then continue
          let (title, choices, _) := witnessedChoices[rIdx]!
          for cf in flags do
            unless clearFlagsToCheck.contains cf do
              clearFlagsToCheck := clearFlagsToCheck.push cf
            let isolated := {title with regs := title.regs.write ⟨.g, cf⟩ 0}
            let res := guidedTarget prep.program prep.catalog prep.idx isolated choices targetSites unlockFlag
            match verifyCounterfactualLockout prep nodes isolated choices targetSites unlockFlag res with
            | .unlocked u =>
              allOk := false
              errMsg := s!"clear gate G[{cf}] is not necessary: route #{rIdx} still unlocked {id} after clearing only G[{cf}] ({u.detail})"
              break
            | .lockedOut _ => pure ()
            | .gap gRes =>
              gapMsg := some s!"unestablished isolated clear gate G[{cf}] necessity for {id} route #{rIdx}: {gRes.detail}"
          if !allOk then break
          -- The same inputs must also work without help from undeclared clears.
          let regs := title.regs.filter fun (slot, _) =>
            slot.bank != .g || flags.contains slot.index || !g.clears.contains (toString slot.index)
          if regs != title.regs then
            let res := guidedTarget prep.program prep.catalog prep.idx {title with regs} choices targetSites unlockFlag
            let frame := replayTargetFrame nodes prep.picks regs res.taken
            unless res.reachedCard && res.wroteFlag && route.all (permits frame · events) do
              if isWitnessedLockout res || (res.reachedCard && res.wroteFlag) then
                allOk := false
                errMsg := s!"route #{rIdx} for {id} failed with only its declared clear gates ({res.detail})"
              else
                gapMsg := some s!"unestablished clear-gate sufficiency for {id} route #{rIdx}: {res.detail}"
        -- Separately require a lockout from a reachable title.
        for cf in clearFlagsToCheck do
          if !allOk then break
          let mut established := false
          let mut lastDetail := "no reachable counterfactual title"
          for (rIdx, route) in routes.toList.enum do
            if !allOk || established then break
            unless routeHasClearGate route cf do continue
            let (_, baseChoices, _) := witnessedChoices[rIdx]!
            let some cfTitle := pickTitleState prep.db route events unlockFlag (some cf) | continue
            let cfRoute := route.filter fun gate => !(gate.kind == "clear" && gate.flag == some cf)
            let cfChoices :=
              (findPlannedChoices index cfTitle.regs id cfRoute none 6000).getD
                baseChoices
            let res := guidedTarget prep.program prep.catalog prep.idx cfTitle cfChoices targetSites unlockFlag
            match verifyCounterfactualLockout prep nodes cfTitle cfChoices targetSites unlockFlag res with
            | .unlocked u =>
              allOk := false
              errMsg := s!"clear gate G[{cf}] is not necessary: title lacking G[{cf}] still unlocked {id} ({u.detail})"
              break
            | .lockedOut l =>
              lastDetail := l.detail
              let preLen := l.firstFallbackTaken.getD l.taken.size
              let cfFrame := replayTargetFrame nodes prep.picks cfTitle.regs (l.taken.extract 0 preLen)
              if cfRoute.all (permits cfFrame · events) then
                established := true
            | .gap gRes =>
              lastDetail := gRes.detail
          if allOk && !established && gapMsg.isNone then
            gapMsg := some s!"unestablished clear gate G[{cf}] necessity for {id}: {lastDetail}"
      if allOk then
        if let some rule := targetRules[id]? then
          let exclIds : Array String := match rule with
            | .skills _ _ excl => excl.getD #[]
            | .choices _ _ _ excl => excl.getD #[]
          -- 2. Exclusion structural parity + counterfactual VM lockout on the passing path.
          for exclId in exclIds do
            if !allOk then break
            let some (mk, exclVal) := nodes[exclId]?.bind (·.pick) |
              if gapMsg.isNone then
                gapMsg := some s!"unestablished exclusion {exclId}: choice has no menu pick"
              continue
            for (rIdx, route) in routes.toList.enum do
              if routePermitsChoice nodes (routeHistoryMap route) exclId then
                let (title, choices, _) := witnessedChoices[rIdx]!
                let cfRoute := overrideRouteHistory route (({} : Std.HashMap _ _).insert mk #[some exclVal])
                let altChoices :=
                  (findPlannedChoices index title.regs id cfRoute (some (mk, exclVal)) 6000).getD
                    (substituteChoice nodes choices mk exclId)
                let res := guidedTarget prep.program prep.catalog prep.idx title altChoices targetSites unlockFlag
                let vmNote := if !res.reachedCard || !res.wroteFlag then s!"VM lockout ({res.detail})" else s!"VM result ({res.detail})"
                allOk := false
                errMsg := s!"route #{rIdx} permits excluded choice {exclId}: {vmNote}"
                break
            if !allOk then break
            let mut established := false
            let mut lastDetail := s!"VM counterfactual never reached {exclId}"
            for (rIdx, route) in routes.toList.enum do
              if !allOk || established then break
              let (title, choices, _) := witnessedChoices[rIdx]!
              let cfRoute := overrideRouteHistory route (({} : Std.HashMap _ _).insert mk #[some exclVal])
              let cfExact := findPlannedChoices index title.regs id cfRoute (some (mk, exclVal)) 15000
              let preRoute := routeForSubgoal keyDesc exclId cfRoute
              let altChoices :=
                match cfExact with
                | some c => c
                | none =>
                  match findPlannedChoices index title.regs exclId preRoute (some (mk, exclVal)) 6000 with
                  | some pre => mergeChoicePrefix nodes pre choices
                  | none => substituteChoice nodes choices mk exclId
              let res := guidedTarget prep.program prep.catalog prep.idx title altChoices targetSites unlockFlag
              let cfFrame := replayTargetFrame nodes prep.picks title.regs res.taken
              let tookExcl := cfFrame.current[mk]? == some exclVal || res.taken.contains exclId
              if tookExcl then
                let outcome :=
                  match verifyCounterfactualLockout prep nodes title altChoices targetSites unlockFlag res with
                  | .gap gRes =>
                    if cfExact.isNone then
                      match findPlannedChoices index title.regs id preRoute (some (mk, exclVal)) 15000 with
                      | some postGuided =>
                        let res2 := guidedTarget prep.program prep.catalog prep.idx title postGuided targetSites unlockFlag
                        let cfFrame2 := replayTargetFrame nodes prep.picks title.regs res2.taken
                        let tookExcl2 := cfFrame2.current[mk]? == some exclVal || res2.taken.contains exclId
                        if tookExcl2 then
                          verifyCounterfactualLockout prep nodes title postGuided targetSites unlockFlag res2
                        else .gap gRes
                      | none => .gap gRes
                    else .gap gRes
                  | other => other
                match outcome with
                | .unlocked u =>
                  allOk := false
                  errMsg := s!"exclusion {exclId} is not necessary: picking {exclId} still unlocked {id} ({u.detail})"
                  break
                | .lockedOut l =>
                  lastDetail := l.detail
                  established := true
                | .gap gRes =>
                  lastDetail := gRes.detail
            if allOk && !established && gapMsg.isNone then
              gapMsg := some s!"unestablished exclusion {exclId} necessity for {id}: {lastDetail}"
          -- 3. Choices-rule groups and exactlyOne structural parity + counterfactual VM lockouts.
          if allOk then
            if let .choices groups _ exactlyOne _ := rule then
              for group in groups do
                if !allOk then break
                -- Structural check: every route must constrain this group.
                for (rIdx, route) in routes.toList.enum do
                  let rHist := routeHistoryMap route
                  let constrained := forcesGroup nodes rHist group
                  if !constrained then
                    allOk := false
                    errMsg := s!"route #{rIdx} omits required group {reprStr group}"
                    break
                if !allOk then break
                -- Counterfactual check: avoiding every choice in the group via outside-group alternatives must lock out the target.
                let mut groupMenus : Array String := #[]
                for cid in group do
                  if let some (mk, _) := nodes[cid]?.bind (·.pick) then
                    unless groupMenus.contains mk do groupMenus := groupMenus.push mk
                let mut established := false
                let mut lastDetail := "VM counterfactual never took an outside alternative"
                for (rIdx, route) in routes.toList.enum do
                  if !allOk || established then break
                  let (title, choices, _) := witnessedChoices[rIdx]!
                  let mut baseOverrides : Std.HashMap String (Array (Option String)) := {}
                  let mut fallbackOthers : Array (String × String) := #[]
                  for mk in groupMenus do
                    let outsides := (menuOptions[mk]?.getD #[]).filter fun (altId, _) => !group.contains altId
                    let acc : Array (Option String) := #[none] ++ outsides.map fun (_, v) => some v
                    baseOverrides := baseOverrides.insert mk acc
                    if let some (firstAlt, _) := outsides[0]? then
                      fallbackOthers := fallbackOthers.push (mk, firstAlt)
                  let mut routeObserved := false
                  for mk in groupMenus do
                    if !allOk then break
                    let outsides := (menuOptions[mk]?.getD #[]).filter fun (altId, _) => !group.contains altId
                    for (altId, altVal) in outsides do
                      if !allOk then break
                      let cfOverrides := baseOverrides.insert mk #[some altVal]
                      let cfRoute := overrideRouteHistory route cfOverrides
                      let fallbackChoices := Id.run do
                        let mut c := substituteChoice nodes choices mk altId
                        for (otherMk, otherAlt) in fallbackOthers do
                          if otherMk != mk then
                            c := substituteChoice nodes c otherMk otherAlt
                        return c
                      let altChoices :=
                        (findPlannedChoices index title.regs id cfRoute (some (mk, altVal)) 6000).getD
                          fallbackChoices
                      let res := guidedTarget prep.program prep.catalog prep.idx title altChoices targetSites unlockFlag
                      let cfFrame := replayTargetFrame nodes prep.picks title.regs res.taken
                      let avoidedGroup := group.all fun cid =>
                        match nodes[cid]?.bind (·.pick) with
                        | some (gmk, gval) => cfFrame.current[gmk]? != some gval && !res.taken.contains cid
                        | none => true
                      let tookOutside := cfFrame.current[mk]? == some altVal || res.taken.contains altId
                      if avoidedGroup && tookOutside then
                        match verifyCounterfactualLockout prep nodes title altChoices targetSites unlockFlag res with
                        | .unlocked u =>
                          allOk := false
                          errMsg := s!"group {reprStr group} is not necessary: outside alternative {altId} still unlocked {id} ({u.detail})"
                          break
                        | .lockedOut l =>
                          lastDetail := l.detail
                          routeObserved := true
                        | .gap gRes =>
                          lastDetail := gRes.detail
                  if allOk && routeObserved then
                    established := true
                if allOk && !established && gapMsg.isNone then
                  gapMsg := some s!"unestablished group {reprStr group} necessity for {id}: {lastDetail}"
              -- 4. exactlyOne structural parity + both & neither counterfactual VM lockouts.
              if allOk then
                if let some (aId, bId) := exactlyOne then
                  for (rIdx, route) in routes.toList.enum do
                    let rHist := routeHistoryMap route
                    let aPerm := routePermitsChoice nodes rHist aId
                    let bPerm := routePermitsChoice nodes rHist bId
                    if aPerm == bPerm then
                      allOk := false
                      let kind := if aPerm then "both" else "neither"
                      errMsg := s!"route #{rIdx} permits {kind} of exactlyOne ({aId}, {bId})"
                      break
                  if allOk then
                    match nodes[aId]?.bind (·.pick), nodes[bId]?.bind (·.pick) with
                    | some (mkA, valA), some (mkB, valB) =>
                      -- Counterfactual A: pick BOTH aId and bId.
                      let mut bothEstablished := false
                      let mut bothDetail := "VM counterfactual never took both"
                      for (rIdx, route) in routes.toList.enum do
                        if !allOk || bothEstablished then break
                        let (title, choices, _) := witnessedChoices[rIdx]!
                        let bothOverrides := (({} : Std.HashMap _ _).insert mkA #[some valA]).insert mkB #[some valB]
                        let cfRoute := overrideRouteHistory route bothOverrides
                        let fallbackChoices := substituteChoice nodes (substituteChoice nodes choices mkA aId) mkB bId
                        let altChoices :=
                          (findPlannedChoices index title.regs id cfRoute none 6000).getD
                            fallbackChoices
                        let res := guidedTarget prep.program prep.catalog prep.idx title altChoices targetSites unlockFlag
                        let cfFrame := replayTargetFrame nodes prep.picks title.regs res.taken
                        let tookBoth :=
                          (cfFrame.current[mkA]? == some valA || res.taken.contains aId) &&
                          (cfFrame.current[mkB]? == some valB || res.taken.contains bId)
                        if tookBoth then
                          match verifyCounterfactualLockout prep nodes title altChoices targetSites unlockFlag res with
                          | .unlocked u =>
                            allOk := false
                            errMsg := s!"exactlyOne ({aId}, {bId}) is not necessary: picking both still unlocked {id} ({u.detail})"
                            break
                          | .lockedOut l =>
                            bothDetail := l.detail
                            bothEstablished := true
                          | .gap gRes =>
                            bothDetail := gRes.detail
                      if allOk && !bothEstablished && gapMsg.isNone then
                        gapMsg := some s!"unestablished exactlyOne ({aId}, {bId}) both-choice necessity for {id}: {bothDetail}"
                      -- Counterfactual B: pick NEITHER aId nor bId.
                      if allOk then
                        let outsA := (menuOptions[mkA]?.getD #[]).filter fun (oid, _) => oid != aId
                        let outsB := (menuOptions[mkB]?.getD #[]).filter fun (oid, _) => oid != bId
                        let mut neitherEstablished := false
                        let mut neitherDetail := "VM counterfactual never took neither"
                        for (rIdx, route) in routes.toList.enum do
                          if !allOk || neitherEstablished then break
                          let (title, choices, _) := witnessedChoices[rIdx]!
                          let mut routeObserved := false
                          for (altA, altValA) in outsA do
                            if !allOk then break
                            for (altB, altValB) in outsB do
                              if !allOk then break
                              let neitherOverrides :=
                                (({} : Std.HashMap _ _).insert mkA #[some altValA]).insert mkB #[some altValB]
                              let cfRoute := overrideRouteHistory route neitherOverrides
                              let fallbackChoices :=
                                substituteChoice nodes (substituteChoice nodes choices mkA altA) mkB altB
                              let altChoices :=
                                (findPlannedChoices index title.regs id cfRoute none 6000).getD
                                  fallbackChoices
                              let res := guidedTarget prep.program prep.catalog prep.idx title altChoices targetSites unlockFlag
                              let cfFrame := replayTargetFrame nodes prep.picks title.regs res.taken
                              let tookNeither :=
                                cfFrame.current[mkA]? != some valA && !res.taken.contains aId &&
                                cfFrame.current[mkB]? != some valB && !res.taken.contains bId &&
                                (cfFrame.current[mkA]? == some altValA || res.taken.contains altA ||
                                 cfFrame.current[mkB]? == some altValB || res.taken.contains altB)
                              if tookNeither then
                                match verifyCounterfactualLockout prep nodes title altChoices targetSites unlockFlag res with
                                | .unlocked u =>
                                  allOk := false
                                  errMsg := s!"exactlyOne ({aId}, {bId}) is not necessary: picking neither ({altA}, {altB}) still unlocked {id} ({u.detail})"
                                  break
                                | .lockedOut l =>
                                  neitherDetail := l.detail
                                  routeObserved := true
                                | .gap gRes =>
                                  neitherDetail := gRes.detail
                          if allOk && routeObserved then
                            neitherEstablished := true
                        if allOk && !neitherEstablished && gapMsg.isNone then
                          gapMsg := some s!"unestablished exactlyOne ({aId}, {bId}) neither-choice necessity for {id}: {neitherDetail}"
                    | _, _ =>
                      if gapMsg.isNone then
                        gapMsg := some s!"unestablished exactlyOne ({aId}, {bId}): missing menu pick"
    if allOk && !certified then
      allOk := false
      errMsg := rejection
    if !allOk then
      out := record out fid false errMsg
      if let some (_, _) := validEventTargets[id]? then
        out := record out ("event/" ++ id) false errMsg
    else if let some msg := gapMsg then
      out := recordGap out fid msg
      if let some (_, _) := validEventTargets[id]? then
        out := recordGap out ("event/" ++ id) msg
    else
      let summary :=
        s!"verified {witnessedRoutes} compiled route(s) + necessity on VM" ++
          (if unlockFlag.isSome then s!", {routes.size} certified route policies" else "") ++
          (match unlockFlag with | some f => s!" (G[{f}]=1)" | none => "")
      out := record out fid true summary
      if let some (key, flag) := validEventTargets[id]? then
        out := record out ("event/" ++ id) true
          s!"event {key} bound to G[{flag}] and unlocked on VM"
  return out

/-- The root has no incoming fork to check its gates during observation replay.
Require the VM's complete School Life conjunction even with an empty corpus. -/
def auditAfterRoot (nodes : Nodes) (root : String) (out : Results) : Results :=
  if (nodes[root]?.bind (·.gates)).any checkAfterGates then out
  else record out ("entry/" ++ root) false
    "AFTER STORY entry requires exactly the VM School Life clear gates"

/-- A single success site and two distinct failure sites encode a
short-circuit conjunction. The catalog supplies the arm polarity and
expressions independently of the exported graph. -/
private def chainCheck (p : Program) (nodes : Nodes) (c : Catalog) (src : String)
    (arms : Array String) : Option Bool := do
  let #[a,b] := arms | none
  let #[(first,expr)] ← c.conditionTests[src]? | none
  let xs ← c.goals[a]?
  let ys ← c.goals[b]?
  let (yes,no,success,failures) := if xs.size == 1 then (a,b,xs,ys) else (b,a,ys,xs)
  let #[last] := success | none
  let some (second,true) := last.branch | none
  guard (failures.size == 2 && first.cursor != last.cursor &&
    failures.any (fun o => o.cursor == first.cursor && o.branch == some (expr,false)) &&
    failures.any (fun o => o.cursor == last.cursor && o.branch == some (second,false)))
  return checkChain p first.cursor last.cursor expr second nodes src yes no

/-- Discover progress tests from the guide catalog, never from the candidate
graph. A certificate adds no evidence of reachability. -/
def auditProgressForks (p : Program) (c : Catalog) (forks : Std.HashMap String (Array String))
    (nodes : Nodes) (out : Results) : Results := Id.run do
  let mut out := out
  for (src,arms) in forks do
    let #[a,b] := arms | continue
    let some #[(site,expr)] := c.conditionTests[src]? | continue
    let some xs := c.goals[a]? | continue
    let some ys := c.goals[b]? | continue
    if let some ok := chainCheck p nodes c src arms then
      unless ok do
        out := record out ("dispatch/" ++ src) false
          s!"uncertified progress chain at {site.cursor.scene}@{site.cursor.pc}"
      continue
    let .bin op (.read ⟨.g,i⟩) (.lit k) := expr | continue
    unless i == 0 || GlobalInvariants.isMonotoneSlot ⟨.g,i⟩ do continue
    let #[left] := xs | continue
    let #[right] := ys | continue
    let some (e,x) := left.branch | continue
    let some (f,y) := right.branch | continue
    unless left.cursor == site.cursor && right.cursor == site.cursor &&
        e == expr && f == expr && x != y do continue
    -- A source predicate may intentionally refer to a later instruction.
    if c.nodes[src]?.any (fun n => (n.scriptPoints.getD #[]).any fun pt =>
        pt.predicate.isSome || pt.conjunct.isSome) then continue
    let (yes,no) := if x then (a,b) else (b,a)
    unless checkDirectFork p site.cursor nodes src yes no i op k do
      out := record out ("dispatch/" ++ src) false
        s!"compiled arms disagree with VM G[{i}] test at {site.cursor.scene}@{site.cursor.pc}"
  return out

/-- Anchor both endpoints to the guide binding. Check the actual candidate
effect against the bytecode before consulting any sampled first/repeat hit. -/
private def auditLight (p : Program) (c : Catalog) (nodes : Nodes)
    (ch : Guide.Section) (a : Guide.ClearAward) (out : Results) : Results :=
  let valid := do
    let effect ← nodes[a.cardId]?.bind (·.award)
    let (w,bindings) ← (clearAwardBindings p c ch a).toOption
    let gate := Cursor.mk w.scene (w.pc-1)
    let block ← lightBlocks.find? (·.gate == gate)
    return effect.flag == a.flag && effect.flag == block.effect.flag && effect.orbs == block.effect.orbs &&
      bindings.any (·.site.cursor == ⟨w.scene,block.finish⟩) &&
      checkLight p {block with effect}
  if valid == some true then out else
    record out ("award/" ++ a.cardId) false "missing or inconsistent first-clear VM effect"

/-- A clear-only ending can bind a separate persistent write. Scoped variants
of the same ending may instead share its terminal return. This identifies
the write, not the scope: the run witness is still required for each card. -/
private def endingGrants (p : Program) (c : Catalog) (book : Array Guide.Section) :
    Std.HashMap String Cursor := Id.run do
  let mut grants := {}
  for ch in book do
    let ends := ch.nodes.filter (·.endingKind.isSome)
    for n in ends do
      let sites := c.goals[n.id]?.getD #[]
      for o in sites ++ writeOnlySites p c n.id do
        let some (.set ⟨.g,i⟩ (.lit 1)) := (p.fetch o.cursor).map Instr.op | continue
        unless (GlobalInvariants.schoolClearFlags.contains i && !GlobalInvariants.orbFlags.contains i) ||
            i == 43 do continue
        grants := grants.insert n.id o.cursor
        for site in sites do
          unless (p.fetch site.cursor).map Instr.op == some .returnmenu do continue
          for variant in ends do
            if (c.goals[variant.id]?.getD #[]).any (·.cursor == site.cursor) then
              grants := grants.insert variant.id o.cursor
  return grants

def auditEffects (p : Program) (c : Catalog) (book : Array Guide.Section)
    (nodes : Nodes) (endings : Std.HashMap String Nat) (out : Results) : Results := Id.run do
  let mut out := out
  let grants := endingGrants p c book
  let mut lights : Std.HashSet String := {}
  for ch in book do
    for a in ch.clearAwards.getD #[] do
      lights := lights.insert a.cardId
      out := auditLight p c nodes ch a out
  for (id,w) in grants do
    unless (nodes[id]?.bind (·.award)).any (fun effect =>
        endings[id]? == some effect.flag && checkGrant p w effect) do
      out := record out ("clear/" ++ id) false "missing or inconsistent VM ending grant"
  for (id,_) in endings do
    unless grants.contains id do
      out := record out ("clear/" ++ id) false "ending has no bound VM grant"
  for (id,node) in nodes do
    if node.award.isSome && !lights.contains id && !grants.contains id then
      out := record out ("award/" ++ id) false "unbound persistent effect"
  return out

/-- Audit only mapped questions. Replay is still responsible for existence
and for the actual occurrence of the frame represented by each table. -/
def auditDispatch (prep : PreparedCorpus) (nodes : Nodes) (school : Guide.SchoolSave) : Results := Id.run do
  let p := prep.program
  let c := prep.catalog
  let ps := prep.picks
  let vs := writerValues nodes ps
  let skills := Dispatch.skillTests c
  let mut out : Results := {}
  for ch in prep.book do
    for a in ch.clearAwards.getD #[] do
      let some n := nodes[a.cardId]? | do
        out := recordGap out ("gate/" ++ a.cardId) "missing planner award node"
        continue
      unless Dispatch.light (n.gates.getD #[]).toList a.flag do
        out := record out ("gate/" ++ a.cardId) false "compiled light gate differs from the first-clear test"
  for (src,arms) in prep.forks do
    unless nodes.contains src && arms.all (fun a => nodes.contains a && !(sitesFor c a).isEmpty) do
      out := recordGap out ("dispatch/" ++ src) "unmapped planner fork or arm"
  for (id,node) in nodes do
    let some n := c.nodes[id]? | do
      out := recordGap out ("dispatch/" ++ id) "unmapped planner node"
      continue
    let os := c.goals[id]?.getD #[]
    if os.isEmpty then
      out := recordGap out ("dispatch/" ++ id) "no VM site for planner node"
      continue
    let aligned := match ps[id]? with
      | some binding => Dispatch.pick p nodes id binding os
      | none => node.pick.isNone
    unless aligned do
      out := record out ("pick/" ++ id) false "compiled answer differs from the live VM binding"
    if let some rs := Dispatch.rules ps vs c n then
      unless Dispatch.writes nodes ps (Dispatch.domain rs) && Dispatch.checkNode node.gates rs do
        out := record out ("gate/" ++ id) false "compiled history gate differs from the scoped choice"
    else if n.choiceRef.isSome || n.unlessChoice.isSome then
      out := recordGap out ("gate/" ++ id) "unsupported node history"
    if n.kind == "selection" then
      let ms := prep.table.bindings.filter fun m => m.role == "live-choice" && m.parentId == id
      let variants := Dispatch.variants ps vs nodes c n ms
      if ms.size > 1 && ms.any (·.availability.isSome) && variants.isNone then
        out := recordGap out ("dispatch/" ++ id) "unsupported menu variant history"
      if variants == some false then
        out := record out ("dispatch/" ++ id) false "compiled options differ from the available menu"
    -- A terminal or unconditional return has no retry partition.
    let retry := Dispatch.retry ps vs nodes c skills n
    if retry.isNone && n.jumps.any (fun j => j.kind == .retry || j.kind == .menuReturn) &&
        (node.edges.size > 1 || node.edges.any (fun e => !(e.gates.getD #[]).isEmpty)) then
      out := recordGap out ("dispatch/" ++ id) "unsupported gated retry"
    if retry == some false then
      out := record out ("dispatch/" ++ id) false "compiled retry differs from the room or skill threshold"
    let some arms := prep.forks[id]? | continue
    unless arms.all (fun a => nodes.contains a && !(sitesFor c a).isEmpty) do continue
    let check : Option Bool := Id.run do
      if n.kind != "condition" then
        return some (Dispatch.table nodes id [] fun _ enabled =>
          arms.all enabled.contains && enabled.all arms.contains)
      if let some ok := Dispatch.progress p nodes c n arms then return some ok
      if let some ok := Dispatch.branches ps vs nodes c n arms then
        return some (ok && Dispatch.guards p c n)
      if FormulaFork.progress c n then return chainCheck p nodes c id arms
      return Dispatch.formula p school ps vs nodes c n
    let some check := check | do
      out := recordGap out ("dispatch/" ++ id) "unsupported planner dispatch"
      continue
    unless check do
      out := record out ("dispatch/" ++ id) false "compiled dispatch disagrees with the VM history partition"
  return out

private def auditObservations (prep : PreparedCorpus) (nodes : Nodes) (g : Export) :=
  mergeResults (auditDispatch prep nodes g.school)
    (auditPrefixes prep.program prep.catalog prep.table g.resumes #[])

private def basis (saves : Guide.SaveBindings) (hasRoutes : Bool) : Guide.ConditionFormula → Guide.ConditionBasis
  | .orbs .. | .atLeast .. => .counter
  | .flag f => if saves.clears.any (fun r => r.kind == .counter && r.flag == f) then .counter else .sourceGuard
  | .all .. | .any .. => if hasRoutes then .routeState else .aggregate
  | .not f => basis saves hasRoutes f
  | .picked .. | .observed .. => .sourceGuard

/-- Follow the guide's full-balance branch to the repeat test. SaveMeta
checks the test and the first-clear write. Ending summaries independently
require a VM witness per arm, including the automatic first ending. -/
private def fullBalance (c : Catalog) (g : Export) (replay : Guide.SaveClear) : Except String Unit := do
  let some ch := c.chapters["after-story"]? | throw "missing AFTER STORY"
  let next := fun id => (ch.edges.filter (·.fromId == id)).map (·.to)
  let branch := fun id b => (next id).find? fun k =>
    c.nodes[k]?.any fun n => (n.scriptPoints.getD #[]).any (·.branch == some b)
  let some full := ch.nodes.find? (fun n => n.conditionFormula.any fun f =>
      f matches .orbs none none (some 13)) | throw "missing exact full balance"
  let some #[test] := (branch full.id true).map next | throw "missing full-balance path"
  unless (c.nodes[test]?.bind (·.persistentGuard)).bind (·.flag) == some replay.flag do
    throw "full balance does not lead to the replay clear"
  let some #[menu] := (branch test true).map next | throw "missing replay menu"
  let some first := branch test false | throw "missing automatic ending"
  let some point := g.savePoints.find? (·.menu == menu) | throw "missing replay save"
  unless g.savePoints.all (fun p => p.replay.getD false == (p.menu == menu)) do throw "wrong replay marker"
  let gates := (g.saveRequirements.find? menu).getD #[]
  unless gates.size == 2 && gates.any (fun k => k.kind == "clear" && k.flag == some replay.flag && k.matches == some true) &&
      gates.any (fun k => k.kind == "progress" && k.matches == some true && k.requirement.any fun r =>
        r.kind == "orbs" && r.minimum == some 13 && r.maximum.isNone && r.exact.isNone) do
    throw "wrong replay save requirements"
  let endings := fun (start : String) => Id.run do
    let mut seen := ({} : Std.HashSet String).insert start
    for _ in [:ch.nodes.size] do
      let before := seen.size
      for e in ch.edges do
        if seen.contains e.fromId then seen := seen.insert e.to
      if seen.size == before then break
    return (ch.nodes.filter (fun n => n.endingMeta.isSome && seen.contains n.id)).map (·.id)
  let auto := endings first
  let goals := endings menu
  unless replay.endings == some auto && auto.size == 1 && goals.contains auto[0]! &&
      (point.arms.flatMap (·.targets)).qsort (· < ·) == goals.qsort (· < ·) &&
      g.fullOrbRequirements.toList.length == goals.size do throw "wrong full-orb ending inventory"
  for id in goals do
    let some gates := g.fullOrbRequirements.find? id | throw s!"missing full-orb requirements for {id}"
    let ok := if auto.contains id then gates.isEmpty else
      gates.size == 1 && gates.all fun k => k.kind == "clear" && k.flag == some replay.flag &&
        k.matches == some true && k.requirement.isNone && k.accepts.isNone && k.school.isNone && k.key.isNone
    unless ok do throw s!"incorrect full-orb requirements for {id}"

@[noinline] private def nodeMismatch (c : Catalog) (sections : Array String) (live : Array Guide.Menu)
    (saves : Guide.SaveBindings) (n : Node) : Option String := Id.run do
  let some card := c.nodes[n.id]? | return some s!"unknown card {n.id}"
  let some ch := sections[n.section]?.bind (c.chapters[·]?) | return some s!"invalid section for {n.id}"
  let menus := live.filter (·.parentId == n.id)
  let dayReturn := card.jumps.any (·.kind == .menuReturn) && ch.edges.any fun e =>
    e.fromId == n.id && c.nodes[e.to]?.any (·.dateRole == some "exit")
  let effects := card.routeBadges.filterMap fun b =>
    if b.effect == "enter" || b.effect == "exit" then some (b.effect ++ ":" ++ b.key) else none
  unless c.sectionsByNode[n.id]? == some ch.sectionId && n.menu.getD false == !menus.isEmpty &&
      n.date.getD false == card.dateRole.any (· != "exit") &&
      n.returnsToReducedMenu.getD false == card.returnsToReducedMenu.isSome &&
      n.sideTarget.getD false == (dayReturn || card.sideTarget.getD false) &&
      n.routeEffects == (if effects.isEmpty then none else some (String.intercalate "," (effects.qsort (· < ·)).toList)) do
    return some s!"incorrect operational fields for {n.id}"
  let reason := if card.persistentGuard.isSome then some Guide.ConditionBasis.sourceGuard
    else (card.conditionFormula.map (basis saves (card.formulaRoutes.any (!·.isEmpty)))).orElse fun _ => card.conditionBasis
  for e in n.edges do
    -- Dispatch.variants checks the enabling predicate separately. Only
    -- an explicitly guarded option carries a modeled variant check.
    let variant := !(e.gates.getD #[]).isEmpty && menus.any fun m =>
      m.availability.isSome && !m.choices.any (·.nodeId == some e.to)
    let modeled := card.persistentGuard.isSome || card.conditionFormula.isSome || variant
    unless e.basis == reason && e.modeled.getD false == modeled do return some s!"wrong edge basis at {n.id} → {e.to}"
  return none

/-- Compare the displayed milestones with the certified title strategy.
Feasibility filters and the timing of the wish are UI choices.
The final three VM legs share one goal, observed via the achievement. -/
def checkCampaign (g : Export) (replay : Guide.SaveClear) : Except String Unit := do
  let p := g.campaignPolicy
  let legs := p.schoolOrder.toList.erase 30 ++ [g.spend.flag] ++ p.afterOrbOrder.toList ++
    [replay.flag,34,45]
  unless p.schoolOrder.toList == TrueEndStrategy.schoolOrder && legs == TrueEndStrategy.order do
    throw "campaign milestones disagree with the certified order"
  let bound := fun (flag : Nat) (id : String) => g.clears.find? (toString flag) == some id &&
    g.targets.any (·.id == id) && g.nodes.any (fun n => n.id == id && n.award.any (·.flag == flag))
  for flag in p.schoolOrder do
    unless (g.clears.find? (toString flag)).any (bound flag) do
      throw s!"incorrect campaign school target G[{flag}]"
  unless bound g.schoolClear p.refresh && g.school.overwriteAnswer &&
      (TrueEndStrategy.targets 55).all (fun flag =>
        g.school.records.any fun r => r.answers.any (·.flags == #[flag])) do
    throw "incorrect campaign archive refresh"
  unless bound g.spend.flag p.wish do throw "incorrect campaign wish"
  unless replay.endings == some #[p.trueEnd] && bound replay.flag p.trueEnd &&
      g.completionKeys.find? p.trueEnd == some #[p.completionKey] &&
      steamAchievementIds.any (fun (flag,id) => flag == TrueEndStrategy.achievementFlag && p.completionKey == "ach:" ++ id) do
    throw "incorrect campaign True End observation"

/-- Every selectable goal has exactly one completion observation. The ending
summary audit independently checks first-clear awards against path cuts and VM
witnesses. A shared flag cannot identify an ending, and replay precedes the
actual Steam achievement. -/
private def checkTargets (c : Catalog) (data : Guide.SaveData) (g : Export) : Except String Unit := do
  let saves := data.bindings
  let awards := c.chapters.values.flatMap fun ch => (ch.clearAwards.getD #[]).toList
  let costs := c.chapters.values.flatMap fun ch => (ch.lightOutcomes.getD #[]).toList.map (·.cardId)
  let endings := saves.clears.flatMap fun r => (r.endings.getD #[]).map (·, r.flag)
  unless g.endings.size == endings.size && endings.all (g.endings.contains ·) do
    throw "incorrect ending clear bindings"
  unless g.clears.toList.length == saves.clears.size do throw "wrong clear inventory"
  for r in saves.clears do
    let owner := match r.kind with
      | .clear => r.endings.bind (·[0]?)
      | .counter => r.guard
      | .orb | .spend => (((awards.filter (·.flag == r.flag)).map (·.cardId)).mergeSort (· < ·)).head?
    unless owner.isSome && g.clears.find? (toString r.flag) == owner do throw s!"incorrect clear G[{r.flag}]"
  for flag in GlobalInvariants.orbFlags do
    unless (g.clears.find? (toString flag)).any (fun id =>
        g.targets.any fun t => t.id == id && t.kind == "orb" && t.flag == some flag) do
      throw s!"incorrect campaign orb G[{flag}]"
  unless g.events.size == saves.events.size do throw "wrong event inventory"
  for e in saves.events do
    let some flag := (e.both.orElse (fun _ => e.realLive)).bind (·[0]?) | throw s!"missing event flag {e.key}"
    unless g.events.any (fun v => v.key == e.key && v.target == e.target && v.flag == flag) do
      throw s!"incorrect event binding {e.key}"
  let mut expected : Array (Target × String) := #[]
  for a in awards do
    unless costs.contains a.cardId do
      expected := expected.push ({id := a.cardId, kind := "orb", flag := some a.flag}, s!"clear:{a.flag}")
  for a in data.achievements do
    if a.kind != .target then continue
    let some id := a.targetId | throw s!"missing target for {a.id}"
    let some card := c.nodes[id]? | throw s!"unknown achievement target {id}"
    unless card.endingMeta.isSome || saves.events.any (·.target == id) do
      expected := expected.push ({id, kind := "achievement", flag := some a.flag}, "ach:" ++ a.id)
  for (id, card) in c.nodes do
    let event := (saves.events.find? (·.target == id)).map (·.key)
    if event.isSome || card.eventMark.isSome || card.eventTarget == some true || costs.contains id then
      expected := expected.push ({
        id, kind := "event", eventKey := event,
        eventMark := event.orElse (fun _ => card.eventMark)}, event.getD id)
    if let some ek := card.endingKind then
      let mut key := id
      if let some r := saves.clears.find? (fun r => (r.endings.getD #[]).contains id) then
        if r.replay == some true then
          let some a := data.achievements.find? (fun a => a.kind == .target && a.targetId == some id)
            | throw s!"missing replay achievement {id}"
          key := "ach:" ++ a.id
        else if r.endings == some #[id] then key := s!"clear:{r.flag}"
      else if ek == .good then
        let some s := g.endingSummaries.find? (·.id == id) | throw s!"missing ending summary {id}"
        match s.awards.filter (·.firstClearOnly == some true) with
        | #[] => pure ()
        | #[a] => key := s!"clear:{a.flag}"
        | _ => throw s!"ambiguous first-clear awards for {id}"
      expected := expected.push ({id, kind := ek.toString}, key)
  let mut targets := Std.HashMap.ofList (g.targets.toList.map fun t => (t.id, t))
  unless targets.size == g.targets.size && g.completionKeys.toList.length == targets.size do
    throw "duplicate target or wrong completion key inventory"
  for (goal, key) in expected do
    let some t := targets[goal.id]? | throw s!"missing or repeated target {goal.id}"
    targets := targets.erase goal.id
    unless t.kind == goal.kind && t.flag == goal.flag && t.eventKey == goal.eventKey &&
        t.eventMark == goal.eventMark do throw s!"incorrect target binding {t.id}"
    unless g.completionKeys.find? t.id == some #[key] do throw s!"incorrect completion key for {t.id}, expected {key}"
  unless targets.isEmpty do throw "unexpected planner target"

/-- Check the operational projection before trusting browser advice.
Sections are indices, so check ownership on every card. Preferences may
choose any order but cannot invent a goal or rank two answers to one question. -/
def checkExport (c : Catalog) (table : Guide.Menus) (data : Guide.SaveData)
    (g : Export) : Except String Unit := do
  let saves := data.bindings
  checkTargets c data g
  let nodes := buildNodes g
  for point in g.savePoints do
    unless nodes[point.menu]?.any (fun n => Save.timing n point.tests) do
      throw s!"save test reads its own menu write at {point.menu}"
  SafeTag.checkLabels c g.safeTags
  for s in g.endingSummaries do
    unless (g.safeTags.find? s!"node.{s.id}.safeTag").any (tagAgrees table s) do
      throw s!"safe tag disagrees with ending summary at {s.id}"
  unless g.sections.qsort (· < ·) == c.chapters.keys.toArray.qsort (· < ·) &&
      g.nodes.size == c.nodes.size && (buildNodes g).size == c.nodes.size do throw "wrong section or node inventory"
  unless g.schoolClear == saves.school.requires && g.school == saves.school do throw "incorrect school clear or archive"
  unless saves.clears.filter (·.kind == .spend) == #[g.spend] do throw "incorrect spend binding"
  let shared := saves.clears.filter fun r => (r.endings.getD #[]).size > 1
  unless g.clearTargets.toList.length == shared.size && shared.all (fun r =>
      g.clearTargets.find? (toString r.flag) == r.endings) do throw "incorrect shared clear targets"
  let picks := answers table
  let live := table.bindings.filter (·.role == "live-choice")
  let mut domains : Std.HashMap String (Array String) := {}
  for m in live do
    for o in m.choices do
      let answer := if o.nodeId.isNone && o.outcome.any (·.kind == "exit") then
        some (m.parentId,m.parentId) else o.nodeId.bind (picks[·]?)
      let some (key,value) := answer | continue
      let xs := domains[key]?.getD #[]
      if !xs.contains value then domains := domains.insert key (xs.push value)
  unless g.questions.toList.length == domains.size do throw "wrong question inventory"
  for (q,vs) in domains do
    unless (g.questions.find? q).any (fun xs => xs.qsort (· < ·) == vs.qsort (· < ·)) do
      throw s!"incorrect answer domain for {q}"
  let prefs := g.preferences
  let parents := prefs.preferred.filterMap fun id => (picks[id]?).map Prod.fst
  unless parents.toList.eraseDups.length == prefs.preferred.size &&
      prefs.preferred.all (fun id => c.nodes[id]?.any (·.kind == "option")) &&
      prefs.explore.toList.eraseDups.length == prefs.explore.size &&
      prefs.explore.all (fun id => c.nodes.contains id && g.targets.any (·.id == id)) &&
      g.campaignPolicy.schoolOrder.qsort (· < ·) ==
        ((saves.clears.filter (·.unlock == some true)).map (·.flag)).qsort (· < ·) do throw "invalid preferences"
  if let some err := g.nodes.findSome? (nodeMismatch c g.sections live saves) then throw err
  let some replay := saves.clears.find? (·.replay == some true) | throw "missing replay binding"
  unless g.replayClear == replay.flag do throw "incorrect replay clear"
  checkCampaign g replay
  fullBalance c g replay

private def observationContext (prep : PreparedCorpus) (g : Export) :
    Nodes × List Nat × Std.HashMap String Nat × Std.HashMap String (Array Resume) × Results := Id.run do
  let nodes := buildNodes g
  let flags := g.clears.toList.filterMap fun (key,_) => key.toNat?
  let endings := Std.HashMap.ofList g.endings.toList
  let mut resumesByStart : Std.HashMap String (Array Resume) := {}
  for r in g.resumes do
    resumesByStart := resumesByStart.insert r.start ((resumesByStart[r.start]?.getD #[]).push r)
  let mut out := auditAfterRoot nodes g.roots.after prep.baseExpected
  match prep.saves with
  | none => out := recordGap out "projection" "save bindings required to validate the planner export"
  | some bindings =>
    if let .error msg := checkExport prep.catalog prep.table bindings g then
      out := record out "projection" false msg
  out := auditProgressForks prep.program prep.catalog prep.forks nodes out
  out := auditEffects prep.program prep.catalog prep.book nodes endings out
  for (id,_) in g.endings do out := expect out ("clear/" ++ id)
  for r in g.resumes do out := expect out (resumeId r)
  for key in g.transfers.keys do out := expect out ("school/" ++ key)
  out := expect out "school/runs"
  for r in g.school.records do out := expect out ("school/" ++ r.question)
  return (nodes,flags,endings,resumesByStart,out)

private def sortFindings (out : Results) : Array Finding :=
  out.toList.map Prod.snd |>.toArray.qsort (·.id < ·.id)

private def evalAwardsFiltered (prep : PreparedCorpus) (nodes : Nodes) (events : EventFlags) (cardId : Option String) : Results := Id.run do
  let mut acc : Results := {}
  for pa in prep.awards do
    if cardId.all (pa.award.cardId == ·) then
      if cardId.isSome then acc := auditLight prep.program prep.catalog nodes pa.ch pa.award acc
      acc := evalAward nodes prep.picks events pa acc
  return acc

namespace Save

abbrev Tapes := Std.HashMap String (Array InputTape)

private def destinations (p : Program) (c : Catalog) (g : Export) (point : SavePoint)
    (m : Guide.Menu) : Array Destination := Id.run do
  let mut ds : Array Destination := #[]
  for arm in point.arms do
    let some opt := m.choices.find? (·.nodeId == some arm.choice) | continue
    for id in arm.targets do
      let some path := arm.paths.find? id | continue
      let some t := g.targets.find? (·.id == id) | continue
      let f : Option Nat := t.eventKey.bind (fun key => (eventFlagMap g)[key]?)
      if t.eventKey.isSome && f.isNone || t.kind == "orb" && t.flag.isNone then continue
      let writes := writeOnlySites p c id
      let sites := if f.isSome && !writes.isEmpty then writes.map fun site => {id,site : CardSite}
        else sitesFor c id
      ds := ds.push ⟨arm.choice,id,path,opt.index,sites,f.orElse (fun _ => t.flag),t.kind == "orb"⟩
  return ds

def groups (g : Export) (point : SavePoint) := point.arms.flatMap fun arm =>
  arm.targets.map fun id =>
    let others := ((g.forks.find? arm.choice).bind (·.find? id)).getD #[]
    #[(arm.choice,id)] ++ others.flatMap fun b => b.targets.map (b.choice,·)

private def candidate (p : Program) (c : Catalog) (tapes : Tapes)
    (s : State) (m : Choices) (d : Destination) : Option Suffix := Id.run do
  unless ready c s m d do return none
  for tape in tapes[d.target]?.getD #[{}] do
    let some w := propose p s d tape | continue
    if d.path.followUp && !w.moves.any (fun pair => pair.1 matches .choose _) then continue
    if accepts p c s m d w then return some w
  return none

private def tapeFor (c : Catalog) (ids : Array String) : InputTape := Id.run do
  let mut tape : InputTape := {}
  for id in ids do
    for z in sitesFor c id do
      if let some a := z.site.action then
        tape := tape.alter z.site.cursor fun old => some ((old.getD #[]).push a)
  return tape

/-- A post-clear prefix must include the actual previous run. Never
synthesize a title by changing its persistent registers. -/
private def seek (p : Program) (title : Solver.Path) (pos : Cursor) (tape : InputTape) :
    Option Solver.Path := Id.run do
  let some init := title.step p (.enter 0) | return none
  let mut path := init
  let mut counts := {}
  for _ in [:16000] do
    let some pc := path.state.cursor | return none
    if pc == pos then return some path
    let n := p.narrationRoom pc
    if n > 0 then
      path := path.afterNarrations pc n
      continue
    let some (a,next) := inputAt p tape counts pc | return none
    let some t := path.step p a | return none
    counts := next
    path := t
  return none

private def seeds (p : Program) (c : Catalog) (db : Corpus) (g : Export) (ds : Array Destination)
    (index : TargetIndex) (point : SavePoint) (pos : Cursor) : Array Solver.Path := Id.run do
  let mut paths := #[]
  for d in ds do
    let flags := ((g.saveRequirements.find? d.target).getD #[]).filterMap fun k =>
      if k.kind == "clear" && k.matches == some true then k.flag else none
    if flags.isEmpty then continue
    let some title := db.titles.find? (fun t =>
      flags.all (fun f => t.state.regs.read ⟨.g,f⟩ == 1) &&
      d.flag.all (fun f => t.state.regs.read ⟨.g,f⟩ == 0)) | continue
    let some group := (groups g point).find? (fun row => row[0]?.any (·.2 == d.target)) | continue
    let mut requirements : Array Gate := #[]
    for b in ds do
      if group.contains (b.choice,b.target) then
        for id in (b.path.example.getD b.path.prior) ++ b.path.implied do
          if let some k := g.saveChoices.find? id then
            requirements := requirements.push ⟨"history",some k.pick.1,some #[some k.pick.2],
              none,none,none,none⟩
    if let some ids := findPlannedChoices index title.state.regs point.menu requirements then
      if let some path := seek p title pos (tapeFor c ids) then paths := paths.push path
  return paths

private def likely (db : Corpus) (pt : Checkpoint) (ds : Array Destination)
    (pending : Array (Array (String × String))) := Id.run do
  let some rows := db.observations[pt.hit.trace]? | return true
  let mut seen : Std.HashSet String := {}
  for row in rows do
    if let .cards _ ids step := row then
      if step >= pt.hit.start then break
      for id in ids do seen := seen.insert id
  return pending.any fun group => group.all fun k =>
    ds.any fun d => (d.choice,d.target) == k && allows d.path seen.contains &&
      d.flag.all (fun f => pt.path.state.regs.read ⟨.g,f⟩ == 0)

private def distinct (xs : Array String) := xs.toList.eraseDups.length == xs.size

/-- Date ownership stops on entering the next dated subgraph, even when
the source files store an earlier branch after a later day. -/
private def dates (c : Catalog) (nodes : Nodes) (g : Export) : Bool := Id.run do
  let date := fun id => (c.nodes[id]?.bind (·.dateRole)).any (· != "exit")
  for n in g.nodes do
    let required := n.pick.isSome || n.seen == some true ||
      n.edges.any fun e => (nodes[e.to]?.bind (·.pick)).isSome
    if required != (g.saveDates.find? n.id).isSome then return false
  let mut owners : Std.HashMap String (Std.HashSet String) := {}
  for (id,day) in g.saveDates.toList do
    unless date day && nodes.contains id do return false
    unless owners.contains day do
      let reach := reachableIds #[day] fun u =>
        ((nodes[u]?.map (·.edges)).getD #[]).filterMap fun e =>
          if date e.to || c.sectionsByNode[e.to]? != c.sectionsByNode[day]? then none else some e.to
      owners := owners.insert day reach
    unless owners[day]!.contains id do return false
  return true

/-- A later decision can remove the destination directly, or via a
history gate on the remaining path. Inspect both edge and node guards. -/
private def later (idx : TargetIndex) (choice target : String) : Bool := Id.run do
  let cone := backwardCone idx.rev target
  let forward := reachableIds #[choice] fun id =>
    if id == target then #[] else
      ((idx.nodes[id]?.map (·.edges)).getD #[]).filterMap fun e =>
        if cone.contains e.to then some e.to else none
  let mut keys : Std.HashSet String := {}
  for id in forward do
    let some n := idx.nodes[id]? | continue
    for gate in n.gates.getD #[] ++ n.edges.flatMap (fun e => e.gates.getD #[]) do
      if gate.kind == "history" && gate.school != some true then
        if let some key := gate.key then keys := keys.insert key
  for id in forward do
    let some n := idx.nodes[id]? | continue
    if n.edges.any (fun e => (idx.nodes[e.to]?.bind (·.pick)).isSome) &&
        (keys.contains id || n.edges.any (!cone.contains ·.to)) then return true
  return false

private def pathOK (g : Export) (path : SavePath) : Bool := Id.run do
  let need := path.prior ++ path.implied
  let exampleIds := path.example.getD #[]
  unless distinct need && distinct exampleIds && distinct path.outcome &&
      path.alternatives.toList.eraseDups.length == path.alternatives.size &&
      path.example.isSome == (!path.prior.isEmpty || !path.alternatives.isEmpty) &&
      path.prior.all exampleIds.contains &&
      (path.alternatives.isEmpty || path.alternatives.any (·.all exampleIds.contains)) &&
      path.outcome.all (fun id => path.prior.contains id || path.alternatives.any (·.contains id)) do
    return false
  for group in path.alternatives do
    if group.isEmpty || group.any need.contains || !distinct group then return false
    for other in path.alternatives do
      if other != group && other.all group.contains then return false
  for ids in #[exampleIds,path.prior] do
    let mut prev := none
    for id in ids do
      let some k := g.saveChoices.find? id | return false
      if prev.any (· >= k.order) then return false
      prev := some k.order
  return true

def metadata (c : Catalog) (picks : Picks) (idx : TargetIndex) (g : Export)
    (point : SavePoint) : Bool := Id.run do
  let some n := idx.nodes[point.menu]? | return false
  let choices := point.arms.map (·.choice)
  let ids := point.arms.flatMap (·.targets)
  let sections := ids.filterMap (c.sectionsByNode[·]?)
  unless point.arms.size >= 2 && distinct choices && distinct ids &&
      c.sectionsByNode[point.menu]? == some point.section &&
      (g.saveDates.find? point.menu).isSome &&
      point.scope == (if sections.toList.eraseDups.length > 1 then "cross-route" else "in-route") do
    return false
  for a in point.arms do
    let some rows := g.forks.find? a.choice | return false
    unless !a.targets.isEmpty && rows.toList.length == a.targets.size &&
        a.paths.toList.length == a.targets.size && (picks[a.choice]?.map Prod.fst) == some point.menu do
      return false
    for id in a.targets do
      let some path := a.paths.find? id | return false
      let some alts := rows.find? id | return false
      unless c.sectionsByNode[id]? == some path.section && pathOK g path &&
          path.followUp == later idx a.choice id do return false
      for key in path.prior ++ path.implied ++ path.alternatives.flatten ++ path.example.getD #[] do
        let some k := g.saveChoices.find? key | return false
        unless picks[key]? == some k.pick && (idx.nodes[key]?.bind (·.pick)) == some k.pick &&
            (g.saveDates.find? key).isSome && k.pick.1 != point.menu do return false
      for b in alts do
        let some arm := point.arms.find? (·.choice == b.choice) | return false
        let conditional := b.conditional.getD #[]
        unless a.choice != b.choice && !b.targets.isEmpty && distinct b.targets &&
            distinct conditional && conditional.all b.targets.contains do return false
        for target in b.targets do
          let some dest := arm.paths.find? target | return false
          -- A guarded option already restricts the shared prefix. For an
          -- always visible alternative the UI must retain any extra prior.
          let visible := n.edges.any fun e => e.to == b.choice && (e.gates.getD #[]).isEmpty
          let extra := !allows dest (path.prior ++ path.implied).contains
          if conditional.contains target !=
              (visible && extra && point.scope == "cross-route" && !dest.individual) then return false
  return true

/-- The reference catalog is a union of histories. Report conflicting
answers separately from the set actually advertised on a selected plan. -/
def conflict (picks : Picks) (point : SavePoint) : Option (String × String) := Id.run do
  let mut seen : Std.HashMap String String := {}
  for arm in point.arms do
    for (_,path) in arm.paths.toList do
      for id in path.prior ++ path.implied do
        let some (q,v) := picks[id]? | continue
        if let some old := seen[q]? then
          if old != v then return some (old,v)
        seen := seen.insert q v
  return none

open Reach in
private def disjunction (dom : Domains) (routes : Array (Array Gate)) : M Nat :=
  routes.foldlM (fun r gs => do either r (← guards dom gs)) 0

open Reach in
private def clause (idx : TargetIndex) (dom : Domains) (ids : Array String) : M Nat := do
  let mut r := 1
  for id in ids do
    let some (k,v) := idx.nodes[id]?.bind (·.pick) | return 0
    r ← both r (← picked dom k v)
  return r

/- A public-route outcome is checked inside the destination chapter
or in the target rule. Alternative groups may also directly determine
whether the arm wins, even before entering that chapter. -/
open Reach in
private def outcomes (idx : TargetIndex) (t : Target) (wins : Std.HashMap String Nat)
    (success : Nat) (path : SavePath) : M Bool := do
  let mut keys : Std.HashSet String := {}
  for gate in (t.routes.getD #[]).flatten do
    if let some k := gate.key then keys := keys.insert k
  for (id,_) in wins do
    let some n := idx.nodes[id]? | continue
    if some n.section != idx.nodes[t.id]?.map (·.section) then continue
    for gate in n.gates.getD #[] ++ n.edges.flatMap (fun e =>
        if wins.contains e.to then e.gates.getD #[] else #[]) do
      if let some k := gate.key then keys := keys.insert k
  let key := fun id => ((idx.nodes[id]?.bind (·.pick)).map Prod.fst).getD ""
  let mut expected := path.prior.filter (keys.contains ∘ key)
  let alts := path.alternatives.flatten
  if !alts.isEmpty then
    let mut todo := [success]
    let mut visited : Std.HashSet Nat := {}
    while !todo.isEmpty do
      let i := todo.head!
      todo := todo.tail!
      if i < 2 || visited.contains i then continue
      visited := visited.insert i
      let (k,xs) := (← get).table[i]!
      keys := keys.insert k
      todo := xs.toList ++ todo
    if alts.all (keys.contains ∘ key) then expected := expected ++ alts
  return expected.qsort (· < ·) == path.outcome.qsort (· < ·)

private structure Progress where
  flags : Array Nat
  balances : Array Nat

/- Persistent blockers are conjunctive. A missing balance predicate
leaves the starting balance at zero, as in the save planner. -/
open Reach in
private def progress (dom : Domains) (base : Array Nat) (school : Array String)
    (gs : Array Gate) : Option Progress := do
  let mut flags := base
  let mut balances := Array.range 14
  let mut bounded := false
  for a in gs do
    if a.kind == "history" then
      let k ← a.key
      let values ← a.accepts
      let domain ← dom[k]?
      guard (school.contains k && a.school == some true && a.flag.isNone &&
        a.matches.isNone && a.requirement.isNone && !values.isEmpty &&
        values.all (·.all domain.contains))
      continue
    guard (a.key.isNone && a.school.isNone && a.accepts.isNone && a.matches == some true)
    if a.kind == "clear" then
      let f ← a.flag
      guard (a.requirement.isNone && !flags.contains f)
      flags := flags.push f
    else
      let r ← a.requirement
      let [limit] := [r.minimum,r.maximum,r.exact].filterMap id | none
      guard (a.kind == "progress" && a.flag.isNone && r.kind == "orbs" && r.key.isNone &&
        0 ≤ limit && limit ≤ 13)
      bounded := true
      balances := balances.filter fun n => permits {regs := Store.write [] ⟨.g,0⟩ n} a
  guard !balances.isEmpty
  return ⟨flags, if bounded then balances else #[0]⟩

open Reach in
private def verifyPath (idx : TargetIndex) (dom : Domains) (point : SavePoint)
    (choice : String) (t : Target) (goal : Nat) (run : Progress) (path : SavePath)
    (roots : Array Nat) : M Bool := do
  let wins ← backward idx dom t.id goal (some point.menu)
  let some menu := idx.nodes[point.menu]? | return false
  let visible ← disjunction dom ((menu.edges.filter fun e =>
    e.to == choice && e.unresolved != some true).map (·.gates.getD #[]))
  let success ← both visible (wins[choice]?.getD 0)
  unless exactRoot roots path.root success do return false
  if point.section == "after-story" then
    return path.prior.isEmpty && path.alternatives.isEmpty && path.implied.isEmpty && path.outcome.isEmpty
  let mut allowed ← clause idx dom (path.prior ++ path.implied)
  if !path.alternatives.isEmpty then
    let mut anyGroup := 0
    for group in path.alternatives do anyGroup ← either anyGroup (← clause idx dom group)
    allowed ← both allowed anyGroup
  -- A conditional filter may never discard a winning arm, even outside
  -- the canonical progress used for the reference page. Implied picks
  -- strengthen the display contract, so this also covers matchesSavePrefix.
  let dropped ← backward idx dom point.menu (← both success (← diff 1 allowed))
  if ← initial (dropped[idx.root]?.getD 0) #[] 0 #[] true then return false
  -- Symmetric difference catches both insufficient and excessive prerequisites.
  let wrong ← backward idx dom point.menu (← diff allowed success)
  for n in run.balances do
    if ← initial (wrong[idx.root]?.getD 0) run.flags n then return false
  if !point.section.startsWith "public/" then return path.outcome.isEmpty
  outcomes idx t wins success path

def balanceAgreement (balances : Array Nat) (wins : Nat → Bool) :=
  (List.range 14).all fun n => wins n == balances.contains n

theorem balanceAgreement_sound {balances wins} (ok : balanceAgreement balances wins) :
    ∀ n < 14, wins n = balances.contains n := by
  simpa [balanceAgreement,List.all_eq_true] using ok

open Reach in
private def requirements (g : Export) (dom : Domains) (archive start : Nat)
    (base : Array Nat) (school : Array String) (id : String) (menu := false) :
    M (Option Progress) := do
  let gates := g.saveRequirements.find? id
  if gates.any (·.isEmpty) then return none
  let gs := gates.getD #[]
  let some run := progress dom base (if menu then #[] else school) gs | return none
  let history ← guards dom (gs.filter (·.kind == "history"))
  let eligible ← both archive history
  unless ← initial eligible base 0 school do return none
  let miss ← both eligible (← diff 1 start)
  let hit ← both archive start
  let extra ← both hit (← diff 1 history)
  -- Menu requirements omit transferred history. For targets, every
  -- eligible archive must win and no excluded archive may win.
  let d ← get
  let wins : Array Nat → Nat → Bool := fun flags n => if menu then (initial hit flags n school).run' d
    else !((initial miss flags n school).run' d)
  if gs.any (·.kind == "progress") then
    unless balanceAgreement run.balances (wins run.flags) do return none
  else unless wins run.flags 0 do return none
  for n in run.balances do
    if ← initial extra run.flags n school then return none
  -- Supplying an unrelated extra clear must not validate a stronger claim.
  for f in gs.filterMap (·.flag) do
    if run.balances.all (wins (run.flags.filter (· != f))) then return none
  return some run

private def physicalMenu (p : Program) (c : Catalog) (g : Export) (nodes : Nodes)
    (site : Cursor) (scope : Option (Expr × Bool) := none) : Option (Node × Array String) := do
  let (_,os) ← menuShape p site
  let [m] := g.menus.toList.filter (fun m => m.choiceNodes[0]?.join.any fun id =>
    (sitesFor c id).any (·.site.cursor == site)) | none
  let n ← nodes[m.parentId]?
  let answers ← g.questions.find? m.parentId
  guard (n.menu == some true && answers.size == os.size && m.choiceNodes == answers.map some &&
    n.edges.size == os.size && n.gates.isNone)
  for j in [:answers.size] do
    let id := answers[j]!
    let a ← nodes[id]?
    guard (n.edges.any (fun e => e.to == id && e.gates.isNone && e.unresolved != some true) &&
      a.pick == some (n.id,id) && a.gates.isNone &&
      sitesFor c id == #[{id,site := {cursor := site,action := some (.choose j),scope}}])
  return (n,answers)

open SkillPanels.April23 in
private def panelBound (p : Program) (c : Catalog) (g : Export) (nodes : Nodes) : Bool := Id.run do
  let some (n,answers) := physicalMenu p c g nodes header (some scope) | return false
  let #[again,left,right] := answers | return false
  let some a := nodes[again]? | return false
  let some join := (nodes[left]?.bind (·.edges[0]?)).map (·.to) | return false
  unless sitesFor c join == cards join && nodes[join]?.any (·.gates.isNone) do return false
  for id in [left,right] do
    let some z := nodes[id]? | return false
    unless z.edges.size == 1 && z.edges.all (fun e =>
        e.to == join && e.gates.isNone && e.unresolved != some true) do return false
  -- The first skill is at MAX precisely after two prior training answers.
  let [loop] := a.edges.toList.filter (·.to == n.id) | return false
  let some gs := loop.gates | return false
  unless gs.size == 2 && loop.unresolved != some true do return false
  for src in [⟨1001,0⟩,⟨1002,4⟩] do
    unless gs.any (fun gate => gate.kind == "history" && gate.school != some true &&
      match gate.key,gate.accepts with
      | some key,some #[some id] => (nodes[id]?.bind (·.pick)) == some (key,id) &&
        (sitesFor c id).any (fun z => z.site.cursor == src && z.site.action == some (.choose 0))
      | _,_ => false) do return false
  return verifyExits p && MenuPath.check p header (some 0) maxRegs retry

open Reach in
/-- Compare the entire preimage at each physical answer, before specializing
to a particular resume. A free menu leaves the prefix unchanged. A forced
answer adds one literal to the prefix required at every later edit. -/
private def twinsRoots (p : Program) (c : Catalog) (g : Export) (idx : TargetIndex)
    (dom : Domains) (d : Twins.Target) (wins : Std.HashMap String Nat) : M Bool := do
  let mut prior ← guards dom (if d == .orb then
    #[{(default : Gate) with kind := "clear",flag := some 4,«matches» := some false}] else #[])
  let sites : List Cursor := [Twins.menu,⟨3501,193⟩,⟨3503,438⟩,⟨3504,64⟩,⟨3505,265⟩,⟨3505,349⟩]
  for site in (if d == .orb then sites ++ [⟨3507,241⟩] else sites) do
    let some (n,answers) := physicalMenu p c g idx.nodes site | return false
    unless wins[n.id]? == some prior do return false
    for j in [:answers.size] do
      unless Twins.boundRoot d site j prior (wins[answers[j]!]?.getD 0) do return false
    if let [j] := Twins.options d site then
      prior ← both prior (← picked dom n.id answers[j]!)
  return true

open Reach in
private def verifyTransfers (g : Export) (idx : TargetIndex) (dom : Domains)
    (archive : Nat) : M Bool := do
  let mut consumed : Std.HashSet String := {}
  let collect := fun (acc : Std.HashSet String) (gs : Array Gate) =>
    gs.foldlM (m := Option) (fun s gate =>
      if gate.kind == "history" && gate.school == some true then
        gate.key.map s.insert
      else some s) acc
  for n in g.nodes do
    let some next := collect consumed (n.gates.getD #[]) | return false
    consumed := next
    for e in n.edges do
      let some next := collect consumed (e.gates.getD #[]) | return false
      consumed := next
  for t in g.targets do
    let some next := collect consumed (t.routes.getD #[]).flatten | return false
    consumed := next
  unless distinct g.transfers.keys && g.transfers.keys.size == consumed.size &&
      g.transfers.keys.all (fun k => consumed.contains k && dom.contains k && !k.startsWith "@") do
    return false
  for run in g.transfers.runs do
    for gate in run do
      let some k := gate.key | return false
      let some values := gate.accepts | return false
      let some domain := dom[k]? | return false
      unless gate.kind == "history" && g.transfers.keys.contains k &&
          gate.school.isNone && gate.flag.isNone && gate.matches.isNone &&
          gate.requirement.isNone && !values.isEmpty &&
          values.all (·.all domain.contains) do
        return false
  let some schoolEnd := g.clears.find? (toString g.schoolClear) | return false
  unless idx.nodes.contains schoolEnd do return false
  let mut goal := 1
  for k in g.transfers.keys do
    goal ← both goal (← shadowEq dom k)
  let wins ← backward idx dom schoolEnd goal
  let expectedArchive ← projectShadow (wins[idx.root]?.getD 0)
  return expectedArchive == archive

open Reach in
private def semanticAudit (p : Program) (c : Catalog) (g : Export) (idx : TargetIndex) : M Results := do
  let mut dom := Std.HashMap.ofList g.questions.toList
  for n in g.nodes do
    if n.seen == some true then dom := dom.insertIfNew n.id #[n.id]
  let mut out : Results := {}
  let mut inventory : Std.HashSet String := {}
  let unlocked := ((idx.nodes[g.roots.after]?.bind (·.gates)).getD #[]).filterMap (·.flag)
  let mut circuits : Std.HashMap String (Array Nat) := {}
  for point in g.savePoints do
    let school := if point.section == "after-story" then g.transfers.keys else #[]
    let some roots ← compile dom school point.tests | do
      out := record out ("save/" ++ point.menu) false "invalid continuation decision or history bank"
      continue
    circuits := circuits.insert point.menu roots
  let archive ← disjunction dom g.transfers.runs
  unless ← verifyTransfers g idx dom archive do
    out := record out "save/transfers" false "school transfers differ from School Life reachability"
  for point in g.savePoints do
    if point.section != "after-story" then continue
    inventory := inventory.insert point.menu
    if point.replay == some true then continue -- Checked separately by fullBalance.
    let wins ← backward idx dom point.menu 1
    let menu ← requirements g dom archive (wins[g.roots.after]?.getD 0) unlocked g.transfers.keys point.menu true
    if menu.isNone then
      out := record out ("save/requirements/" ++ point.menu) false "save gate differs from menu reachability"
  for t in g.targets do
    let some n := idx.nodes[t.id]? | continue
    let sectionId := g.sections[n.section]?.getD ""
    let after := sectionId == "after-story"
    if t.kind == "bad" || t.kind == "achievement" || sectionId.startsWith "public/" ||
        (t.kind == "event" && t.eventKey.isNone && !after) then continue
    let goal ← disjunction dom (t.routes.getD #[#[]])
    let root := if after then g.roots.after else idx.root
    let wins ← backward idx dom t.id goal
    for d in [Twins.Target.ryou,.orb] do
      if sitesFor c t.id == #[{id := t.id,site := {cursor := Twins.goal d}}] then
        unless t.routes.isNone && (← twinsRoots p c g idx dom d wins) do
          out := record out ("save/free-rewind/" ++ t.id) false "answer preimage differs from the VM policy"
    let start := wins[root]?.getD 0
    let base := if after then unlocked else #[]
    let school := if after then g.transfers.keys else #[]
    inventory := inventory.insert t.id
    let some run ← requirements g dom (if after then archive else 1) start base school t.id | do
      out := record out ("save/requirements/" ++ t.id) false "save gate differs from target reachability"
      continue
    for point in g.savePoints do
      for arm in point.arms do
        let some path := arm.paths.find? t.id | continue
        let ok ← verifyPath idx dom point arm.choice t goal run path (circuits[point.menu]?.getD #[])
        unless ok do
          out := record out ("save/" ++ point.menu) false s!"incorrect continuation, prerequisites or outcome for {t.id}"
  for point in g.savePoints do
    for arm in point.arms do
      unless arm.targets.all inventory.contains do
        out := record out ("save/" ++ point.menu) false "unchecked save destination"
  for (id,_) in g.saveRequirements.toList do
    unless inventory.contains id do
      out := record out ("save/requirements/" ++ id) false "unexpected save gate"
  return out

/-- The pre-entry frame may already include any number of previous
visits. Compare only the tested bank, so unknown stays unknown. -/
theorem timing_sound {n : Node} {tests : Array Test} (ok : timing n tests)
    {nodes : Nodes} {ps : Dispatch.Picks} (node : nodes[n.id]? = some n)
    (pick : ps[n.id]? = n.pick) {t : Test} (mem : t ∈ tests)
    (history : t.gate.kind = "history") {k : String} (key : t.gate.key = some k)
    (s : Frame) :
    let read := fun (f : Frame) => (if t.gate.school == some true then f.school else f.current)[k]?
    read (Dispatch.observe nodes ps s n.id) = read s := by
  have h := Array.all_eq_true_iff_forall_mem.mp ok t mem
  simp [history,key] at h
  by_cases school : t.gate.school = some true
  · simp [Dispatch.observe,school]
  cases a : n.pick <;> by_cases b : n.seen = some true <;>
    simp [school,a,b,Dispatch.observe,node,pick,Std.HashMap.getElem?_insert] at h ⊢
  all_goals simp_all [eq_comm (a := k)]

/-- Bind the entire physical fork, independently of target labels or order. -/
def twinsBound (c : Catalog) (g : Export) : Bool :=
  let points := g.savePoints.filter fun point => point.arms.any fun a =>
    (sitesFor c a.choice).any (·.site.cursor == Twins.menu)
  match points.toList with
  | [point] =>
    (point.arms.flatMap (fun (a : SaveArm) => a.targets)).size == 3 &&
    [Twins.Target.ryou,.kyou,.orb].all fun d => point.arms.any fun a =>
      sitesFor c a.choice == #[{id := a.choice, site := {cursor := Twins.menu, action := some (.choose (Twins.option d))}}] &&
      a.targets.any fun id =>
        sitesFor c id == #[{id, site := {cursor := Twins.goal d}}] &&
        (a.paths.find? id).any (fun path => Twins.binding point.tests path.root d) &&
        g.targets.any (fun t => t.id == id && if d == .orb then t.kind == "orb" && t.flag == some 4
          else t.kind == "good" && t.flag.isNone)
  | _ => false

/-- The replay index must cover the physical writers used by save tests.
Check the ordered index consumed by traceFrameEvents, including aliases. -/
def indexed (c : Catalog) (idx : Tags) (n : Node) :=
  (n.pick.isNone && n.seen != some true) || (sitesFor c n.id).all fun z =>
    (idx.ordered[z.site.cursor]?.getD #[]).any (·.card == z)

def audit (p : Program) (c : Catalog) (g : Export) (table : Guide.Menus)
    (db extra : Corpus) (base : BaseSuggestions) (checkpointTags : Tags) : Results := Id.run do
  let goals := Std.HashSet.ofList (g.savePoints.toList.flatMap fun z =>
    z.arms.toList.flatMap fun a => a.targets.toList)
  let mut tapes := mergeSuggestions extra base goals
  let idx := buildTargetIndex g (buildNodes g)
  -- A skipped current-run writer is absent at joins in either chapter.
  -- School transfers have no writer in the AFTER STORY graph.
  let starts := descendantsOfMany idx.nodes #[idx.root,g.roots.after]
  let mut out : Results := (semanticAudit p c g idx).run' (Reach.setup {idx with fromRoot := starts})
  unless g.nodes.all (indexed c checkpointTags) do
    out := record out "save/checkpointTags" false "missing or mismatched checkpoint writer"
  if !g.savePoints.isEmpty && !panelBound p c g idx.nodes then
    out := record out "save/free-retry" false "unverified April 23 retry or direct exit"
  if !g.savePoints.isEmpty && !(twinsBound c g && Twins.check p) then
    out := record out "save/universal" false "unverified Fujibayashi checkpoint or continuation"
  let picks := answers table
  let choices := g.savePoints.flatMap fun z => z.arms.map (·.choice)
  let orders := g.saveChoices.toList.map (·.2.order)
  unless orders.all (· < g.nodes.size) && orders.eraseDups.length == orders.length &&
      distinct (g.savePoints.map (·.menu)) && distinct choices &&
      choices.size == g.forks.toList.length && dates c idx.nodes g do
    out := record out "save/inventory" false "invalid save menu, fork inventory or date ownership"
  for t in g.targets do
    if t.eventKey.isNone || !goals.contains t.id then continue
    for route in t.routes.getD #[] do
      let some title := pickTitleState db route (eventFlagMap g) none | continue
      let some ids := findPlannedChoices idx title.regs t.id route | continue
      tapes := tapes.insert t.id (#[tapeFor c ids] ++ tapes[t.id]?.getD #[])
  for point in g.savePoints do
    let id := "save/" ++ point.menu
    unless metadata c picks idx g point do
      out := record out id false "save prefix, conditional alternative, date or follow-up differs from its binding"
      continue
    let mut pending := groups g point
    for menu in table.bindings do
      unless menu.parentId == point.menu && menu.role == "live-choice" do continue
      let .ok pos := sceneId menu.scene >>= (atLine p · menu.menuLine) | continue
      let ds := destinations p c g point menu
      let paths := fun (src : Corpus) => (src.pool[pos]?.getD #[]).filterMap fun pt =>
        if likely src pt ds pending then some pt.path else none
      for path in seeds p c db g ds idx point pos ++ paths extra ++ paths db do
        if pending.isEmpty then break
        let names := path.state.names
        let some (s,m) := withHistoryMoves p {names} {} path.moves | continue
        let some (_,events) := traceFrameEvents p checkpointTags names (Solver.expand path.moves) | continue
        let frame := replayFrame idx.nodes picks s.regs events
        let live := evaluate point.tests frame
        let enabled := fun (d : Destination) =>
          live[d.path.root]? == some true && d.flag.all (fun f => frame.g f == 0)
        let covered := ds.filter enabled
        unless pending.any (fun group => group.all fun k =>
            covered.any fun d => (d.choice,d.target) == k) do continue
        let mut wins : Std.HashMap (String × String) Suffix := {}
        for d in covered do
          let k := (d.choice,d.target)
          if let some w := candidate p c tapes s m d then wins := wins.insert k w
        if wins.size != covered.size then continue
        unless shared p c names path.moves ds (fun _ _ d => wins[(d.choice,d.target)]?) enabled
          do continue
        pending := pending.filter fun group => !group.all wins.contains
    let note := match conflict picks point with
      | some (a,b) => s!"; catalog requires incompatible answers {a} and {b} across plans"
      | none => ""
    if pending.isEmpty then
      out := record out id true s!"{(groups g point).size} selections with every recommended alternative from one checkpoint per selection{note}"
    else
      out := recordGap out id s!"no common VM checkpoint for {pending.map (·[0]!.2)}{note}"
  return out

private def guidedCorpus (prep : PreparedCorpus) (g : Export) : Corpus := Id.run do
  let mut extra : Corpus := {}
  for choices in g.hints do
    if choices.isEmpty then continue
    if let .ok next := extra.add prep.program prep.idx (guided prep.program prep.catalog choices) then
      extra := next
  return extra

end Save

private def evalForksPure (prep : PreparedCorpus) (g : Export) (claims : Array Fork) (allPoints := false) : Results := Id.run do
  let mut out : Results := {}
  for f in claims do out := expect out f.id
  if claims.isEmpty && !allPoints then return out
  let goals := Std.HashSet.ofList (claims.toList.flatMap fun f => [f.goal,f.target])
  let extra := Save.guidedCorpus prep g
  if allPoints then
    out := mergeResults out (Save.audit prep.program prep.catalog g prep.table prep.db extra prep.baseSuggestions prep.idx)
  let tapes := mergeSuggestions extra prep.baseSuggestions goals
  for group in groupForkMenus prep.table claims do
    out := mergeResults out (evalForkGroup prep.program prep.catalog g prep.clearAwards extra prep.db tapes group)
  return mergeResults out (auditPrefixes prep.program prep.catalog prep.table #[] claims)

private def evalForksIO (prep : PreparedCorpus) (g : Export) (claims : Array Fork) (allPoints := false) : IO Results := do
  let mut out : Results := {}
  for f in claims do out := expect out f.id
  if claims.isEmpty && !allPoints then return out
  let nonEmptyHints := g.hints.filter (!·.isEmpty)
  let hintTasks ← nonEmptyHints.mapM fun choices =>
    IO.asTask (IO.lazyPure fun _ => guided prep.program prep.catalog choices)
  let mut extra : Corpus := {}
  for task in hintTasks do
    let path ← IO.wait task >>= IO.ofExcept
    if let .ok next := extra.add prep.program prep.idx path then extra := next
  let goals := Std.HashSet.ofList (claims.toList.flatMap fun f => [f.goal,f.target])
  let tapes := mergeSuggestions extra prep.baseSuggestions goals
  let forkTasks ← (groupForkMenus prep.table claims).mapM fun group =>
    IO.asTask (IO.lazyPure fun _ =>
      evalForkGroup prep.program prep.catalog g prep.clearAwards extra prep.db tapes group)
  if allPoints then
    out := mergeResults out (Save.audit prep.program prep.catalog g prep.table prep.db extra prep.baseSuggestions prep.idx)
  for task in forkTasks do
    out := mergeResults out (← IO.wait task >>= IO.ofExcept)
  return mergeResults out (auditPrefixes prep.program prep.catalog prep.table #[] claims)

/-- Each bit is one possible answer to one question, including the skipped
answer. Joining histories by union forgets correlations and ignoring persistent
gates adds paths. Only an absent path certifies an exclusion. -/
private structure AnswerBits where
  emptyRun : Nat := 0
  domain : Std.HashMap String Nat := {}
  answer : Std.HashMap (String × Option String) Nat := {}

private def AnswerBits.bind (bits : AnswerBits) (key value : String) : AnswerBits := Id.run do
  let mut bits := bits
  for v in [none, some value] do
    if bits.answer.contains (key, v) then continue
    let mask := 1 <<< bits.answer.size
    bits := {
      emptyRun := if v.isNone then bits.emptyRun ||| mask else bits.emptyRun
      domain := bits.domain.insert key (bits.domain[key]?.getD 0 ||| mask)
      answer := bits.answer.insert (key, v) mask
    }
  return bits

private def answerBits (nodes : Nodes) : AnswerBits := Id.run do
  let mut bits := {}
  for (_, n) in nodes do
    if let some (key, value) := n.pick then bits := AnswerBits.bind bits key value
    if n.seen == some true then bits := AnswerBits.bind bits n.id n.id
  return bits

private def AnswerBits.set (bits : AnswerBits) (state : Nat) (key value : String) : Nat :=
  (state ^^^ (state &&& bits.domain[key]!)) ||| bits.answer[(key, some value)]!

private def AnswerBits.restrict (bits : AnswerBits) (history : Nat) (gates : Array Gate) :
    Option Nat := do
  let mut state := history
  for gate in gates do
    if gate.kind != "history" || gate.school == some true then continue
    let some key := gate.key | continue
    let some domain := bits.domain[key]? | continue
    let some allowed := gate.accepts | continue
    let mask := allowed.foldl (fun acc v => acc ||| bits.answer[(key, v)]?.getD 0) 0
    let keep := state &&& mask
    guard (keep != 0)
    state := (state ^^^ (state &&& domain)) ||| keep
  return state

/-- Least fixed point of possible histories immediately before each node. Both
edge and destination guards consume the history after the source update. -/
private def possibleHistories (nodes : Nodes) (bits : AnswerBits) (start : String) (initial : Nat)
    (avoid : Array String := #[]) : Std.HashMap String Nat := Id.run do
  let mut byId : Std.HashMap String Nat := ({} : Std.HashMap String Nat).insert start initial
  let mut queue := #[start]
  let mut pending : Std.HashSet String := {start}
  let mut i := 0
  while i < queue.size do
    let id := queue[i]!
    i := i + 1
    pending := pending.erase id
    if avoid.contains id then continue
    let some n := nodes[id]? | continue
    let mut state := byId[id]!
    if let some (key, value) := n.pick then state := bits.set state key value
    if n.seen == some true then state := bits.set state id id
    for edge in n.edges do
      let some dest := nodes[edge.to]? | continue
      let some across := bits.restrict state (edge.gates.getD #[]) | continue
      let some inc := bits.restrict across (dest.gates.getD #[]) | continue
      let old := byId[edge.to]?
      let joined := old.getD 0 ||| inc
      if old == some joined then continue
      byId := byId.insert edge.to joined
      unless pending.contains edge.to do
        pending := pending.insert edge.to
        queue := queue.push edge.to
  return byId

/-- Extract only facts implied by the context. Leave disjunctions unconstrained. -/
private def contextPicks : Guide.ConditionFormula → Array String × Array String
  | .picked r => (#[r.nodeId], #[])
  | .not (.picked r) => (#[], #[r.nodeId])
  | .all xs => xs.attach.foldl (fun acc x =>
    have := Array.sizeOf_lt_of_mem x.property
    let (yes, no) := contextPicks x.val
    (acc.1 ++ yes, acc.2 ++ no)) (#[], #[])
  | _ => (#[], #[])

private def excludesTargets (nodes : Nodes) (root : String) (bits : AnswerBits) (prefixes : Std.HashMap String Nat)
    (src : String) (targets : Array String) (context : Option Guide.ConditionFormula := none)
    (avoid : Array String := #[]) :
    Bool := Id.run do
  let (yes, no) := context.map contextPicks |>.getD (#[], #[])
  let before := if no.isEmpty then prefixes else possibleHistories nodes bits root bits.emptyRun no
  let some state := before[src]? | return false
  let mut init := state
  for id in yes do
    let some (key, value) := nodes[id]?.bind (·.pick) | return false
    if state &&& bits.answer[(key, some value)]! == 0 then return false
    init := bits.set init key value
  let after := possibleHistories nodes bits src init avoid
  return targets.all fun dst => nodes.contains dst && !after.contains dst

/-- Verify declared route deadlines (`lastChance` / `hasLaterChance`) against
concrete VM cuts, corpus witnesses and the compiled planner graph. -/
def deadlineFindings (p : Program) (cat : Catalog) (book : Array Guide.Section) (nodes : Nodes) (db : Corpus) (root : String) : Results := Id.run do
  let mut out : Results := {}
  let bits := answerBits nodes
  let prefixes := possibleHistories nodes bits root bits.emptyRun
  let graph := Solver.buildGraph p #[]
  for ch in book do
    for claim in commitClaims ch do
      let others := schoolRouteKeys.filter (! (sectionRouteKeys claim.targetSection).contains ·)
      let targets := others.flatMap routeTargets
      let cut := excludesTargets nodes root bits prefixes claim.optionId targets
      out := record out s!"commit/{claim.optionId}" cut (if cut then "other School Life routes excluded after commitment" else "no exclusive route cut")
    for n in ch.nodes do
      for (idx, ex) in (n.endingExclusions.getD #[]).toList.enum do
        let src := ex.choiceId.getD n.id
        let cut := excludesTargets nodes root bits prefixes src (ex.excludedTargets.map (·.nodeId)) ex.«when»
        out := record out s!"exclusion/{n.id}/{idx}" cut
          (if cut then "excluded endings are cut off" else s!"no graph cut from {src} to excluded endings")
      for (idx, dl) in (n.routeDeadlines.getD #[]).toList.enum do
        let key := s!"deadline/{n.id}/{idx}:{dl.choiceId}:{dl.route}"
        let targets := Std.HashSet.ofList (routeTargets dl.route).toList
        if targets.isEmpty then
          out := record out key false s!"unknown route key {dl.route}"
          continue
        let siblings := ((ch.edges.filter (·.fromId == n.id)).map (·.to)).filter fun id =>
          id != dl.choiceId && ch.nodes.any (fun c => c.id == id && c.kind == "option")
        let mut sawKeepReach := false
        let mut sawLaterVia := false
        let mut skipCounterexample : Option (Nat × String × String) := none
        for (tIdx, rowsObs) in db.observations.toList.enum do
          let mut seen : Std.HashSet String := {}
          let mut mode : Nat := 0
          let mut sibId : String := ""
          let mut hitLater := false
          let mut hitFollowUp := dl.followUpId.isNone
          for row in rowsObs do
            match row with
            | .enter _ =>
              seen := {}
              mode := 0
              sibId := ""
              hitLater := false
              hitFollowUp := dl.followUpId.isNone
            | .cards _ ids _ =>
              if mode == 0 && dl.«when».all (evalSeenFormula seen) then
                if ids.contains dl.choiceId then
                  mode := 1
                else if let some s := siblings.find? ids.contains then
                  mode := 2
                  sibId := s
              if mode == 1 then
                if dl.followUpId.any ids.contains then hitFollowUp := true
                if hitFollowUp && ids.any targets.contains then sawKeepReach := true
              if mode == 2 then
                if dl.laterMenu.any (fun r => ids.contains r.nodeId) then hitLater := true
                if let some t := ids.find? targets.contains then
                  if skipCounterexample.isNone then skipCounterexample := some (tIdx, sibId, t)
                  if hitLater then sawLaterVia := true
              for id in ids do
                seen := seen.insert id
            | _ => pure ()
        let certified := (RouteDeadline.policy p cat ch n.id dl).any (RouteDeadline.check p graph)
        if dl.kind == "lastChance" then
          let mut misses := siblings
          if let some follow := dl.followUpId then
            let some (menu, _) := nodes[follow]?.bind (·.pick) |
              out := record out key false "follow-up has no menu"
              continue
            if let some m := nodes[menu]? then
              misses := misses ++ (m.edges.map (·.to)).filter (· != follow)
          let bypass := misses.find? fun sib =>
            !excludesTargets nodes root bits prefixes sib targets.toArray dl.«when»
          match skipCounterexample, bypass with
          | some (tIdx, sibId, t), _ =>
            out := record out key false s!"false last-chance deadline: trace {tIdx} took sibling {sibId} and still reached {t}"
          | none, some sib =>
            out := record out key false s!"missing graph cut for {dl.route} from sibling {sib}"
          | none, none =>
            if !certified then
              out := record out key false "uncertified VM last-chance cut"
            else if sawKeepReach then
              out := record out key true s!"last chance for {dl.route}: VM witness and no bypass in the planner graph"
            else
              out := expect out key
        else if dl.kind == "hasLaterChance" then
          if let some branch := dl.lockoutBranch then
            let opt := (book.find? (·.sectionId == branch.sectionId)).bind fun chapter =>
              (chapter.nodes.find? (·.id == branch.nodeId)).bind (·.choiceRef)
            let cut := opt.any fun ref =>
              excludesTargets nodes root bits prefixes n.id targets.toArray (some (.picked ref)) &&
              excludesTargets nodes root bits prefixes branch.nodeId targets.toArray
            let reached := db.observations.any fun rows => rows.any fun
              | .cards _ ids _ => ids.contains branch.nodeId
              | _ => false
            out := record out (key ++ "/lockout") (cut && reached)
              (if cut && reached then "checked later route lockout" else "missing route lockout or VM witness")
          if dl.«when».isNone then
            let last := dl.laterMenu.any fun later =>
              excludesTargets nodes root bits prefixes dl.choiceId #[later.nodeId] &&
              siblings.all fun sib => excludesTargets nodes root bits prefixes sib targets.toArray none #[later.nodeId]
            out := record out (key ++ "/later") last
              (if last then "last remaining entry menu after skipping the first opportunity"
               else "later menu is optional or also occurs on the first path")
          if !certified then
            out := record out key false "uncertified VM later-menu cut"
          else if sawKeepReach && sawLaterVia then
            out := record out key true s!"verified skipping {dl.choiceId} still reaches {dl.route} via {dl.laterMenu.map (·.nodeId) |>.getD "?"}"
          else
            out := record out key false s!"expected later entry path to {dl.route} after skipping {dl.choiceId}"
        else
          out := record out key false s!"unknown deadline kind {dl.kind}"
  return out

/-- Extract the `award/*`, `repeat/*`, and `clear/*` prerequisite findings
consumed by `evalEndingSummaries` from a baseline evaluation. -/
def endingSummaryPrereqs (findings : Array Finding) : Results := Id.run do
  let mut out : Results := {}
  for f in findings do
    if f.id.startsWith "award/" || f.id.startsWith "repeat/" || f.id.startsWith "clear/" then
      out := out.insert f.id f
  return out

/-- Evaluate `g.endingSummaries` against precomputed baseline `award/*`,
`repeat/*`, and `clear/*` findings. Valid when the mutated export does not
invalidate those baseline prerequisite verdicts. -/
def evaluateEndingSummaries (prep : PreparedCorpus) (g : Export) (prereqs : Results) : Array Finding := Id.run do
  let nodes := buildNodes g
  let endings := Std.HashMap.ofList g.endings.toList
  return sortFindings (evalEndingSummaries prep.db prep.picks prep.book g nodes endings prereqs)

def evaluatePure (prep : PreparedCorpus) (g : Export) (scope : EvalScope := .all) : Array Finding := Id.run do
  match scope with
  | .award cardId =>
    return sortFindings (evalAwardsFiltered prep (buildNodes g) (eventFlagMap g) (some cardId))
  | .observation =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let out := mergeResults baseOut
      (evalObservationRange prep g nodes flags endings resumesByStart 0 prep.db.observations.size)
    return sortFindings (mergeResults out (auditObservations prep nodes g))
  | .fork id =>
    let claims := (associations g).filter (·.id == id)
    return sortFindings (evalForksPure prep g claims)
  | .target id =>
    return sortFindings (evalTargets prep g id)
  | .endingSummary =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let mut out := mergeResults baseOut (evalAwardsFiltered prep nodes (eventFlagMap g) none)
    out := mergeResults out
      (evalObservationRange prep g nodes flags endings resumesByStart 0 prep.db.observations.size)
    out := evalEndingSummaries prep.db prep.picks prep.book g nodes endings out
    return sortFindings (mergeResults out (auditObservations prep nodes g))
  | .all =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let mut out := mergeResults baseOut (evalAwardsFiltered prep nodes (eventFlagMap g) none)
    out := mergeResults out
      (evalObservationRange prep g nodes flags endings resumesByStart 0 prep.db.observations.size)
    out := mergeResults out (evalForksPure prep g (associations g) true)
    out := mergeResults out (evalTargets prep g none)
    out := mergeResults out (deadlineFindings prep.program prep.catalog prep.book nodes prep.db g.roots.school)
    out := evalEndingSummaries prep.db prep.picks prep.book g nodes endings out
    return sortFindings (mergeResults out (auditObservations prep nodes g))

private def collectTargetIds (book : Array Guide.Section) (g : Export) : Array String := Id.run do
  let mut ids : Array String := #[]
  let mut seen : Std.HashSet String := {}
  for ch in book do
    for n in ch.nodes do
      if (match n.progressRequirement with | some (.event _) => true | _ => false) || n.targetRule.isSome then
        if !seen.contains n.id then
          seen := seen.insert n.id
          ids := ids.push n.id
  for t in g.targets do
    if t.routes.any (!·.isEmpty) && !seen.contains t.id then
      seen := seen.insert t.id
      ids := ids.push t.id
  return ids

private def launchTargetTasks (prep : PreparedCorpus) (g : Export) (nodes : Nodes) :
    IO (Array (_root_.Task (Except IO.Error Results))) := do
  let ids := collectTargetIds prep.book g
  if ids.isEmpty then return #[]
  let index := buildTargetIndex g nodes
  let cfg := prep.targetCfg.orElse fun _ => buildTargetCfg prep.program prep.catalog prep.book
  let prep := {prep with targetCfg := cfg}
  ids.mapM fun id => IO.asTask (IO.lazyPure fun _ => evalTargets prep g (some id) index)

def evaluate (prep : PreparedCorpus) (g : Export) (parallel := true)
    (scope : EvalScope := .all) : IO (Array Finding) := do
  unless parallel do return evaluatePure prep g scope
  match scope with
  | .award cardId =>
    return sortFindings (evalAwardsFiltered prep (buildNodes g) (eventFlagMap g) (some cardId))
  | .observation =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let n := prep.db.observations.size
    let chunkSize := max 1 ((n + 7) / 8)
    let mut obsTasks := #[]
    let mut pos := 0
    while pos < n do
      let start := pos
      let stop := min n (pos + chunkSize)
      obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ =>
        evalObservationRange prep g nodes flags endings resumesByStart start stop))
      pos := stop
    let mut out := baseOut
    for task in obsTasks do
      out := mergeResults out (← IO.wait task >>= IO.ofExcept)
    return sortFindings (mergeResults out (auditObservations prep nodes g))
  | .fork id =>
    let claims := (associations g).filter (·.id == id)
    return sortFindings (← evalForksIO prep g claims)
  | .target id =>
    return sortFindings (evalTargets prep g id)
  | .endingSummary =>
    return evaluatePure prep g .endingSummary
  | .all =>
    let (nodes,flags,endings,resumesByStart,baseOut) := observationContext prep g
    let awardTask ← IO.asTask (IO.lazyPure fun _ => evalAwardsFiltered prep nodes (eventFlagMap g) none)
    let targetTasks ← launchTargetTasks prep g nodes
    let deadlineTask ← IO.asTask (IO.lazyPure fun _ => deadlineFindings prep.program prep.catalog prep.book nodes prep.db g.roots.school)
    let n := prep.db.observations.size
    let chunkSize := max 1 ((n + 7) / 8)
    let mut obsTasks := #[]
    let mut pos := 0
    while pos < n do
      let start := pos
      let stop := min n (pos + chunkSize)
      obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ =>
        evalObservationRange prep g nodes flags endings resumesByStart start stop))
      pos := stop
    let forkOut ← evalForksIO prep g (associations g) true
    let mut out := mergeResults baseOut (← IO.wait awardTask >>= IO.ofExcept)
    for task in obsTasks do
      out := mergeResults out (← IO.wait task >>= IO.ofExcept)
    out := mergeResults out forkOut
    for task in targetTasks do
      out := mergeResults out (← IO.wait task >>= IO.ofExcept)
    out := mergeResults out (← IO.wait deadlineTask >>= IO.ofExcept)
    out := evalEndingSummaries prep.db prep.picks prep.book g nodes endings out
    return sortFindings (mergeResults out (auditObservations prep nodes g))

structure ComparePhase1 where
  program : Program
  catalog : Catalog
  exportData : Export
  book : Array Guide.Section
  table : Guide.Menus
  db : Corpus
  picks : Picks
  idx : Tags
  clearAwards : Array Guide.ClearAward
  nodes : Nodes
  baseOut : Results
  claims : Array Fork
  suggestionTasks : Array (_root_.Task (Except IO.Error SuggestionChunk))
  awardPrepTasks : Array (_root_.Task (Except IO.Error PreparedAward))
  hintTasks : Array (_root_.Task (Except IO.Error Solver.Path))
  obsTasks : Array (_root_.Task (Except IO.Error Results))
  targetTasks : Array (_root_.Task (Except IO.Error Results))

structure ComparePhase2 where
  db : Corpus
  picks : Picks
  book : Array Guide.Section
  exportData : Export
  nodes : Nodes
  baseOut : Results
  claims : Array Fork
  obsTasks : Array (_root_.Task (Except IO.Error Results))
  awardEvalTask : _root_.Task (Except IO.Error Results)
  deadlineTask : _root_.Task (Except IO.Error Results)
  forkTasks : Array (_root_.Task (Except IO.Error Results))
  targetTasks : Array (_root_.Task (Except IO.Error Results))

/-- Launch all Phase 1 planner leaf tasks (suggestion chunks, award prep, guided
hints, and observation chunks). All `IO.wait` calls stay on the main thread. -/
def launchComparePhase1 (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section)
    (table : Guide.Menus) (db : Corpus) (baseIdx : Option Tags := none)
    (saves : Option Guide.SaveData := none) : IO ComparePhase1 := do
  let (picks,idx,forks,shared,exits,baseExpected,awardPairs,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let stubPrep : PreparedCorpus :=
    ⟨p,c,book,table,db,picks,idx,forks,shared,exits,baseExpected,#[],clearAwards,{},none,saves⟩
  let (nodes,flags,endings,resumesByStart,baseOut) := observationContext stubPrep g
  let claims := associations g
  let suggestionTasks ← if claims.isEmpty && g.savePoints.isEmpty then pure #[] else launchPrepareSuggestions db
  let awardPrepTasks ← awardPairs.mapM fun (ch,a) =>
    IO.asTask (IO.lazyPure fun _ => prepareAward p c idx db ch a)
  let hintTasks ← if claims.isEmpty && g.savePoints.isEmpty then pure #[] else
    (g.hints.filter (!·.isEmpty)).mapM fun choices =>
      IO.asTask (IO.lazyPure fun _ => guided p c choices)
  let targetTasks ← launchTargetTasks stubPrep g nodes
  let n := db.observations.size
  let chunkSize := max 1 ((n + 7) / 8)
  let mut obsTasks := #[]
  let mut pos := 0
  while pos < n do
    let start := pos
    let stop := min n (pos + chunkSize)
    obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ =>
      evalObservationRange stubPrep g nodes flags endings resumesByStart start stop))
    pos := stop
  obsTasks := obsTasks.push (← IO.asTask (IO.lazyPure fun _ => auditDispatch stubPrep nodes g.school))
  return ⟨p,c,g,book,table,db,picks,idx,clearAwards,nodes,baseOut,claims,
    suggestionTasks,awardPrepTasks,hintTasks,obsTasks,targetTasks⟩

/-- Join Phase 1 planner prep tasks on the main thread and launch Phase 2 leaf
tasks (`evalAwardsFiltered` and `evalForkGroup` workers). -/
def advanceComparePhase2 (ph1 : ComparePhase1) : IO ComparePhase2 := do
  let mut awards := Array.mkEmpty ph1.awardPrepTasks.size
  for task in ph1.awardPrepTasks do
    awards := awards.push (← IO.wait task >>= IO.ofExcept)
  let events := eventFlagMap ph1.exportData
  let awardEvalTask ← IO.asTask (IO.lazyPure fun _ => Id.run do
    let mut acc : Results := {}
    for pa in awards do
      acc := evalAward ph1.nodes ph1.picks events pa acc
    return acc)
  let forkTasks ← do
    let baseSuggestions ← joinPrepareSuggestions ph1.suggestionTasks
    let mut extra : Corpus := {}
    for task in ph1.hintTasks do
      let path ← IO.wait task >>= IO.ofExcept
      if let .ok next := extra.add ph1.program ph1.idx path then extra := next
    let goals := Std.HashSet.ofList (ph1.claims.toList.flatMap fun f => [f.goal,f.target])
    let tapes := mergeSuggestions extra baseSuggestions goals
    let save ← IO.asTask (IO.lazyPure fun _ =>
      Save.audit ph1.program ph1.catalog ph1.exportData ph1.table ph1.db extra baseSuggestions ph1.idx)
    let jobs ← (groupForkMenus ph1.table ph1.claims).mapM fun group =>
      IO.asTask (IO.lazyPure fun _ =>
        evalForkGroup ph1.program ph1.catalog ph1.exportData ph1.clearAwards extra ph1.db tapes group)
    pure (jobs.push save)
  let deadlineTask ← IO.asTask (IO.lazyPure fun _ => deadlineFindings ph1.program ph1.catalog ph1.book ph1.nodes ph1.db ph1.exportData.roots.school)
  let audit ← IO.asTask (IO.lazyPure fun _ =>
    auditPrefixes ph1.program ph1.catalog ph1.table ph1.exportData.resumes ph1.claims)
  return ⟨ph1.db, ph1.picks, ph1.book, ph1.exportData, ph1.nodes, ph1.baseOut, ph1.claims, ph1.obsTasks, awardEvalTask,
    deadlineTask, forkTasks.push audit, ph1.targetTasks⟩

/-- Join all remaining planner leaf tasks on the main thread and assemble sorted findings. -/
def joinCompare (ph2 : ComparePhase2) : IO (Array Finding) := do
  let mut out := mergeResults ph2.baseOut (← IO.wait ph2.awardEvalTask >>= IO.ofExcept)
  out := mergeResults out (← IO.wait ph2.deadlineTask >>= IO.ofExcept)
  for task in ph2.obsTasks do
    out := mergeResults out (← IO.wait task >>= IO.ofExcept)
  let mut forkOut : Results := {}
  for f in ph2.claims do forkOut := expect forkOut f.id
  for task in ph2.forkTasks do
    forkOut := mergeResults forkOut (← IO.wait task >>= IO.ofExcept)
  out := mergeResults out forkOut
  for task in ph2.targetTasks do
    out := mergeResults out (← IO.wait task >>= IO.ofExcept)
  let endings := Std.HashMap.ofList ph2.exportData.endings.toList
  out := evalEndingSummaries ph2.db ph2.picks ph2.book ph2.exportData ph2.nodes endings out
  return sortFindings out

def compareTargetIO (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (targetId : String) (baseIdx : Option Tags := none) : IO (Array Finding) := do
  let (picks,idx,forks,shared,exits,baseExpected,_,clearAwards) :=
    prepareSkeleton p c book table baseIdx
  let stubPrep : PreparedCorpus :=
    ⟨p,c,book,table,db,picks,idx,forks,shared,exits,baseExpected,#[],clearAwards,{},none,none⟩
  let findings := sortFindings (evalTargets stubPrep g (some targetId))
  if findings.isEmpty then
    throw (IO.userError s!"unknown planner target {targetId}")
  return findings

def compareDeadlinesIO (p : Program) (cat : Catalog) (g : Export) (book : Array Guide.Section) (db : Corpus) : IO (Array Finding) := do
  let nodes := buildNodes g
  return sortFindings (deadlineFindings p cat book nodes db g.roots.school)

def compareIO (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) (saves : Option Guide.SaveData := none) : IO (Array Finding) := do
  let ph1 ← launchComparePhase1 p c g book table db baseIdx saves
  let ph2 ← advanceComparePhase2 ph1
  joinCompare ph2

def compare (p : Program) (c : Catalog) (g : Export) (book : Array Guide.Section) (table : Guide.Menus)
    (db : Corpus) (baseIdx : Option Tags := none) (saves : Option Guide.SaveData := none) : Array Finding :=
  evaluatePure {preparePure p c book table db baseIdx with saves} g

end Clannad.Verify.Planner
