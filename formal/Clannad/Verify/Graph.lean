import Clannad.EdgeFlow
import Clannad.Verify.Corpus
import Clannad.Verify.Task

namespace Clannad.Verify
open Solver

private def endingEntryArr (as : ArrState) (entry : Option State) (a : Action) : Option State :=
  if a matches .enter _ | .interrupt then none
  else if as.cursor == some ⟨444,0⟩ then some as.toState
  else entry

private def recordInputArr (inputs : List (Cursor × Action)) (as : ArrState) (a : Action) : List (Cursor × Action) :=
  match a, as.cursor with
  | .enter _, _ => []
  | .choose _, some pos | .answer _, some pos => (pos, a) :: inputs
  | _, _ => inputs

def replayStart (p : Program) (names : NameMode) (history : List Action)
    (presentation : Bool) : Option EdgeStart := do
  unless presentation do
    let (s,m,inputs) ← PackedReplay.trackArr p (fun _ _ room => room)
      (fun as (m,inputs) a => (recordChoiceArr p m as a, recordInputArr inputs as a))
      {names} (({} : Choices), ([] : List (Cursor × Action))) history
    return ⟨s,m,none,inputs⟩
  let (s,m,entry,inputs) ← PackedReplay.trackArr p (fun pos _ => PackedReplay.before pos ⟨444,0⟩)
    (fun as (m,entry,inputs) a => (recordChoiceArr p m as a, endingEntryArr as entry a, recordInputArr inputs as a))
    {names} (({} : Choices), (none : Option State), ([] : List (Cursor × Action))) history
  return ⟨s,m,entry,inputs⟩

def traceInterval (p : Program) (db : Corpus) (h : Hit) (presentation : Bool)
    (cache : TracePrefixCache := #[]) :
    R (Certificate × EdgeStart) := do
  let some run := db.traces[h.trace]? | throw "unknown trace"
  let history := run.slice 0 h.start
  let actions := run.slice h.start h.stop
  let start? := match cache[h.trace]?.bind (·[h.start]?) with
    | some s => some s
    | none => replayStart p run.names history presentation
  let some start := start? | throw "invalid trace interval"
  let some target := replay p start.state actions | throw "invalid trace interval"
  return (⟨run.names,history,actions,target⟩,start)

private def acceptedTrace (p : Program) (c : Catalog) (chapter : Guide.Section) (db : Corpus)
    (src dst : String) (presentation : Bool) (cache : TracePrefixCache := #[]) :
    R (Certificate × EdgeStart × Hit) := do
  let hits := db.edgeHits chapter.sectionId src dst
  if hits.isEmpty then throw "unobserved successor"
  let idx := sectionIndex c chapter
  let mut lastError : Option String := none
  for hit in hits do
    match traceInterval p db hit presentation cache with
    | .error err => lastError := some err
    | .ok (cert,start) =>
      if edgeTarget p c chapter src dst idx cert.names start.state start.choices cert.actions ==
          some cert.target then return (cert,start,hit)
      lastError := some "interval rejected by direct successor checker"
  throw (appendLastError s!"all {hits.size} successor candidates rejected" lastError)

def edgeFromTrace (p : Program) (c : Catalog) (chapter : Guide.Section) (db : Corpus)
    (src dst : String) : R (Certificate × Hit) := do
  let (cert,_,hit) ← acceptedTrace p c chapter db src dst false
  return (cert,hit)

/-- Compare replay-derived successors against the declared graph, independently
of the forward loop over declarations. Exiting a section ends its observation. -/
def missingObserved (p : Program) (c : Catalog) (book : Array Guide.Section) (db : Corpus)
    (cache : TracePrefixCache := #[]) :
    Array Finding := Id.run do
  let declared := Std.HashSet.ofList (book.toList.flatMap fun ch =>
    ch.edges.toList.map (fun e => (e.fromId,e.to)))
  let mut missing := #[]
  for ch in book do
    let idx := sectionIndex c ch
    for ((src,dst),hits) in db.edges[ch.sectionId]?.getD {} do
      if declared.contains (src,dst) then continue
      let some node := c.nodes[src]? | continue
      if node.kind == "quit" || node.terminal == some true || node.dateRole == some "exit" then continue
      unless c.sectionsByNode[dst]? == some ch.sectionId do continue
      if node.jumps.any (fun j => j.kind == .menuReturn &&
          j.target.sectionId == ch.sectionId && j.target.nodeId == dst) then continue
      for hit in hits do
        let .ok (cert,start) := traceInterval p db hit false cache | continue
        unless edgeTarget p c ch src dst idx cert.names start.state start.choices cert.actions ==
            some cert.target do continue
        missing := missing.push (finding "missingSuccessor" (src ++ " → " ++ dst) "ERROR"
          "the next guide observation on this run has no declared edge" (some hit.stop))
        break
  return missing.qsort (·.id < ·.id)

def pointAt (p : Program) (w : Guide.SourcePoint) : R Observation := do
  let pos ← atLine p (← sceneId w.scene) w.line
  let some i := p.fetch pos | throw "missing ending instruction"
  unless w.serial.isSome || w.asset.isSome do throw "ending witness missing serial or asset"
  if let some sn := w.serial then
    let some n := sn.toNat? | throw "invalid ending serial"
    unless i.op == .nar (some n) do throw "ending serial mismatch"
  if let some asset := w.asset then
    let .event (.background n) := i.op | throw "expected ending background"
    unless (String.mk (Nat.toDigits 16 n)).toLower == asset do throw "ending background mismatch"
  return ⟨pos,some .advance,none,none,0⟩

private def validateEndingFrom (p : Program) (c : Catalog) (e : Guide.Edge) (cert : Certificate)
    (startFor : Bool → Option EdgeStart) : R Unit := do
  let key := (c.nodes[e.to]?).bind (·.presentation)
  let some w := e.endingWitness | do
    if key.isSome then throw "missing source witness for a numbered common ending"
    return
  let cue ← pointAt p w
  if cue.cursor.scene != 444 then
    unless key.isNone && validProfile p cert.names && Epoch.sameRun.permits cert.actions &&
        (startFor false).any (fun start =>
          replayVisits p start.state [cue] cert.actions == some (cert.target,[])) do
      throw "ending cue missing in this interval"
    return
  let some xs := key.bind (Ending.templateFor p) | throw "missing full ending presentation"
  let some ins := p.fetch cue.cursor | throw "unknown ending cue"
  let some start := startFor true | throw "illegal ending path"
  let some (s,entry) := PackedReplay.trackArr p (fun pos _ => PackedReplay.before pos ⟨444,0⟩)
    endingEntryArr start.state start.entry cert.actions | throw "illegal ending path"
  let some entry := entry | throw "no common ending entry in this run"
  unless s == cert.target && s.cursor.isNone && Ending.checkEndingCardFor p entry xs ins do
    throw "full presentation at the actual ending entry differs"

def validateEnding (p : Program) (c : Catalog) (e : Guide.Edge) (cert : Certificate) : R Unit :=
  validateEndingFrom p c e cert (replayStart p cert.names cert.history)

private def needsEntry (c : Catalog) (e : Guide.Edge) : Bool :=
  e.endingWitness.isSome && (c.nodes[e.to]?.bind (·.presentation)).isSome

private def validEndingEdgeFrom (p : Program) (c : Catalog) (ch : Guide.Section) (e : Guide.Edge)
    (idx : CardIndex) (cert : Certificate) (start : EdgeStart) : Bool :=
  edgeTarget p c ch e.fromId e.to idx cert.names start.state start.choices cert.actions ==
    some cert.target && (validateEndingFrom p c e cert (fun _ => some start)).isOk

def checkedEndingEdge (p : Program) (c : Catalog) (ch : Guide.Section) (e : Guide.Edge)
    (idx : CardIndex) (cert : Certificate) : Bool :=
  (replayStart p cert.names cert.history (needsEntry c e)).any
    (validEndingEdgeFrom p c ch e idx cert)

def checkedTraceEnding (p : Program) (c : Catalog) (ch : Guide.Section) (e : Guide.Edge)
    (idx : CardIndex) (db : Corpus) (hit : Hit) : Bool :=
  (traceInterval p db hit (needsEntry c e)).toOption.any fun (cert,start) =>
    validEndingEdgeFrom p c ch e idx cert start

/-- Edge IDs that occur more than once in one chapter. The report key is the
chapter and ID, so every colliding edge must be excluded before a witness can be
cached or reused. -/
private def duplicateEdgeIds (ch : Guide.Section) : Std.HashSet String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut duplicates : Std.HashSet String := {}
  for e in ch.edges do
    if seen.contains e.id then duplicates := duplicates.insert e.id
    else seen := seen.insert e.id
  return duplicates

def mappingFindings (c : Catalog) (ch : Guide.Section) : Array Finding :=
  (missingCards c ch).map fun id =>
    finding "cardMapping" id "EVIDENCE_GAP"
      s!"missing source mapping in {ch.sectionId} ({c.nodes[id]!.kind})" none

def edgeEvidence (p : Program) (c : Catalog) (ch : Guide.Section) (corpus : Corpus)
    (proved : Proved) (e : Guide.Edge) (cache : TracePrefixCache := #[]) : R Evidence := do
  let key := ch.sectionId ++ "/" ++ e.id
  if let some hit := proved[("edge",key)]? then return ⟨hit.stop⟩
  let some src := c.goals[e.fromId]? | throw s!"missing source anchor {e.fromId}"
  let some dst := c.goals[e.to]? | throw s!"missing target anchor {e.to}"
  unless src.any (fun a => dst.any (directCoverage c ch a ·)) do
    throw s!"incomplete intermediate card coverage in {ch.sectionId}"
  let (cert,start,_hit) ← acceptedTrace p c ch corpus e.fromId e.to (needsEntry c e) cache
  validateEndingFrom p c e cert (fun _ => some start)
  return ⟨cert.history.length+cert.actions.length⟩

private def feasible (p : Program) (c : Catalog) (interval : EdgeFlow.Interval) (cs : Thunk EdgeFlow.Callers)
    (src dst : String) (accept : EdgeFlow.Segment → Bool) :=
  (sitesFor c src).any fun x => (sitesFor c dst).any fun y =>
    EdgeFlow.search p cs interval x y accept

private def cueOK (p : Program) (c : Catalog) (e : Guide.Edge) (w : EdgeFlow.Segment) : Bool := Id.run do
  let mut entry := none
  -- Some cards are already inside the common presentation. Reconstruct
  -- the entry and require an actual automatic prefix to the local source.
  if needsEntry c e && w.start.cursor.any (·.scene == 444) then
    let initial := {w.start with cursor := some ⟨444,0⟩}
    let mut s := initial
    for _ in [:77] do
      if s == w.start then break
      let some t := transition p s .advance | return false
      s := t
    unless s == w.start do return false
    entry := some initial
  let cert : Certificate := ⟨w.start.names,[],w.acts,w.stop⟩
  return (validateEndingFrom p c e cert (fun _ => some ⟨w.start,w.mem,entry,[]⟩)).isOk

private def displayGraph := EdgeDisplay.graph Generated.program

private initialize traceFrontiers : Bool ← do
  return (← IO.getEnv "CLANNAD_COVERAGE") == some "1"

/-- Counts concern exclusion of undeclared successors. A covered pair still
needs its own positive replay. The two premise counts are subsets of static. -/
private structure Frontiers where
  sectionId : String
  declared : Nat := 0
  declaredPairs : Nat := 0
  staticallyCertified : Nat := 0
  certifiedPairs : Nat := 0
  restored : Nat := 0
  freshOnly : Nat := 0
  replayOnly : Array String := #[]
  unsupportedFallback : Array String := #[]
  refuted : Array String := #[]
  deriving Lean.ToJson

/-- A complete frontier must close at every physical binding. Partial
chapters retain their concrete diagnostics and do not certify empty cuts. -/
private def missingStatic (p : Program) (c : Catalog) (ch : Guide.Section) (idx : CardIndex)
    (cs : Thunk EdgeFlow.Callers) (complete : Bool) (observed : Array Finding) : Array Finding := Id.run do
  let sources := ch.nodes.filter fun n =>
    n.kind != "quit" && n.terminal != some true && n.dateRole != some "exit"
  let targets := fun (n : Guide.Node) =>
    ((ch.edges.toList.filter (·.fromId == n.id)).map (·.to) ++
      (n.jumps.toList.filter fun j => j.kind == .menuReturn && j.target.sectionId == ch.sectionId).map
        (·.target.nodeId)).eraseDups
  let mut stats : Frontiers := {sectionId := ch.sectionId, declared := sources.size}
  let some checked := (if complete then EdgeFlow.returns p cs.get else none) | do
    if traceFrontiers then
      stats := {stats with unsupportedFallback := sources.map (·.id)
                           declaredPairs := sources.foldl (fun a n => a + (targets n).length) 0}
      dbg_trace "frontierCoverage {Lean.Json.compress (Lean.toJson stats)}"
    return observed
  let tab := EdgeDisplay.build p displayGraph idx
  let ordinary := tab.filter fun c _ => !EdgeDisplay.requiresSave idx c
  let cone := EdgeFlow.cone p checked idx displayGraph
  let mut rows := observed
  for n in sources do
    let roots := ((sitesFor c n.id).toList.map (·.site.cursor)).eraseDups
    let ds := targets n
    stats := {stats with declaredPairs := stats.declaredPairs + ds.length}
    let saved := roots.any (EdgeDisplay.requiresSave idx)
    let certify := fun index => roots.mapM (EdgeFlow.frontier p checked idx index cone n.id)
    let covered := fun cuts => EdgeFlow.covered cuts ds.contains
    let plain := if saved then (certify ordinary).filter covered else none
    let base := plain.orElse fun _ => certify tab
    -- Keep unconditional cuts first. Only refine mixed upper bounds
    -- at sites with a checked invariant for runs from fresh stores.
    let refined := if base.any covered then none else roots.mapM (EdgeFlow.fresh p checked idx tab cone n.id)
    let some cuts := refined.orElse (fun _ => base) | do
      stats := {stats with unsupportedFallback := stats.unsupportedFallback.push n.id}
      continue
    if roots.isEmpty then
      stats := {stats with unsupportedFallback := stats.unsupportedFallback.push n.id}
      continue
    if covered cuts then
      stats := {stats with staticallyCertified := stats.staticallyCertified + 1
                           certifiedPairs := stats.certifiedPairs + ds.length
                           restored := stats.restored + (saved && plain.isNone).toNat
                           freshOnly := stats.freshOnly + refined.isSome.toNat}
      continue
    let candidates := (cuts.flatMap Prod.fst).eraseDups
    -- Only simultaneous or convergent cuts diagnose omissions by themselves.
    if candidates.length > 1 && !cuts.all Prod.snd then
      stats := {stats with replayOnly := stats.replayOnly.push n.id}
      continue
    stats := {stats with refuted := stats.refuted.push n.id}
    for dst in candidates do
      if ds.contains dst then continue
      let key := n.id ++ " → " ++ dst
      unless observed.any (·.id == key) do
        rows := rows.push (finding "missingSuccessor" key "ERROR"
          "the declared successors do not cover the direct VM frontier" none)
  if traceFrontiers then
    dbg_trace "frontierCoverage {Lean.Json.compress (Lean.toJson stats)}"
  return rows.qsort (·.id < ·.id)

def graphFindings (p : Program) (c : Catalog) (ch : Guide.Section) (corpus : Corpus)
    (proved : Proved) (cache : TracePrefixCache := #[]) : Array Finding := Id.run do
  let idx := sectionIndex c ch
  let cs := Thunk.mk fun _ => EdgeFlow.callers p
  let mut rows := mappingFindings c ch
  let complete := rows.isEmpty
  let declared := Std.HashSet.ofList (ch.edges.toList.map fun e => (e.fromId,e.to))
  for (src,dst) in c.menuPairs do
    if c.sectionsByNode[src]? == some ch.sectionId && !declared.contains (src,dst) then
      rows := rows.push (finding "menu" (src ++ " → " ++ dst) "ERROR" "game option has no successor edge" none)
  let duplicates := duplicateEdgeIds ch
  for e in ch.edges do
    let key := ch.sectionId ++ "/" ++ e.id
    -- A duplicate ID cannot identify one declared successor. Report every
    -- colliding edge with both endpoints before any proved witness is consulted.
    if duplicates.contains e.id then
      let conflicts := ch.edges.filter fun other => other.id == e.id &&
        (other.fromId != e.fromId || other.to != e.to)
      let detail := if conflicts.isEmpty then "another copy of the same endpoints"
        else String.intercalate ", " <| conflicts.toList.map fun other =>
          s!"{other.fromId} → {other.to}"
      rows := rows.push (finding "edge" key "ERROR"
        s!"duplicate edge id {e.id} in {ch.sectionId}: {e.fromId} → {e.to} conflicts with {detail}" none)
      continue
    let evidence := edgeEvidence p c ch corpus proved e cache
    if !complete || feasible p c (.within idx) cs e.fromId e.to (cueOK p c e) then
      rows := rows.push (result "edge" key (evidence.map (·.steps)))
    else
      rows := rows.push (finding "edge" key "ERROR"
        s!"no certified direct VM interval for {e.fromId} → {e.to}" none)
  let seen := missingObserved p c #[ch] corpus cache
  return rows ++ missingStatic p c ch idx cs complete seen

/-- Search only for replay gaps here. The final report independently checks
static intervals and omitted successors, which cannot be fixed by more tapes. -/
def graphOpenGaps (p : Program) (c : Catalog) (ch : Guide.Section) (corpus : Corpus)
    (proved : Proved) : Array (String × String) × Array String := Id.run do
  let mut gaps := (mappingFindings c ch).map fun f => (f.kind, f.id)
  let mut passedEdges := #[]
  let duplicates := duplicateEdgeIds ch
  for e in ch.edges do
    if duplicates.contains e.id then continue
    let key := ch.sectionId ++ "/" ++ e.id
    match edgeEvidence p c ch corpus proved e with
    | .ok _ => passedEdges := passedEdges.push key
    | .error _ => gaps := gaps.push ("edge", key)
  return (gaps, passedEdges)

/-- Absence means undeclared. Any passing incoming edge suffices, even
when other edges for the same presentation have no witness. -/
private def presentationRows (c : Catalog) (book : Array Guide.Section)
    (passed : Std.HashSet String) (localOnly : Bool) : Array Finding := Id.run do
  let mut status : Std.HashMap String Bool := {}
  for ch in book do
    for e in ch.edges do
      let some key := c.nodes[e.to]?.bind (·.presentation) | continue
      if status[key]? != some true then
        status := status.insert key (passed.contains (ch.sectionId ++ "/" ++ e.id))
  let mut rows := #[]
  for key in Ending.presentationKeys do
    let declared := status[key]?
    if localOnly && declared.isNone then continue
    let proved := declared.getD false
    rows := rows.push (finding "endingPresentation" key (if proved then "PASS" else "EVIDENCE_GAP")
      (if proved then "replayed the full source presentation on its declared incoming edge"
      else if declared.isNone then "missing guide mapping for this distinct source presentation"
      else "no checked incoming edge for the full presentation") none)
  return rows

def presentationFindings (c : Catalog) (book : Array Guide.Section) (edges : Array Finding)
    (localOnly : Bool) : Array Finding :=
  let passed := edges.foldl (fun acc f =>
    if f.kind == "edge" && f.status == "PASS" then acc.insert f.id else acc) ({} : Std.HashSet String)
  presentationRows c book passed localOnly

def presentationOpenGaps (c : Catalog) (book : Array Guide.Section) (passedEdges : Std.HashSet String)
    (localOnly : Bool) : Array (String × String) :=
  (presentationRows c book passedEdges localOnly).filterMap fun f =>
    if f.status == "EVIDENCE_GAP" then some (f.kind,f.id) else none

/-- Graph tasks for one chapter: each declared edge whose endpoints are mapped. -/
def graphTasks (p : Program) (c : Catalog) (ch : Guide.Section) (histories : Std.HashSet Cursor)
    (localHistory : Bool) (scope : VerifyOptions) : Array Task := Id.run do
  let mut work := #[]
  let standard := sectionIndex c ch
  let duplicates := duplicateEdgeIds ch
  for e in ch.edges do
    unless scope.includes .graph do break
    -- A duplicated key would let the first proved direction answer for every
    -- edge with the same ID. None of them may enter the proof cache.
    if duplicates.contains e.id then continue
    let some sources := c.goals[e.fromId]? | continue
    let some dests := c.goals[e.to]? | continue
    unless sources.any (fun a => dests.any (directCoverage c ch a ·)) do continue
    let idx := standard
    let .ok plans := objectives c [e.fromId,e.to] | continue
    let check := checkedEndingEdge p c ch e idx
    let hits := fun (db : Corpus) => db.edgeHits ch.sectionId e.fromId e.to
    let covered := fun db => (hits db).any (checkedTraceEnding p c ch e idx db)
    work := work.push {
      key := ("edge",ch.sectionId ++ "/" ++ e.id)
      plans := plans
      covered := covered
      accepts := check
      acceptsFrom := some fun names start actions target =>
        validEndingEdgeFrom p c ch e idx ⟨names,[],actions,target⟩ start
      historySites := histories
      indexed := some hits
      titleStateOnly := localHistory }
  return work

/-- Production and report consumption share one jump id. A target reached by a
single jump keeps the historical id; equal-target jumps from one node carry
their position so their separate proofs cannot be exchanged. -/
def jumpKey (n : Guide.Node) (index : Nat) : String :=
  let dst := ((n.jumps[index]?).map (·.target.nodeId)).getD ""
  if (n.jumps.filter (·.target.nodeId == dst)).size > 1 then
    s!"{n.id} → {dst} #{index}"
  else s!"{n.id} → {dst}"

private def destinationIndex (c : Catalog) (target : Guide.Ref) : Option CardIndex := do
  let ch ← c.chapters[target.sectionId]?
  guard (missingCards c ch).isEmpty
  return sectionIndex c ch

private def handoffFrom (p : Program) (c : Catalog) (idx : Option CardIndex)
    (src dst : String) (w : EdgeFlow.Segment) :=
  (sitesFor c src).any fun x => (sitesFor c dst).any fun y => EdgeFlow.cross p idx x y w

private def handoff (p : Program) (c : Catalog) (idx : Option CardIndex)
    (src dst : String) (cert : Certificate) :=
  checkCertificate p [] cert && (withHistory p {names := cert.names} {} cert.history).any fun (s,m) =>
    handoffFrom p c idx src dst ⟨s,m,cert.actions,cert.target⟩

def jumpClaim (p : Program) (c : Catalog) (db : Corpus)
    (ch : Guide.Section) (n : Guide.Node) (j : Guide.Jump) (cached : Option Hit := none) : R Evidence := do
  checkRefSection c j.target
  let dst := c.nodes[j.target.nodeId]!
  if j.kind != .transition then
    let (cert,_hit) ← edgeFromTrace p c ch db n.id dst.id
    return ⟨cert.history.length+cert.actions.length⟩
  let idx := destinationIndex c j.target
  let hits := cached.toArray ++ db.jumps[(n.id,dst.id)]?.getD #[]
  if hits.isEmpty then throw "unobserved jump"
  let mut lastError : Option String := none
  for hit in hits do
    match extract db p hit with
    | .error err => lastError := some err
    | .ok cert =>
      if handoff p c idx n.id dst.id cert then return ⟨hit.stop⟩
      lastError := some "jump candidate failed the destination check"
  throw (appendLastError s!"all {hits.size} jump candidates rejected" lastError)

def jumpFindings (p : Program) (c : Catalog) (ch : Guide.Section) (corpus : Corpus)
    (proved : Proved) : Array Finding := Id.run do
  let idx := sectionIndex c ch
  let cs := Thunk.mk fun _ => EdgeFlow.callers p
  let mut rows := #[]
  for n in ch.nodes do
    for (index,j) in n.jumps.toList.enum do
      let key := jumpKey n index
      if (j.kind != .transition) != (j.target.sectionId == ch.sectionId) then
        rows := rows.push (finding "jump" key "ERROR" "jump kind disagrees with its target section" none)
        continue
      let evidence : R Evidence := do
        let cached := proved[("jump",key)]?
        if j.kind != .transition then
          if let some hit := cached then return ⟨hit.stop⟩
        unless c.goals.contains n.id do throw s!"missing jump source {n.id}"
        unless c.goals.contains j.target.nodeId do throw s!"missing jump target {j.target.nodeId}"
        jumpClaim p c corpus ch n j cached
      let interval := if j.kind == .transition then EdgeFlow.Interval.handoff (destinationIndex c j.target)
        else .within idx
      if (checkRefSection c j.target).isOk &&
          feasible p c interval cs n.id j.target.nodeId (fun _ => true) then
        rows := rows.push (result "jump" key (evidence.map (·.steps)))
      else
        rows := rows.push (finding "jump" key "ERROR" "no certified VM jump interval" none)
  return rows

/-- Interval-start variant of `checkEndpoints` when `(s, m)` is already the
result of `withHistory` on the certificate's history prefix. -/
def checkEndpointsFrom (p : Program) (c : Catalog) (src dst : String)
    (names : NameMode) (s : State) (m : Choices) (actions : List Action) (target : State) : Bool := Id.run do
  unless validProfile p names && Epoch.sameRun.permits actions do return false
  let a :: _ := actions | return false
  let first := (sitesFor c src).filter (fun o => o.matches s a m)
  if first.isEmpty then return false
  let some (t,n) := withHistory p s m actions.dropLast | return false
  let some last := actions.getLast? | return false
  unless transition p t last == some target do return false
  let final := (sitesFor c dst).filter (fun o => o.matches t last n)
  if actions.length == 1 && src != dst && c.sectionsByNode[src]? == c.sectionsByNode[dst]? then
    return first.any fun x => final.any fun y => x.site.order < y.site.order
  return !final.isEmpty

/-- Jump tasks for cross-section transitions and retry edges. -/
def jumpTasks (p : Program) (c : Catalog) (ch : Guide.Section)
    (n : Guide.Node) (histories : Std.HashSet Cursor) (localHistory : Bool)
    (scope : VerifyOptions) : Array Task := Id.run do
  let mut work := #[]
  for (index,j) in n.jumps.toList.enum do
    unless scope.includes .jumps do break
    let dst := j.target.nodeId
    unless (checkRefSection c j.target).isOk do continue
    let key := ("jump",jumpKey n index)
    let covered : Corpus → Bool := fun db => (jumpClaim p c db ch n j).isOk
    let .ok goalPlans := objectives c [n.id,dst] | continue
    let idx := sectionIndex c ch
    let dest := destinationIndex c j.target
    let check := if j.kind != .transition then acceptsEdge p c ch n.id dst idx
      else handoff p c dest n.id dst
    let checkFrom : NameMode → EdgeStart → List Action → State → Bool :=
      if j.kind != .transition then
        fun names start actions target =>
          edgeTarget p c ch n.id dst idx names start.state start.choices actions == some target
      else
        fun names start actions target =>
          validProfile p names && handoffFrom p c dest n.id dst ⟨start.state,start.choices,actions,target⟩
    let indexed : Option (Corpus → Array Hit) := if j.kind != .transition then
      some (fun db => db.edgeHits ch.sectionId n.id dst)
      else some (fun db => db.jumps[(n.id,dst)]?.getD #[])
    let localJump := if j.kind != .transition then localHistory else
      ![n.id,dst].any (fun id => (sitesFor c id).any (·.fromSave))
    work := work.push {
      key := key
      plans := goalPlans
      covered := covered
      accepts := check
      acceptsFrom := some checkFrom
      historySites := histories
      indexed := indexed
      titleStateOnly := localJump }
  return work

end Clannad.Verify
