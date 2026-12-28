import Clannad.SkipCauseSufficiency
import Clannad.Verify.EventNecessity
import Clannad.Verify.Task
import Clannad.SkipCut
import Clannad.Verify.Progress

namespace Clannad.Verify

structure SkipEvents where
  picked : Std.HashSet String := {}
  observed : Std.HashSet String := {}
  deriving Inhabited

def SkipEvents.record (events : SkipEvents) (card : CardSite) : SkipEvents :=
  { observed := events.observed.insert card.id
    picked := if card.site.action matches some (.choose _) then events.picked.insert card.id
              else events.picked }

structure SkipRunState where
  current : SkipEvents := {}
  saved : Option SkipEvents := none
  loaded : Option SkipEvents := none
  deriving Inhabited

def SkipRunState.forNode (st : SkipRunState) (fromSave : Bool) : Option SkipEvents :=
  if fromSave then st.loaded else some st.current

def isCrossRun (c : Catalog) (n : Guide.Node) (menuId : String) : Bool :=
  c.sectionsByNode[n.id]? == some "after-story" &&
    c.sectionsByNode[menuId]? != some "after-story"

def entranceOccurred (events : SkipEvents) (e : Guide.SkipEntrance) : Bool :=
  match e.kind with
  | .picked => events.picked.contains e.ref.nodeId
  | .observed => events.observed.contains e.ref.nodeId

/-- Replay the strict prefix independently of corpus indexes, tracking both
current-run and school-save/After-Story transfer events. -/
def skipHistory (p : Program) (c : Catalog) (ids : List String)
    (names : NameMode) (actions : List Action) : Option SkipRunState := do
  let cards := ids.eraseDups.flatMap fun id => (sitesFor c id).toList
  -- Stop before every watched site. School transfers are writes, so they
  -- cannot occur inside an uninterrupted narration span.
  let limit := fun pos (_ : Choices × SkipRunState) room => cards.foldl (fun n card =>
    PackedReplay.before pos card.site.cursor n) room
  let update := fun (s : ArrState) (ctx : Choices × SkipRunState) (a : Action) => Id.run do
    let mem := ctx.1
    let mut st := ctx.2
    if a matches .enter _ then st := {st with current := {}, loaded := none}
    for card in cards do
      if card.matchesArr s a mem then st := {st with current := st.current.record card}
    if a == .advance then
      if let some pos := s.cursor then
        if schoolTransfer p pos true then st := {st with saved := some st.current}
        else if schoolTransfer p pos false then st := {st with loaded := st.saved}
    return (recordChoiceArr p mem s a, st)
  let (_, _, st) ← PackedReplay.trackArr p limit update {names} (({} : Choices), ({} : SkipRunState)) actions
  return st

def skipBypassWatchIds (menuId : String) (bypass : Guide.SkipBypass) : List String :=
  match bypass.skipped with
  | some prev => [menuId, bypass.nodeId, prev]
  | none => [menuId, bypass.nodeId]

def checkSkippedOnlyWitness (p : Program) (c : Catalog) (n : Guide.Node) (menuId : String)
    (cert : Certificate) : Bool :=
  validProfile p cert.names && n.skippedOnly == some true &&
    (withHistory p {names := cert.names} {} cert.history).any fun (s, m) =>
      cert.actions == [.advance] && transition p s .advance == some cert.target &&
      (sitesFor c n.id).any (fun g => g.matches s .advance m) &&
      (skipHistory p c [menuId] cert.names cert.history).any fun st =>
        (st.forNode (isCrossRun c n menuId)).any fun events =>
          !events.observed.contains menuId

def checkSkipBypassWitness (p : Program) (c : Catalog) (menuId : String)
    (bypass : Guide.SkipBypass) (rejoinId : String) (cert : Certificate) : Bool :=
  validProfile p cert.names &&
    match cert.actions with
    | [a] =>
      (withHistory p {names := cert.names} {} cert.history).any fun (s, m) =>
        transition p s a == some cert.target &&
        (sitesFor c rejoinId).any (fun g => g.matches s a m) &&
        (skipHistory p c (skipBypassWatchIds menuId bypass) cert.names cert.history).any fun st =>
          !st.current.observed.contains menuId &&
          st.current.observed.contains bypass.nodeId &&
          bypass.skipped.all fun prev => !st.current.observed.contains prev
    | _ => false

def checkSkipEntranceWitness (p : Program) (c : Catalog) (menuId : String)
    (entrance : Guide.SkipEntrance) (cert : Certificate) : Bool :=
  validProfile p cert.names &&
    match cert.actions with
    | [a] =>
      (withHistory p {names := cert.names} {} cert.history).any fun (s, m) =>
        transition p s a == some cert.target &&
        (sitesFor c menuId).any (fun g => g.matches s a m) &&
        (skipHistory p c [entrance.ref.nodeId] cert.names cert.history).any fun st =>
          entranceOccurred st.current entrance
    | _ => false

private theorem anySome {α : Type} {o : Option α} {q : α → Bool} :
    o.any q = true ↔ ∃ x, o = some x ∧ q x = true := by
  cases o <;> simp

private theorem allSome {α : Type} {o : Option α} {q : α → Bool} :
    o.all q = true ↔ ∀ x, o = some x → q x = true := by
  cases o <;> simp

theorem checkSkippedOnlyWitness_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {menuId : String} {cert : Certificate}
    (h : checkSkippedOnlyWitness p c n menuId cert = true) :
    validProfile p cert.names = true ∧ n.skippedOnly = some true ∧
    ∃ s m st events,
      withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
      Reachable p {names := cert.names} s ∧
      cert.actions = [.advance] ∧ transition p s .advance = some cert.target ∧
      (sitesFor c n.id).any (fun g => g.matches s .advance m) = true ∧
      skipHistory p c [menuId] cert.names cert.history = some st ∧
      st.forNode (isCrossRun c n menuId) = some events ∧
      events.observed.contains menuId = false := by
  simp only [checkSkippedOnlyWitness, Bool.and_eq_true, anySome, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨profile, hso⟩, ⟨s, m⟩, hist, ⟨⟨acts, step⟩, guard⟩, st, hst, events, hev, hnot⟩ := h
  exact ⟨profile, hso, s, m, st, events, hist, recorded_reachable (withHistory_sound hist),
    acts, step, guard, hst, hev, hnot⟩

def refuteSkippedOnly (p : Program) (c : Catalog) (n : Guide.Node) : Bool :=
  Progress.refutes p (sitesFor c n.id) fun _ => true

theorem refuteSkippedOnly_sound {p : Program} {c : Catalog} {n : Guide.Node}
    (h : refuteSkippedOnly p c n = true) (menuId : String) (cert : Certificate) :
    ¬ checkSkippedOnlyWitness p c n menuId cert = true := by
  intro accepted
  obtain ⟨_,_,s,m,_,_,_,reach,_,_,hit,_⟩ := checkSkippedOnlyWitness_sound accepted
  obtain ⟨i,hi,matched⟩ := Array.any_eq_true.mp hit
  exact Progress.refutes_sound (possible := fun _ => true) h reach
    (Array.getElem_mem hi) matched (fun _ _ => rfl)

theorem checkSkipBypassWitness_sound {p : Program} {c : Catalog} {menuId : String}
    {bypass : Guide.SkipBypass} {rejoinId : String} {cert : Certificate}
    (h : checkSkipBypassWitness p c menuId bypass rejoinId cert = true) :
    validProfile p cert.names = true ∧
    ∃ a s m st,
      cert.actions = [a] ∧
      withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
      Reachable p {names := cert.names} s ∧
      transition p s a = some cert.target ∧
      (sitesFor c rejoinId).any (fun g => g.matches s a m) = true ∧
      skipHistory p c (skipBypassWatchIds menuId bypass) cert.names cert.history = some st ∧
      st.current.observed.contains menuId = false ∧
      st.current.observed.contains bypass.nodeId = true ∧
      (∀ prev, bypass.skipped = some prev → st.current.observed.contains prev = false) := by
  unfold checkSkipBypassWitness at h
  cases hacts : cert.actions with
  | nil => simp [hacts] at h
  | cons a rest =>
    cases rest with
    | cons _ _ => simp [hacts] at h
    | nil =>
      simp only [hacts, Bool.and_eq_true, anySome, allSome, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨profile, ⟨s, m⟩, hist, ⟨step, guard⟩, st, hst, ⟨hnot, hobs⟩, hprev⟩ := h
      exact ⟨profile, a, s, m, st, rfl, hist, recorded_reachable (withHistory_sound hist),
        step, guard, hst, hnot, hobs, hprev⟩

theorem checkSkipEntranceWitness_sound {p : Program} {c : Catalog} {menuId : String}
    {entrance : Guide.SkipEntrance} {cert : Certificate}
    (h : checkSkipEntranceWitness p c menuId entrance cert = true) :
    validProfile p cert.names = true ∧
    ∃ a s m st,
      cert.actions = [a] ∧
      withHistory p {names := cert.names} {} cert.history = some (s, m) ∧
      Reachable p {names := cert.names} s ∧
      transition p s a = some cert.target ∧
      (sitesFor c menuId).any (fun g => g.matches s a m) = true ∧
      skipHistory p c [entrance.ref.nodeId] cert.names cert.history = some st ∧
      entranceOccurred st.current entrance = true := by
  unfold checkSkipEntranceWitness at h
  cases hacts : cert.actions with
  | nil => simp [hacts] at h
  | cons a rest =>
    cases rest with
    | cons _ _ => simp [hacts] at h
    | nil =>
      simp only [hacts, Bool.and_eq_true, anySome, beq_iff_eq] at h
      obtain ⟨profile, ⟨s, m⟩, hist, ⟨step, guard⟩, st, hst, hocc⟩ := h
      exact ⟨profile, a, s, m, st, rfl, hist, recorded_reachable (withHistory_sound hist),
        step, guard, hst, hocc⟩

def isSkipBadged (n : Guide.Node) : Bool :=
  n.includesSkipped == some true || n.skippedOnly == some true ||
    n.routeBadges.any (·.effect == "untrigger")

private def isMenuNode (c : Catalog) (menuId : String) : Bool :=
  c.nodes.contains menuId && c.menuPairs.any (·.1 == menuId) && !(sitesFor c menuId).isEmpty

private def conditionParents (c : Catalog) (ch : Guide.Section) (nodeId : String) : Array Guide.Node :=
  (ch.edges.filter (·.to == nodeId)).filterMap fun e =>
    match c.nodes[e.fromId]? with
    | some p => if p.kind == "condition" then some p else none
    | none => none

private def resolveSkipBranch (c : Catalog) (ch : Guide.Section) (n : Guide.Node) :
    Except String (Guide.Node × String) := do
  if n.skippedOnly == some true then
    if n.choiceRef.isSome then throw "skippedOnly cannot set choiceRef"
    if n.includesSkipped == some true then throw "skippedOnly cannot set includesSkipped"
  let parents := conditionParents c ch n.id
  let #[parent] := parents | throw s!"skip marker outside unique condition branch (found {parents.size} condition parents)"
  if n.choiceRef.isSome then
    let siblingSkippedOnly := ch.edges.any fun e =>
      e.fromId == parent.id && e.to != n.id &&
        (c.nodes[e.to]?.any (·.skippedOnly == some true))
    if siblingSkippedOnly then throw "skip belongs to the absent-only sibling"
  if let some ref := parent.conditionRef then
    checkRefSection c ref
    unless isMenuNode c ref.nodeId do throw s!"{ref.nodeId}: referenced skip source is not a known menu"
    return (parent, ref.nodeId)
  if parent.conditionFormula.isSome then
    let some cref := n.choiceRef | throw "formula skip branch is missing choiceRef"
    checkRefSection c cref
    let some (menuId, _) := c.menuPairs.find? (·.2 == cref.nodeId)
      | throw s!"{cref.nodeId}: choiceRef does not belong to a known menu"
    unless isMenuNode c menuId do throw s!"{menuId}: resolved formula skip source is not a known menu"
    return (parent, menuId)
  throw "condition parent has no conditionRef or conditionFormula for skip source"

private abbrev Adjacency := Std.HashMap String (Array String)

private def adjacency (ch : Guide.Section) (reverse : Bool) : Adjacency := Id.run do
  let mut adj : Adjacency := {}
  for e in ch.edges do
    let (u, v) := if reverse then (e.to, e.fromId) else (e.fromId, e.to)
    adj := adj.insert u ((adj[u]?.getD #[]).push v)
  return adj

private def closure (adj : Adjacency) (seeds : List String) : Std.HashSet String := Id.run do
  let mut seen := Std.HashSet.ofList seeds
  let mut pending := seeds
  while !pending.isEmpty do
    let u :: rest := pending | break
    pending := rest
    for v in adj[u]?.getD #[] do
      unless seen.contains v do
        seen := seen.insert v
        pending := v :: pending
  return seen

private def bypassExits (ch : Guide.Section) (menuId : String) :
    Std.HashSet (String × String) := Id.run do
  let incoming := adjacency ch true
  let ancestors := closure incoming [menuId]
  let downstream := closure (adjacency ch false) [menuId]
  let rejoining := closure incoming downstream.toList
  let mut exits : Std.HashSet (String × String) := {}
  for e in ch.edges do
    if e.fromId != menuId && ancestors.contains e.fromId &&
        !ancestors.contains e.to && rejoining.contains e.to then
      exits := exits.insert (e.fromId, e.to)
  return exits

private def bypassRejoinNodes (c : Catalog) (ch : Guide.Section) (menuId bypassId : String) :
    Array String := Id.run do
  let adj := adjacency ch false
  let down := (closure adj [menuId]).erase menuId
  let mut seen : Std.HashSet String := ({} : Std.HashSet String).insert bypassId
  let mut bq : Array String := #[bypassId]
  let mut bqi := 0
  let mut out : Array String := #[]
  while bqi < bq.size do
    let u := bq[bqi]!
    bqi := bqi + 1
    if down.contains u && !(sitesFor c u).isEmpty then
      out := out.push u
      continue
    for v in adj[u]?.getD #[] do
      if v != menuId && !seen.contains v then
        seen := seen.insert v
        bq := bq.push v
  return out

private def hasSkipChainCycle (causes : Guide.SkipCauses) (start : String) : Bool := Id.run do
  let mut visited : Std.HashSet String := {}
  let mut stack : List String := [start]
  let mut fuel := causes.causes.size * 4 + 16
  while !stack.isEmpty && fuel > 0 do
    fuel := fuel - 1
    let cur :: rest := stack | break
    stack := rest
    let some cause := causes.causes[cur]? | continue
    for b in cause.bypasses do
      let some next := b.skipped | continue
      if next == start then return true
      unless visited.contains next do
        visited := visited.insert next
        stack := next :: stack
  return false

/-- The first history gate accepting absence is a mixed choice or an exclusion. -/
private def fallbackChoice (n : Guide.Node) : Option Guide.Ref :=
  (if n.includesSkipped == some true then n.choiceRef else none) <|>
    n.unlessChoice.bind (fun exclusions => exclusions.refs[0]?)

private def validateSkipCause (c : Catalog) (causes : Guide.SkipCauses)
    (used : Std.HashSet String) (localOnly : Bool)
    (menuId : String) (cause : Guide.SkipCause) : Except String Unit := do
  unless localOnly || used.contains menuId do
    throw s!"unused skip cause {menuId}"
  unless isMenuNode c menuId do
    throw s!"{menuId}: skip cause target is not a known menu"
  let some menuSection := c.sectionsByNode[menuId]? | throw s!"{menuId}: missing section"
  let some menuCh := c.chapters[menuSection]? | throw s!"{menuId}: missing chapter {menuSection}"
  if cause.entrances.isEmpty then throw s!"{menuId}: empty skip cause entrances"
  let mut seenEntrances : Std.HashSet String := {}
  for e in cause.entrances do
    checkRefSection c e.ref
    if seenEntrances.contains e.ref.nodeId then
      throw s!"{menuId}: duplicate skip entrance {e.ref.nodeId}"
    seenEntrances := seenEntrances.insert e.ref.nodeId
    unless c.sectionsByNode[e.parentId]? == some e.ref.sectionId do
      throw s!"{menuId}: invalid entrance parent {e.parentId} for {e.ref.nodeId}"
    let some entCh := c.chapters[e.ref.sectionId]?
      | throw s!"{menuId}: missing chapter {e.ref.sectionId}"
    let hasEdge := entCh.edges.any fun edge => edge.fromId == e.parentId && edge.to == e.ref.nodeId
    let hasOther := entCh.edges.any fun edge => edge.fromId == e.parentId && edge.to != e.ref.nodeId
    unless hasEdge && hasOther do
      throw s!"{menuId}: entrance {e.ref.nodeId} is not a branching child of {e.parentId}"
    match e.kind with
    | .picked =>
      unless c.menuPairs.contains (e.parentId, e.ref.nodeId) &&
          (sitesFor c e.ref.nodeId).any (fun g => g.site.action matches some (.choose _)) do
        throw s!"{menuId}: picked entrance {e.ref.nodeId} is not a choice of {e.parentId}"
    | .observed =>
      unless c.nodes[e.parentId]?.any (·.kind == "condition") == true &&
          !c.menuPairs.any (·.2 == e.ref.nodeId) &&
          !(sitesFor c e.ref.nodeId).isEmpty do
        throw s!"{menuId}: observed entrance {e.ref.nodeId} is not a condition branch of {e.parentId}"
    if (c.nodes[e.ref.nodeId]?.bind fallbackChoice).isSome then
      let ancestors := closure (adjacency menuCh true) [menuId]
      for edge in entCh.edges do
        if edge.fromId == e.parentId && !ancestors.contains edge.to &&
            !cause.bypasses.any (fun b => b.parentId == edge.fromId && b.nodeId == edge.to) then
          throw s!"{menuId}: missing explicit bypass {edge.to}"
  let some bypasses := cause.explicitBypasses | return ()
  let mut exits := bypassExits menuCh menuId
  for b in bypasses do
    let edge := (b.parentId, b.nodeId)
    unless exits.contains edge do
      throw s!"{menuId}: invalid or duplicate bypass {b.parentId} -> {b.nodeId}"
    exits := exits.erase edge
    unless c.sectionsByNode[b.nodeId]? == some menuSection &&
        c.sectionsByNode[b.parentId]? == some menuSection do
      throw s!"{menuId}: bypass {b.parentId} -> {b.nodeId} is outside section {menuSection}"
    let some node := c.nodes[b.nodeId]? | throw s!"{menuId}: unknown bypass {b.nodeId}"
    let expected ← match fallbackChoice node with
      | none => pure none
      | some ref => do
        checkRefSection c ref
        let some (source, _) := c.menuPairs.find? (·.2 == ref.nodeId)
          | throw s!"{menuId}: unknown fallback choice {ref.nodeId}"
        pure (some source)
    unless b.skipped == expected do
      throw s!"{menuId}: invalid skipped reference for bypass {b.nodeId}, expected {expected}"
    if (sitesFor c b.nodeId).isEmpty then
      throw s!"{menuId}: bypass {b.nodeId} has no mapped script site"
    if (bypassRejoinNodes c menuCh menuId b.nodeId).isEmpty then
      throw s!"{menuId}: bypass {b.nodeId} does not rejoin a continuation of {menuId}"
    if let some prev := b.skipped then
      if prev == menuId then
        throw s!"{menuId}: bypass {b.nodeId} chains to itself"
      unless causes.causes.contains prev do
        throw s!"{menuId}: bypass {b.nodeId} chains to unknown skip cause {prev}"
      if hasSkipChainCycle causes menuId then
        throw s!"{menuId}: cyclic chained skip cause via {prev}"
  for (parentId, nodeId) in exits do
    throw s!"{menuId}: missing bypass {parentId} -> {nodeId}"

private structure SkipCorpusScan where
  skippedOnlyCount : Std.HashMap String Nat := {}
  skippedOnlyError : Std.HashMap String String := {}
  skippedOnlyCandidates : Std.HashMap String (Array Hit) := {}
  menuVisitCount : Std.HashMap String Nat := {}
  menuVisitError : Std.HashMap String String := {}
  skippedBranchCount : Std.HashMap String Nat := {}
  skippedBranchError : Std.HashMap String String := {}
  entranceCandidates : Std.HashMap (String × String) (Array Hit) := {}
  bypassCandidates : Std.HashMap (String × String) (Array (String × Hit)) := {}

private def witnessLimit : Nat := 16

private def pushBounded {α : Type} (arr : Array α) (x : α) : Array α :=
  if arr.size < witnessLimit then arr.push x else arr

private structure BranchInfo where
  node : Guide.Node
  menuId : String
  fromSave : Bool
  skippedOnly : Bool

private def scanSkipCorpus (causes : Guide.SkipCauses)
    (branchById : Std.HashMap String BranchInfo)
    (rejoinTargets : Std.HashMap String (Array (String × Guide.SkipBypass)))
    (activeCauses : Std.HashSet String) (db : Corpus) : SkipCorpusScan := Id.run do
  let mut scan : SkipCorpusScan := {}
  -- Only these IDs are queried in current, saved or loaded histories. Include
  -- every chain source, even outside the reporting scope.
  let mut watched := branchById.fold (fun acc _ info => acc.insert info.menuId) ({} : Std.HashSet String)
  for (menu, cause) in causes.causes do
    watched := watched.insert menu
    for e in cause.entrances do watched := watched.insert e.ref.nodeId
    for b in cause.bypasses do
      watched := watched.insert b.nodeId
      if let some prev := b.skipped then watched := watched.insert prev
  let chainFuel := causes.causes.size + 1
  for traceIdx in [:db.observations.size] do
    let events := db.observations[traceIdx]!
    let mut current : Std.HashSet String := {}
    let mut saved : Option (Std.HashSet String) := none
    let mut loaded : Option (Std.HashSet String) := none
    let mut pendingStep : Option Nat := none
    let mut pendingIds : Array String := #[]
    for ev in events do
      match ev with
      | .enter _ =>
        current := {}
        loaded := none
        pendingStep := none
        pendingIds := #[]
      | .transfer save =>
        for id in pendingIds do current := current.insert id
        pendingStep := none
        pendingIds := #[]
        if save then saved := some current else loaded := saved
      | .cards _ ids step =>
        if pendingStep != some step then
          for id in pendingIds do current := current.insert id
          pendingStep := some step
          pendingIds := #[]
        let hit : Hit := ⟨step, step + 1, traceIdx⟩
        for id in ids do
          if let some info := branchById[id]? then
            let seen? := if info.fromSave then loaded else some current
            if info.skippedOnly then
              scan := {scan with
                skippedOnlyCount := scan.skippedOnlyCount.insert id ((scan.skippedOnlyCount[id]?.getD 0) + 1)}
              if seen?.any (·.contains info.menuId) then
                unless scan.skippedOnlyError.contains id do
                  scan := {scan with
                    skippedOnlyError := scan.skippedOnlyError.insert id
                      s!"trace {traceIdx} step {step} visited referenced menu {info.menuId} before skippedOnly branch {id}"}
              else if seen?.isSome then
                let cur := scan.skippedOnlyCandidates[id]?.getD #[]
                scan := {scan with skippedOnlyCandidates := scan.skippedOnlyCandidates.insert id (pushBounded cur hit)}
            if let some seen := seen? then
              if !seen.contains info.menuId && activeCauses.contains info.menuId then
                let menuId := info.menuId
                scan := {scan with
                  skippedBranchCount := scan.skippedBranchCount.insert menuId
                    ((scan.skippedBranchCount[menuId]?.getD 0) + 1)}
                unless bypassChainSatisfied causes seen chainFuel menuId do
                  unless scan.skippedBranchError.contains menuId do
                    scan := {scan with
                      skippedBranchError := scan.skippedBranchError.insert menuId
                        s!"trace {traceIdx} step {step} reached {id} with {menuId} skipped without a declared bypass chain or avoided entrance"}
          if let some pairs := rejoinTargets[id]? then
            for (menuId, b) in pairs do
              if !current.contains menuId && current.contains b.nodeId &&
                  b.skipped.all (fun prev => !current.contains prev) then
                let key := (menuId, b.nodeId)
                let cur := scan.bypassCandidates[key]?.getD #[]
                scan := {scan with bypassCandidates := scan.bypassCandidates.insert key (pushBounded cur (id, hit))}
          if activeCauses.contains id then
            if let some cause := causes.causes[id]? then
              scan := {scan with
                menuVisitCount := scan.menuVisitCount.insert id ((scan.menuVisitCount[id]?.getD 0) + 1)}
              unless cause.entrances.any (fun e => current.contains e.ref.nodeId) do
                unless scan.menuVisitError.contains id do
                  scan := {scan with
                    menuVisitError := scan.menuVisitError.insert id
                      s!"trace {traceIdx} step {step} visited {id} without any declared entrance"}
              for e in cause.entrances do
                if current.contains e.ref.nodeId then
                  let key := (id, e.ref.nodeId)
                  let cur := scan.entranceCandidates[key]?.getD #[]
                  scan := {scan with entranceCandidates := scan.entranceCandidates.insert key (pushBounded cur hit)}
          if watched.contains id then pendingIds := pendingIds.push id
      | _ => pure ()
  return scan

private def collectBranches (c : Catalog) (book : Array Guide.Section) :
    Array BranchInfo × Std.HashMap String (Array Guide.Node) × Std.HashSet String := Id.run do
  let mut infos : Array BranchInfo := #[]
  let mut byMenu : Std.HashMap String (Array Guide.Node) := {}
  let mut used : Std.HashSet String := {}
  for ch in book do
    for n in ch.nodes do
      unless isSkipBadged n do continue
      match resolveSkipBranch c ch n with
      | .ok (_, menuId) =>
        used := used.insert menuId
        byMenu := byMenu.insert menuId ((byMenu[menuId]?.getD #[]).push n)
        infos := infos.push ⟨n, menuId, isCrossRun c n menuId, n.skippedOnly == some true⟩
      | .error _ => pure ()
  return (infos, byMenu, used)

namespace SkipFlow
open EventNecessity

/-- The remaining physical menus need a product of volatile registers
and the last scoped answer. The slice affects precision only. Keep the
arity of each alternative so a redundant entrance cannot silently vanish. -/
private def profile : List Cursor → Option (List Nat × List Nat)
  | [⟨416,481⟩] => some ([2,300],[1,1])
  | [⟨417,345⟩] => some ([203,204,201],[1])
  | [⟨417,782⟩] => some ([203,3],[3])
  | [⟨418,204⟩] => some ([404,130],[1,2,3])
  | [⟨2419,41⟩] => some ([209],[1])
  | [⟨6422,45⟩] => some ([208,410],[1])
  | [⟨2422,528⟩] => some ([214,410,11],[1])
  | [⟨423,482⟩] => some ([11,410,215],[2,1])
  | [⟨425,204⟩] => some ([838,839,208,410,214],[1])
  | [⟨6428,184⟩] | [⟨6428,1369⟩,⟨6428,1398⟩] => some ([17,18],[1])
  | _ => none

def required (targets : List CardSite) := (profile (targets.map (·.site.cursor))).isSome

private def valid (p : Program) (kind : Guide.SkipEntranceKind) (z : CardSite) :=
  z.excludedChoices.isEmpty && !z.fromSave && match kind,z.site.action with
    | .observed,none => z.prior.all (·.size == 1)
    | .picked,some (.choose i) => z.prior.isNone && match (p.fetch z.site.cursor).map Instr.op with
      | some (.menu _ opts) => decide (i < opts.size)
      | _ => false
    | _,_ => false

def certify (p : Program) (g : Solver.Graph) (c : Catalog) (targets : List CardSite)
    (cause : Guide.SkipCause) : Bool := Id.run do
  let some (keys,counts) := profile (targets.map (·.site.cursor)) | return false
  let some first := targets.head? | return false
  let groups := cause.entrances.toList.map fun e => sitesFor c e.ref.nodeId
  unless groups.map Array.size == counts &&
      (cause.entrances.toList.zip groups).all (fun (e,zs) => zs.all (valid p e.kind)) do return false
  let cards := groups.toArray.flatten
  let obs := cards.filter (·.site.action.isNone)
  let prior := obs.find? (·.prior.isSome)
  let d : Entrance.Spec := {
    observations := obs
    picks := (cards.filter (·.site.action.isSome)).map (·.site)
    prior := prior.bind fun z => z.prior.bind (·[0]?)
    skipped := prior.any (·.skipped)
    keys := 1089 :: keys
    scope := first.site.scope }
  return Entrance.certify p g targets d

private def graph (p : Program) (c : Catalog) (causes : Guide.SkipCauses) :=
  Solver.buildGraph p (causes.entries.flatMap fun (_,cause) =>
    cause.entrances.flatMap fun e => (sitesFor c e.ref.nodeId).map (·.site))

end SkipFlow

private def certifiedEntrance (p : Program) (g : Solver.Graph) (c : Catalog) (menuId : String)
    (cause : Guide.SkipCause) : Bool :=
  let targets := (sitesFor c menuId).toList
  if SkipCut.requiresArm targets then
    let groups := cause.entrances.toList.map fun e => (sitesFor c e.ref.nodeId).toList.map (·.site)
    let shape := match groups with
      | [sites] => !sites.isEmpty
      | [[x],[y]] => x.cursor == y.cursor && x.branch != y.branch
      | _ => false
    shape && cause.entrances.all (·.kind == .observed) && SkipCut.checkArms p groups.flatten targets
  else if SkipCut.required targets then
    match cause.entrances.toList with
    | [e] => e.kind == .picked && SkipCut.checkSites p (sitesFor c e.ref.nodeId).toList targets
    | _ => false
  else SkipFlow.certify p g c targets cause

def skipCausesFindings (p : Program) (c : Catalog) (book chapters : Array Guide.Section)
    (causes : Guide.SkipCauses) (db : Corpus) (localOnly : Bool := false) : Array Finding := Id.run do
  let (allInfos, byMenu, allUsed) := collectBranches c book
  let mut rows : Array Finding := #[]
  let mut chapterUsed : Std.HashSet String := {}
  let mut skippedOnlyNodes : Array (Guide.Node × String) := #[]
  let mut branchById : Std.HashMap String BranchInfo := {}
  for info in allInfos do
    branchById := branchById.insert info.node.id info
  for ch in chapters do
    for n in ch.nodes do
      unless isSkipBadged n do continue
      match resolveSkipBranch c ch n with
      | .error msg =>
        let kind := if n.skippedOnly == some true then "skippedOnly" else "skipCause"
        rows := rows.push (finding kind n.id "ERROR" msg none)
      | .ok (_, menuId) =>
        chapterUsed := chapterUsed.insert menuId
        if !causes.causes.contains menuId then
          let kind := if n.skippedOnly == some true then "skippedOnly" else "skipCause"
          rows := rows.push (finding kind n.id "ERROR" s!"missing skip cause for menu {menuId}" none)
        else if n.skippedOnly == some true then
          skippedOnlyNodes := skippedOnlyNodes.push (n, menuId)
  let scopedEntries := causes.entries.filter fun (menuId, _) =>
    !localOnly || chapterUsed.contains menuId
  let activeCauses := Std.HashSet.ofList (scopedEntries.toList.map (·.1))
  let mut rejoinTargets : Std.HashMap String (Array (String × Guide.SkipBypass)) := {}
  for (menuId, cause) in scopedEntries do
    if let some menuSection := c.sectionsByNode[menuId]? then
      if let some menuCh := c.chapters[menuSection]? then
        for b in cause.bypasses do
          for rid in bypassRejoinNodes c menuCh menuId b.nodeId do
            rejoinTargets := rejoinTargets.insert rid ((rejoinTargets[rid]?.getD #[]).push (menuId, b))
  let scan := scanSkipCorpus causes branchById rejoinTargets activeCauses db
  let graph := SkipFlow.graph p c causes
  let layoutOK := SkipBypass.layout p graph
  let progress := AutoDag.live p && AutoDag.check p AutoDag.certificate
  -- Emit findings for skippedOnly nodes
  for (n, menuId) in skippedOnlyNodes do
    if let some err := scan.skippedOnlyError[n.id]? then
      rows := rows.push (finding "skippedOnly" n.id "ERROR" err none)
    else if refuteSkippedOnly p c n then
      rows := rows.push (finding "skippedOnly" n.id "ERROR"
        "no reachable state can satisfy a mapped skipped-only guard" none)
    else if !layoutOK || isCrossRun c n menuId || !SkipCauseSufficiency.certify p graph c causes menuId #[n] true false then
      rows := rows.push (finding "skippedOnly" n.id "ERROR"
        "cannot exclude a prior menu visit on all VM paths to this branch" none)
    else
      let cands := scan.skippedOnlyCandidates[n.id]?.getD #[]
      let witness? := cands.find? fun hit =>
        (extract db p hit).toOption.any (checkSkippedOnlyWitness p c n menuId)
      match witness? with
      | some hit =>
        let count := scan.skippedOnlyCount[n.id]?.getD 0
        rows := rows.push (finding "skippedOnly" n.id "PASS"
          s!"replayed skipped-only branch without visiting {menuId} and checked {count} executions" (some hit.stop))
      | none =>
        rows := rows.push (finding "skippedOnly" n.id "EVIDENCE_GAP"
          s!"no checked skipped-only witness without visiting {menuId}" none)
  -- Emit findings for skip causes
  for (menuId, cause) in scopedEntries do
    let ns := byMenu[menuId]?.getD #[]
    match validateSkipCause c causes allUsed localOnly menuId cause with
    | .error msg =>
      rows := rows.push (finding "skipCause" menuId "ERROR" msg none)
    | .ok () =>
      if let some err := scan.menuVisitError[menuId]? then
        rows := rows.push (finding "skipCause" menuId "ERROR" err none)
      else if let some err := scan.skippedBranchError[menuId]? then
        rows := rows.push (finding "skipCause" menuId "ERROR" err none)
      else if !certifiedEntrance p graph c menuId cause then
        rows := rows.push (finding "skipCause" menuId "ERROR"
          "cannot certify that every VM path to this menu requires a declared entrance observation" none)
      else if !layoutOK || !SkipCauseSufficiency.certify p graph c causes menuId (ns.filter fun n => !isCrossRun c n menuId)
          false (ns.any fun n => isCrossRun c n menuId) then
        rows := rows.push (finding "skipCause" menuId "ERROR"
          "cannot certify bypass separation, entrance sufficiency and skipped-branch coverage on all VM paths" none)
      else if !cause.bypasses.isEmpty && !progress then
        rows := rows.push (finding "skipCause" menuId "ERROR"
          "cannot certify VM input availability and automatic progress" none)
      else if let some b := cause.bypasses.find? fun b =>
          !(c.sectionsByNode[menuId]?.bind (c.chapters[·]?)).any fun ch =>
            SkipBypass.Rejoin.certify p graph c causes menuId b.nodeId
              (bypassRejoinNodes c ch menuId b.nodeId) then
        rows := rows.push (finding "skipCause" menuId "ERROR"
          s!"cannot certify forced rejoin or title exit after {b.nodeId}" none)
      else
        let mut totalSteps := 0
        let mut gap : Option String := none
        for e in cause.entrances do
          if gap.isSome then break
          let cands := scan.entranceCandidates[(menuId, e.ref.nodeId)]?.getD #[]
          match cands.find? fun hit =>
              (extract db p hit).toOption.any (checkSkipEntranceWitness p c menuId e) with
          | some hit => totalSteps := totalSteps + hit.stop
          | none => gap := some s!"no checked entrance witness for {e.ref.nodeId}"
        for b in cause.bypasses do
          if gap.isSome then break
          let cands := scan.bypassCandidates[(menuId, b.nodeId)]?.getD #[]
          match cands.find? fun (rejoinId, hit) =>
              (extract db p hit).toOption.any (checkSkipBypassWitness p c menuId b rejoinId) with
          | some (_, hit) => totalSteps := totalSteps + hit.stop
          | none => gap := some s!"no checked bypass witness for {b.nodeId}"
        match gap with
        | some msg =>
          rows := rows.push (finding "skipCause" menuId "EVIDENCE_GAP" msg none)
        | none =>
          let visits := scan.menuVisitCount[menuId]?.getD 0
          let skippedHits := scan.skippedBranchCount[menuId]?.getD 0
          rows := rows.push (finding "skipCause" menuId "PASS"
            s!"replayed {cause.entrances.size} entrance(s) and {cause.bypasses.size} bypass(es), checked {visits} menu visits and {skippedHits} skipped executions"
            (some totalSteps))
  return rows

/-- Hand-built observation fixtures have no tape index. Real corpora merge
the trace numbers in file order, so pruning cannot change the first hit. -/
private def candidateTraces (db : Corpus) (id : String) : Array Nat :=
  if db.cardTraces.isEmpty then Array.range db.observations.size
  else db.cardTraces[id]?.getD #[]

private def skippedOnlyHitsInObs (nodeId menuId : String) (fromSave : Bool) (db : Corpus) : Array Hit := Id.run do
  let mut out : Array Hit := #[]
  for traceIdx in candidateTraces db nodeId do
    let mut current := false
    let mut saved : Option Bool := none
    let mut loaded : Option Bool := none
    let mut pending : Option Nat := none
    for ev in db.observations[traceIdx]! do
      match ev with
      | .enter _ =>
        current := false
        loaded := none
        pending := none
      | .transfer save =>
        current := current || pending.isSome
        pending := none
        if save then saved := some current else loaded := saved
      | .cards _ ids step =>
        if pending.any (· != step) then current := true
        for id in ids do
          if id == nodeId && (if fromSave then loaded == some false else !current) then
            out := out.push ⟨step, step + 1, traceIdx⟩
            if out.size == witnessLimit then return out
          if id == menuId then pending := some step
      | _ => pure ()
  return out

/-- The first matching step is enough for a presence test. Several card
groups can describe one VM instruction, and none precedes another. -/
private def entranceHitsInObs (menuId entranceId : String) (db : Corpus) : Array Hit := Id.run do
  let menus := candidateTraces db menuId
  let entrances := candidateTraces db entranceId
  let traces := if menus.size ≤ entrances.size then menus else entrances
  let mut out : Array Hit := #[]
  for traceIdx in traces do
    let mut entered : Option Nat := none
    for ev in db.observations[traceIdx]! do
      match ev with
      | .enter _ => entered := none
      | .cards _ ids step =>
        for id in ids do
          if id == menuId && entered.any (· < step) then
            out := out.push ⟨step, step + 1, traceIdx⟩
            if out.size == witnessLimit then return out
          if entered.isNone && id == entranceId then entered := some step
      | _ => pure ()
  return out

private def bypassHitsInObs (menuId : String) (bypass : Guide.SkipBypass)
    (rejoinIds : Array String) (db : Corpus) : Array (String × Hit) := Id.run do
  let rejoinSet := Std.HashSet.ofList rejoinIds.toList
  let mut out : Array (String × Hit) := #[]
  for traceIdx in candidateTraces db bypass.nodeId do
    let mut taken : Option Nat := none
    let mut blocked : Option Nat := none
    for ev in db.observations[traceIdx]! do
      match ev with
      | .enter _ =>
        taken := none
        blocked := none
      | .cards _ ids step =>
        if blocked.any (· < step) then continue
        for id in ids do
          if taken.any (· < step) && rejoinSet.contains id then
            out := out.push (id, ⟨step, step + 1, traceIdx⟩)
            if out.size == witnessLimit then return out
          if taken.isNone && id == bypass.nodeId then taken := some step
          if id == menuId || bypass.skipped == some id then blocked := some step
      | _ => pure ()
  return out

def skipCausesTasks (p : Program) (c : Catalog) (book : Array Guide.Section)
    (causes : Guide.SkipCauses) (scope : VerifyOptions) : Array Task := Id.run do
  unless scope.includes .history do return #[]
  let mut work : Array Task := #[]
  let mut activeMenus : Std.HashSet String := {}
  for ch in book do
    unless scope.sectionMatches ch.sectionId do continue
    for n in ch.nodes do
      unless isSkipBadged n do continue
      match resolveSkipBranch c ch n with
      | .ok (_, menuId) =>
        activeMenus := activeMenus.insert menuId
        if n.skippedOnly == some true && causes.causes.contains menuId then
          if refuteSkippedOnly p c n then continue
          let check := checkSkippedOnlyWitness p c n menuId
          let fromSave := isCrossRun c n menuId
          work := work.push {
            key := ("skippedOnlyWitness", n.id)
            reportKey := ("skippedOnly", n.id)
            plans := (sitesFor c n.id).toList.map fun g => [g.site]
            covered := fun db => (skippedOnlyHitsInObs n.id menuId fromSave db).any fun hit =>
              (extract db p hit).toOption.any check
            accepts := check
            historySites := Std.HashSet.ofList ((sitesFor c menuId).toList.map (·.site.cursor))
            indexed := some fun db => skippedOnlyHitsInObs n.id menuId fromSave db
            titleStateOnly := !fromSave }
      | .error _ => pure ()
  let scopedEntries := causes.entries.filter fun (menuId, _) =>
    scope.sectionId.isNone || activeMenus.contains menuId
  let graph := SkipFlow.graph p c causes
  for (menuId, cause) in scopedEntries do
    -- A failed cut already produces a static ERROR for this row. Replay
    -- could supply a positive example but cannot discharge that obligation.
    unless certifiedEntrance p graph c menuId cause do continue
    let menuSites := sitesFor c menuId
    for e in cause.entrances do
      let check := checkSkipEntranceWitness p c menuId e
      let entSites := sitesFor c e.ref.nodeId
      work := work.push {
        key := ("skipEntranceWitness", s!"{menuId}/{e.ref.nodeId}")
        reportKey := ("skipCause", menuId)
        plans := entSites.toList.flatMap fun eo => menuSites.toList.map fun mo => [eo.site, mo.site]
        covered := fun db => (entranceHitsInObs menuId e.ref.nodeId db).any fun hit =>
          (extract db p hit).toOption.any check
        accepts := check
        historySites := Std.HashSet.ofList (entSites.toList.map (·.site.cursor))
        indexed := some fun db => entranceHitsInObs menuId e.ref.nodeId db
        titleStateOnly := true }
    if let some menuSection := c.sectionsByNode[menuId]? then
      if let some menuCh := c.chapters[menuSection]? then
        for b in cause.bypasses do
          let rejoins := bypassRejoinNodes c menuCh menuId b.nodeId
          if rejoins.isEmpty then continue
          let check := fun cert => rejoins.any fun rid => checkSkipBypassWitness p c menuId b rid cert
          let bypSites := sitesFor c b.nodeId
          let plans := bypSites.toList.flatMap fun bo =>
            rejoins.toList.flatMap fun rid =>
              (sitesFor c rid).toList.map fun go => [bo.site, go.site]
          let histCursors :=
            (menuSites.toList.map (·.site.cursor)) ++
            (bypSites.toList.map (·.site.cursor)) ++
            (b.skipped.map (fun prev => (sitesFor c prev).toList.map (·.site.cursor))).getD []
          work := work.push {
            key := ("skipBypassWitness", s!"{menuId}/{b.nodeId}")
            reportKey := ("skipCause", menuId)
            plans := plans
            covered := fun db => (bypassHitsInObs menuId b rejoins db).any fun (rid, hit) =>
              (extract db p hit).toOption.any (checkSkipBypassWitness p c menuId b rid)
            accepts := check
            historySites := Std.HashSet.ofList histCursors
            indexed := some fun db => (bypassHitsInObs menuId b rejoins db).map (·.2)
            titleStateOnly := true }
  return work

end Clannad.Verify
