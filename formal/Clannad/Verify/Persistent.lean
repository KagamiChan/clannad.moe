import Clannad.PersistentGrant
import Clannad.Verify.Graph
import Clannad.Verify.Task

namespace Clannad.Verify
open Solver Lean

/-- Check a changing write jointly with its guide card, including the scoped
card on the far side of a declared first-clear award. -/
def persistentEvidence (p : Program) (c : Catalog) (db : Corpus) (claim : PersistentClaim) :
    R Evidence := do
  if claim.bindings.isEmpty then throw "missing guide mapping for this persistent outcome"
  let mut mappedTried := 0
  let mut lastError : Option String := none
  if let some (id,hit) := db.mappedWrites[claim.change.cursor]? then
    mappedTried := mappedTried + 1
    match extract db p hit with
    | .error err => lastError := some err
    | .ok cert =>
      if claim.bindings.any (fun b => b.span == 1 && b.card == id && checkPersistent p c b cert) then
        return ⟨hit.stop⟩
      lastError := some "mapped persistent write rejected by the guide-card checker"
  -- A changing write supplies a candidate trace for either ordering of the
  -- write and its card. Replay that candidate before scanning other runs.
  let writeBindings := claim.bindings.filter (·.write.isSome)
  let checkRun := fun (trace : Trace) => Id.run do
    let total := trace.moves.foldl (fun n (_,k) => n+k) 0
    let moves := trace.slice 0 total
    for b in writeBindings do
      let some (cut,actions,target) := completionCut p c b b.goals trace.names moves | continue
      if checkPersistent p c b ⟨trace.names,[],actions,target⟩ then return some cut
    return none
  if !writeBindings.isEmpty then
    let some first := db.writes[claim.change.cursor]?
      | throw s!"no checked change to the persistent register ({claim.bindings.size} mapped bindings)"
    if let some trace := db.traces[first.trace]? then
      if let some cut := checkRun trace then return ⟨cut⟩
    for i in [:db.traces.size] do
      if first.trace == i then continue
      if let some cut := checkRun db.traces[i]! then return ⟨cut⟩
  let mut siteCandidates := 0
  for b in claim.bindings do
    for (path,_hit) in db.atSiteHits b.site.cursor do
      siteCandidates := siteCandidates + 1
      unless b.site.matches path.state .advance do continue
      let some next := path.step p .advance | continue
      let history := expand path.moves
      if checkPersistent p c b ⟨path.state.names,history,[.advance],next.state⟩ then
        return ⟨history.length+1⟩
  let summary := s!"{claim.bindings.size} mapped bindings, {mappedTried} mapped writes checked, {siteCandidates} site candidates seen"
  if !db.writes.contains claim.change.cursor then
    throw (appendLastError s!"no checked change to the persistent register ({summary})" lastError)
  throw (appendLastError s!"persistent register changed without a checked matching guide card ({summary})"
    lastError)

/-- A section may omit an entire award, but never just one of its writes.
Check the global no-regrant invariant once for the whole inventory. -/
private def invalidAwards (p : Program) (c : Catalog) (claims : Array PersistentClaim) :
    Std.HashSet Cursor := Id.run do
  let mut invalid := {}
  let vm := GlobalInvariants.checkLightOrbs p
  for block in Planner.lightBlocks do
    let first := PersistentAward.grant block
    let last := PersistentAward.counter block
    match claims.find? (·.change.cursor == first), claims.find? (·.change.cursor == last) with
    | none, none => continue
    | some a, some d =>
      if vm && PersistentAward.check p c block a d then continue
    | _, _ => pure ()
    invalid := (invalid.insert first).insert last
  for (w,i) in PersistentGrant.standalone do
    let some claim := claims.find? (·.change.cursor == w) | continue
    unless PersistentGrant.check p c claim w i do invalid := invalid.insert w
  return invalid

/-- Persistent outcome tasks: one search per claim whose sparse bindings are known. -/
def persistentTasks (p : Program) (c : Catalog) (_book : Array Guide.Section)
    (outcomes : Array PersistentClaim) (scope : VerifyOptions) : Array Task := Id.run do
  if !scope.includes .persistent then return #[]
  let invalid := invalidAwards p c outcomes
  let mut work := #[]
  for claim in outcomes do
    if claim.bindings.isEmpty || invalid.contains claim.change.cursor then continue
    let histories := claim.bindings.toList.flatMap fun b =>
      (nodeHistorySites c (c.nodes[b.card]!)).toList
    let fastCheck := claim.bindings.all fun b => b.write.isSome || b.span == 1
    let acceptsFrom : Option (NameMode → EdgeStart → List Action → State → Bool) :=
      if fastCheck then
        some fun names start actions target =>
          validProfile p names && claim.bindings.any fun b =>
            if b.write.isSome then
              checkOrderedRunFrom p c b b.goals start.state start.choices actions target
            else
              actions.getLast? == some .advance &&
                (withHistory p start.state start.choices actions.dropLast).any fun (s,m) =>
                  checkPersistentSpan p c b s m 0 target
      else none
    work := work.push {
      key := ("persistentOutcome",claim.key)
      plans := claim.bindings.toList.map fun b => b.goals.map (·.observation)
      covered := fun db => (persistentEvidence p c db claim).isOk
      accepts := fun cert => claim.bindings.any (fun b => checkPersistent p c b cert)
      acceptsFrom := acceptsFrom
      extend := true
      historySites := Std.HashSet.ofList histories
      indexed := some fun db =>
        let mapped := (db.mappedWrites[claim.change.cursor]?.map (·.2)).toArray
        claim.bindings.foldl (fun hits b =>
          (db.pool[b.site.cursor]?.getD #[]).foldl (fun acc point => acc.push point.hit) hits) mapped
      titleStateOnly := claim.bindings.all (fun b => !(sitesFor c b.card).any (·.fromSave)) }
  return work

def persistentFindings (p : Program) (c : Catalog) (outcomes : Array PersistentClaim) (corpus : Corpus)
    (proved : Proved) : Array Finding :=
  let invalid := invalidAwards p c outcomes
  -- A removed write disappears from storyWrites. Check the VM itself here,
  -- since a scoped report may legitimately omit a claim from another section.
  let removed := PersistentGrant.standalone.filterMap fun (w,i) =>
    if (p.findScene? w.scene).isSome && !outcomes.any (·.change.cursor == w) &&
        (p.fetch w).map Instr.op != some (.set ⟨.g,i⟩ (.lit 1)) then
      some (finding "persistentOutcome" s!"{w.scene}/{w.pc}/G{i}" "ERROR"
        "missing persistent grant in candidate bytecode" none)
    else none
  removed ++ outcomes.map fun claim =>
    if invalid.contains claim.change.cursor then
      finding "persistentOutcome" claim.key "ERROR"
        (if PersistentGrant.standalone.any (·.1 == claim.change.cursor) then
          "persistent grant, scope or ordered card path disagrees with the VM"
        else "first-clear flag and signed light change must share one unconditional, non-repeatable award") none
    else
      let evidence : R Evidence := match proved[("persistentOutcome",claim.key)]? with
        | some hit => .ok ⟨hit.stop⟩
        | none => persistentEvidence p c corpus claim
      result "persistentOutcome" claim.key (evidence.map (·.steps))
        "replayed the changing register and its mapped guide card"

end Clannad.Verify
