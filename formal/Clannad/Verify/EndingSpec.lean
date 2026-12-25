import Clannad.Verify.Formula

namespace Clannad.Verify

private def observedCard (events : FormulaEvents) (nodeId : String) : Bool :=
  events.current.observed.contains nodeId || events.loaded.observed.contains nodeId

private def pickedCard (events : FormulaEvents) (nodeId : String) : Bool :=
  events.current.picked.contains nodeId || events.loaded.picked.contains nodeId

def evalEndingSpec (events : FormulaEvents) (spec : Guide.EndingSpec) : Bool :=
  spec.requires.all (evalFormula events) &&
  spec.replayBranch.all fun rb =>
    if events.entryRegs.read ⟨.g, rb.clearFlag⟩ == 0 then
      rb.firstClear.requires.all (evalFormula events) &&
      rb.firstClear.outcomeRef.all fun r => observedCard events r.nodeId
    else
      evalFormula events rb.replay.requires

/-- Independently replay the strict prefix before an ending card fires, tracking
both current/loaded observations and persistent `g`-bank state at playthrough entry
(`entryRegs`) and at the card (`regs`). -/
def endingSpecHistory (p : Program) (c : Catalog) (spec : Guide.EndingSpec)
    (names : NameMode) (actions : List Action) (atState : State) (atAction : Action)
    (atChoices : Choices) (cardOrder : Nat) : Option FormulaEvents := do
  let cards := (endingSpecRefs spec).flatMap fun (r, _) => (sitesFor c r.nodeId).toList
  let mut events : FormulaEvents := {}
  let mut mem : Choices := {}
  let mut s : State := { names }
  for a in actions do
    if a matches .enter _ then events := events.onEnter (s.regs.filter (·.1.bank == .g))
    for card in cards do
      if card.matches s a mem then events := events.record card
    if a == .advance then
      if let some pos := s.cursor then
        if schoolTransfer p pos true then events := events.transfer true
        if schoolTransfer p pos false then events := events.transfer false
    mem := recordChoice p mem s a
    s ← transition p s a
  for card in cards do
    if card.site.order < cardOrder && card.matches atState atAction atChoices then
      events := events.record card
  return { events with regs := s.regs.filter (·.1.bank == .g) }

def checkEndingSpecWitness (p : Program) (c : Catalog) (n : Guide.Node)
    (cert : Certificate) : Bool :=
  validProfile p cert.names && n.endingMeta.any fun meta =>
    (withHistory p { names := cert.names } {} cert.history).any fun (s, m) =>
      match cert.actions with
      | [act] =>
        transition p s act == some cert.target &&
        (sitesFor c n.id).any fun g =>
          g.matches s act m &&
          (endingSpecHistory p c meta.endingSpec cert.names cert.history s act m g.site.order).any fun events =>
            evalEndingSpec events meta.endingSpec
      | _ => false

def checkEndingReplayWitness (p : Program) (c : Catalog) (n : Guide.Node) (isReplay : Bool)
    (cert : Certificate) : Bool :=
  validProfile p cert.names && n.endingMeta.any fun meta =>
    meta.endingSpec.replayBranch.any fun rb =>
      (withHistory p { names := cert.names } {} cert.history).any fun (s, m) =>
        match cert.actions with
        | [act] =>
          transition p s act == some cert.target &&
          (sitesFor c n.id).any fun g =>
            g.matches s act m &&
            (endingSpecHistory p c meta.endingSpec cert.names cert.history s act m g.site.order).any fun events =>
              (events.entryRegs.read ⟨.g, rb.clearFlag⟩ != 0) == isReplay &&
              evalEndingSpec events meta.endingSpec
        | _ => false

private theorem anySome {α : Type} {o : Option α} {q : α → Bool} :
    o.any q = true ↔ ∃ x, o = some x ∧ q x = true := by
  cases o <;> simp

theorem checkEndingSpecWitness_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {cert : Certificate} (h : checkEndingSpecWitness p c n cert = true) :
    validProfile p cert.names = true ∧ ∃ meta s m act g events,
      n.endingMeta = some meta ∧
      withHistory p { names := cert.names } {} cert.history = some (s, m) ∧
      Reachable p { names := cert.names } s ∧
      cert.actions = [act] ∧ transition p s act = some cert.target ∧
      g ∈ sitesFor c n.id ∧ g.matches s act m = true ∧
      endingSpecHistory p c meta.endingSpec cert.names cert.history s act m g.site.order = some events ∧
      evalEndingSpec events meta.endingSpec = true := by
  simp only [checkEndingSpecWitness, Bool.and_eq_true, anySome] at h
  obtain ⟨profile, meta, hmeta, ⟨s, m⟩, hist, hmatch⟩ := h
  cases hacts : cert.actions with
  | nil => simp [hacts] at hmatch
  | cons act tail =>
    cases tail with
    | cons _ _ => simp [hacts] at hmatch
    | nil =>
      simp only [hacts, Bool.and_eq_true, beq_iff_eq, Array.any_eq_true, anySome] at hmatch
      obtain ⟨step, i, hi, guard, events, recorded, ok⟩ := hmatch
      exact ⟨profile, meta, s, m, act, (sitesFor c n.id)[i], events, hmeta, hist,
        recorded_reachable (withHistory_sound hist), rfl, step,
        Array.getElem_mem hi, guard, recorded, ok⟩

theorem checkEndingReplayWitness_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {isReplay : Bool} {cert : Certificate} (h : checkEndingReplayWitness p c n isReplay cert = true) :
    validProfile p cert.names = true ∧ ∃ meta rb s m act g events,
      n.endingMeta = some meta ∧
      meta.endingSpec.replayBranch = some rb ∧
      withHistory p { names := cert.names } {} cert.history = some (s, m) ∧
      Reachable p { names := cert.names } s ∧
      cert.actions = [act] ∧ transition p s act = some cert.target ∧
      g ∈ sitesFor c n.id ∧ g.matches s act m = true ∧
      endingSpecHistory p c meta.endingSpec cert.names cert.history s act m g.site.order = some events ∧
      (events.entryRegs.read ⟨.g, rb.clearFlag⟩ != 0) = isReplay ∧
      evalEndingSpec events meta.endingSpec = true := by
  simp only [checkEndingReplayWitness, Bool.and_eq_true, anySome] at h
  obtain ⟨profile, meta, hmeta, rb, hrb, ⟨s, m⟩, hist, hmatch⟩ := h
  cases hacts : cert.actions with
  | nil => simp [hacts] at hmatch
  | cons act tail =>
    cases tail with
    | cons _ _ => simp [hacts] at hmatch
    | nil =>
      simp only [hacts, Bool.and_eq_true, beq_iff_eq, Array.any_eq_true, anySome] at hmatch
      obtain ⟨step, i, hi, guard, events, recorded, replayMatch, ok⟩ := hmatch
      exact ⟨profile, meta, rb, s, m, act, (sitesFor c n.id)[i], events, hmeta, hrb, hist,
        recorded_reachable (withHistory_sound hist), rfl, step,
        Array.getElem_mem hi, guard, recorded, replayMatch, ok⟩

private def checkEndingOrbAward (c : Catalog) (ch : Guide.Section) (n : Guide.Node)
    (award : Guide.EndingOrbAward) (hits : Array FormulaHit) : R Unit := do
  match award with
  | .firstClear cardRef flag =>
    checkRefSection c cardRef
    unless cardRef.sectionId == ch.sectionId do
      throw s!"firstClear orbAward card {cardRef.nodeId} must belong to section {ch.sectionId}"
    unless (ch.clearAwards.getD #[]).any (fun a => a.cardId == cardRef.nodeId && a.flag == flag) do
      throw s!"firstClear orbAward ({cardRef.nodeId}, flag {flag}) missing from {ch.sectionId}.clearAwards"
  | .deferred routeId cardRef flag =>
    checkRefSection c cardRef
    let some targetCh := c.chapters[cardRef.sectionId]?
      | throw s!"unknown deferred orbAward section {cardRef.sectionId}"
    unless targetCh.route == routeId do
      throw s!"deferred orbAward route {routeId} does not match {cardRef.sectionId} route {targetCh.route}"
    unless (targetCh.clearAwards.getD #[]).any (fun a => a.cardId == cardRef.nodeId && a.flag == flag) do
      throw s!"deferred orbAward ({cardRef.nodeId}, flag {flag}) missing from {cardRef.sectionId}.clearAwards"
  | .optional cardRef flag =>
    checkRefSection c cardRef
    unless cardRef.sectionId == ch.sectionId do
      throw s!"optional orbAward card {cardRef.nodeId} must belong to section {ch.sectionId}"
    unless (ch.clearAwards.getD #[]).any (fun a => a.cardId == cardRef.nodeId && a.flag == flag) do
      throw s!"optional orbAward ({cardRef.nodeId}, flag {flag}) missing from {ch.sectionId}.clearAwards"
    unless hits.any (fun h => h.events.regs.read ⟨.g, flag⟩ == 0) do
      throw s!"optional orbAward flag {flag} never observed unset at {n.id}"
  | .spend flag minOrbs =>
    unless minOrbs > 0 do
      throw s!"spend orbAward must require at least 1 orb"
    unless (ch.clearAwards.getD #[]).any (fun a => a.cardId == n.id && a.flag == flag) do
      throw s!"spend orbAward ({n.id}, flag {flag}) missing from {ch.sectionId}.clearAwards"
    unless (ch.lightOutcomes.getD #[]).any (fun o => o.cardId == n.id) do
      throw s!"spend orbAward {n.id} missing from {ch.sectionId}.lightOutcomes"
  | .noneOnReplay routeId flag =>
    unless ch.route == routeId do
      throw s!"noneOnReplay orbAward route {routeId} does not match {ch.sectionId} route {ch.route}"
    unless (ch.clearAwards.getD #[]).any (fun a => a.flag == flag && a.cardId != n.id) do
      throw s!"noneOnReplay orbAward flag {flag} missing from {ch.sectionId}.clearAwards"
    if (ch.clearAwards.getD #[]).any (fun a => a.cardId == n.id) then
      throw s!"noneOnReplay ending {n.id} unexpectedly appears in {ch.sectionId}.clearAwards"
    unless hits.any (fun h => h.events.entryRegs.read ⟨.g, flag⟩ != 0) do
      throw s!"noneOnReplay ending {n.id} has no replay occurrence with flag {flag} set at entry"
    if let some bad := hits.find? (fun h => h.events.regs.read ⟨.g, flag⟩ == 0) then
      throw s!"noneOnReplay ending {n.id} reached with flag {flag} unset at trace {bad.hit.trace} step {bad.hit.start}"

private def witnessedSpec (p : Program) (c : Catalog) (n : Guide.Node)
    (db : Corpus) (hits : Array FormulaHit) : Option Hit := do
  let row ← hits.find? fun row =>
    (extract db p row.hit).toOption.any (checkEndingSpecWitness p c n)
  return row.hit

private def witnessedReplay (p : Program) (c : Catalog) (n : Guide.Node) (isReplay : Bool)
    (db : Corpus) (hits : Array FormulaHit) : Option Hit := do
  let row ← hits.find? fun row =>
    (extract db p row.hit).toOption.any (checkEndingReplayWitness p c n isReplay)
  return row.hit

def endingSpecTasks (p : Program) (c : Catalog) (n : Guide.Node) : Array Task := Id.run do
  let some meta := n.endingMeta | return #[]
  let spec := meta.endingSpec
  let sites := (endingSpecRefs spec).flatMap fun (r, _) => (sitesFor c r.nodeId).toList.map (·.site.cursor)
  let basePlans := (sitesFor c n.id).toList.map fun g => [g.site]
  match spec.replayBranch with
  | none =>
    return #[{
      key := ("endingSpec", n.id)
      reportKey := ("endingSpec", n.id)
      plans := basePlans
      covered := fun db => (witnessedSpec p c n db (db.formulaHits[n.id]?.getD #[])).isSome
      accepts := checkEndingSpecWitness p c n
      historySites := Std.HashSet.ofList sites
      indexed := some fun db => (db.formulaHits[n.id]?.getD #[]).map (·.hit)
      titleStateOnly := true }]
  | some _ =>
    return #[false, true].map fun isReplay => {
      key := ("endingSpecReplay", s!"{n.id}/{isReplay}")
      reportKey := ("endingSpec", n.id)
      plans := basePlans
      covered := fun db => (witnessedReplay p c n isReplay db (db.formulaHits[n.id]?.getD #[])).isSome
      accepts := checkEndingReplayWitness p c n isReplay
      historySites := Std.HashSet.ofList sites
      indexed := some fun db => (db.formulaHits[n.id]?.getD #[]).map (·.hit)
      titleStateOnly := true }

private def relevantEndingHits (c : Catalog) (ch : Guide.Section) (n : Guide.Node)
    (hits : Array FormulaHit) : Array FormulaHit :=
  if (sitesFor c n.id).any (·.site.cursor.scene == 444) then
    let parents := (ch.edges.filter (·.to == n.id)).map (·.fromId)
      |>.filter fun id => !(sitesFor c id).isEmpty
    if parents.isEmpty then hits
    else hits.filter fun h => parents.any (observedCard h.events)
  else hits

def endingSpecFindings (p : Program) (c : Catalog) (ch : Guide.Section) (n : Guide.Node)
    (db : Corpus) : Array Finding := Id.run do
  let some meta := n.endingMeta | return #[]
  let spec := meta.endingSpec
  let row := finding "endingSpec" n.id
  for (r, pick) in endingSpecRefs spec do
    if let .error why := checkRefSection c r then return #[row "ERROR" why none]
    unless (sitesFor c r.nodeId).any (fun g => !pick || (g.site.action matches some (.choose _))) do
      return #[row "ERROR" s!"no matching event for {r.nodeId}" none]
  let hits := relevantEndingHits c ch n (db.formulaHits[n.id]?.getD #[])
  if hits.isEmpty then
    return #[row "EVIDENCE_GAP" s!"no checked occurrence reaching {n.id}" none]
  if let some bad := hits.find? (fun h => !evalEndingSpec h.events spec) then
    let line := (p.fetch bad.cursor).map (·.line) |>.getD 0
    return #[row "ERROR" s!"trace {bad.hit.trace} step {bad.hit.start} seen{bad.cursor.scene}:{line} violated endingSpec" (some bad.hit.stop)]
  if let some award := spec.orbAward then
    if let .error why := checkEndingOrbAward c ch n award hits then
      return #[row "ERROR" why none]
  match spec.replayBranch with
  | none =>
    let some hit := witnessedSpec p c n db hits
      | return #[row "EVIDENCE_GAP" s!"no checked witness for {n.id}" none]
    return #[row "PASS" s!"replayed witness and checked {hits.size} occurrence(s)" (some hit.stop)]
  | some rb =>
    if let .error why := checkRefSection c rb.clearEndingRef then
      return #[row "ERROR" why none]
    let mut steps := 0
    for isReplay in [false, true] do
      let some hit := witnessedReplay p c n isReplay db hits
        | return #[row "EVIDENCE_GAP" s!"no checked replay={isReplay} witness for {n.id}" none]
      steps := steps + hit.stop
    if let some alt := rb.replay.alternate then
      if let .error why := checkRefSection c alt.choiceRef then return #[row "ERROR" why none]
      if let .error why := checkRefSection c alt.endingRef then return #[row "ERROR" why none]
      let altHits := db.formulaHits[alt.endingRef.nodeId]?.getD #[]
      unless altHits.any (fun h =>
          h.events.entryRegs.read ⟨.g, rb.clearFlag⟩ != 0 && pickedCard h.events alt.choiceRef.nodeId) do
        return #[row "EVIDENCE_GAP" s!"no checked replay alternate witness reaching {alt.endingRef.nodeId} via {alt.choiceRef.nodeId}" none]
    return #[row "PASS" s!"replayed first-clear and replay witnesses and checked {hits.size} occurrence(s)" (some steps)]

end Clannad.Verify
