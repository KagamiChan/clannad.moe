import Clannad.Verify.Task

namespace Clannad.Verify

def evalFormula (events : FormulaEvents) : Guide.ConditionFormula → Bool
  | .picked r => events.picked.contains r.nodeId
  | .observed r => events.observed.contains r.nodeId
  | .not e => !evalFormula events e
  | .all xs => xs.attach.all fun x =>
    have := Array.sizeOf_lt_of_mem x.property
    evalFormula events x.val
  | .any xs => xs.attach.any fun x =>
    have := Array.sizeOf_lt_of_mem x.property
    evalFormula events x.val

private def children (c : Catalog) (n : Guide.Node) : Array String := Id.run do
  let some sectionId := c.sectionsByNode[n.id]? | return #[]
  let some ch := c.chapters[sectionId]? | return #[]
  return (ch.edges.filter (·.fromId == n.id)).map (·.to)

def formulaGuards (c : Catalog) (n : Guide.Node) (expected : Bool) :=
  ((children c n).flatMap (sitesFor c)).filter fun g => g.site.branch.any (·.2 == expected)

/-- Replay the strict prefix independently of corpus indexes. All physical
variants of a referenced card use their own scope and preceding choices. -/
def formulaHistory (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (names : NameMode) (actions : List Action) : Option FormulaEvents := do
  let cards := (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList
  let mut events : FormulaEvents := {}
  let mut mem : Choices := {}
  let mut s : State := {names}
  for a in actions do
    if a matches .enter _ then events := {}
    for card in cards do
      if card.matches s a mem then events := events.record card
    mem := recordChoice p mem s a
    s ← transition p s a
  return events

def checkFormulaWitness (p : Program) (c : Catalog) (n : Guide.Node) (expected : Bool)
    (cert : Certificate) : Bool :=
  validProfile p cert.names && n.conditionFormula.any fun f =>
    (withHistory p {names := cert.names} {} cert.history).any fun (s,m) =>
      cert.actions == [.advance] && transition p s .advance == some cert.target &&
      (formulaGuards c n expected).any (fun g => g.matches s .advance m) &&
      (formulaHistory p c f cert.names cert.history).any fun events => evalFormula events f == expected

private theorem anySome {α : Type} {o : Option α} {q : α → Bool} :
    o.any q = true ↔ ∃ x, o = some x ∧ q x = true := by
  cases o <;> simp

theorem checkFormulaWitness_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {expected : Bool} {cert : Certificate} (h : checkFormulaWitness p c n expected cert = true) :
    validProfile p cert.names = true ∧ ∃ f s m events,
      n.conditionFormula = some f ∧
      withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      Reachable p {names := cert.names} s ∧
      cert.actions = [.advance] ∧ transition p s .advance = some cert.target ∧
      (formulaGuards c n expected).any (fun g => g.matches s .advance m) = true ∧
      formulaHistory p c f cert.names cert.history = some events ∧ evalFormula events f = expected := by
  simp only [checkFormulaWitness, Bool.and_eq_true, anySome, beq_iff_eq] at h
  obtain ⟨profile,f,hf,⟨s,m⟩,hist,⟨⟨acts,step⟩,guard⟩,events,recorded,value⟩ := h
  exact ⟨profile,f,s,m,events,hf,hist,recorded_reachable (withHistory_sound hist),acts,step,guard,recorded,value⟩

private def hitsFor (c : Catalog) (n : Guide.Node) (db : Corpus) :=
  (children c n).flatMap fun id => db.formulaHits[id]?.getD #[]

private def witnessed (p : Program) (c : Catalog) (n : Guide.Node) (expected : Bool)
    (db : Corpus) (hits : Array FormulaHit) : Option Hit := do
  let row ← hits.find? fun row => row.branch == expected &&
    (extract db p row.hit).toOption.any (checkFormulaWitness p c n expected)
  return row.hit

def formulaTasks (p : Program) (c : Catalog) (n : Guide.Node) : Array Task := Id.run do
  let some f := n.conditionFormula | return #[]
  let sites := (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList.map (·.site.cursor)
  return #[true,false].map fun b => {
    key := ("formulaWitness",s!"{n.id}/{b}")
    reportKey := ("conditionFormula",n.id)
    plans := (formulaGuards c n b).toList.map fun g => [g.site]
    covered := fun db => (witnessed p c n b db (hitsFor c n db)).isSome
    accepts := checkFormulaWitness p c n b
    historySites := Std.HashSet.ofList sites
    indexed := some fun db => ((hitsFor c n db).filter (·.branch == b)).map (·.hit)
    titleStateOnly := true }

def formulaFindings (p : Program) (c : Catalog) (n : Guide.Node) (db : Corpus) : Array Finding := Id.run do
  let some f := n.conditionFormula | return #[]
  let row := finding "conditionFormula" n.id
  for (r,pick) in formulaRefs f do
    if let .error why := checkRefSection c r then return #[row "ERROR" why none]
    unless (sitesFor c r.nodeId).any (fun g => !pick || (g.site.action matches some (.choose _))) do
      return #[row "ERROR" s!"no matching event for {r.nodeId}" none]
  let hits := hitsFor c n db
  if let some bad := hits.find? (fun h => evalFormula h.events f != h.branch) then
    let line := (p.fetch bad.cursor).map (·.line) |>.getD 0
    return #[row "ERROR" s!"trace {bad.hit.trace} step {bad.hit.start} seen{bad.cursor.scene}:{line} took {bad.branch}, formula returned {!bad.branch}" (some bad.hit.stop)]
  let mut steps := 0
  for b in [true,false] do
    let some hit := witnessed p c n b db hits | return #[row "EVIDENCE_GAP" s!"no checked {b} witness" none]
    steps := steps + hit.stop
  return #[row "PASS" s!"replayed both outcomes and checked {hits.size} guard executions" (some steps)]

end Clannad.Verify
