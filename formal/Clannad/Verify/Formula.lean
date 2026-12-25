import Clannad.Verify.Task

namespace Clannad.Verify

def evalFormula (events : FormulaEvents) : Guide.ConditionFormula → Bool
  | .picked r => events.current.picked.contains r.nodeId || events.loaded.picked.contains r.nodeId
  | .observed r => events.current.observed.contains r.nodeId || events.loaded.observed.contains r.nodeId
  | .flag flag => events.regs.read ⟨.g, flag⟩ != 0
  | .orbs min max exact =>
    let n := events.regs.read ⟨.g, 0⟩
    min.all (fun m => (m : Int) ≤ n) &&
    max.all (fun m => n ≤ (m : Int)) &&
    exact.all (fun m => n == (m : Int))
  | .not e => !evalFormula events e
  | .all xs => xs.attach.all fun x =>
    have := Array.sizeOf_lt_of_mem x.property
    evalFormula events x.val
  | .any xs => xs.attach.any fun x =>
    have := Array.sizeOf_lt_of_mem x.property
    evalFormula events x.val
  | .atLeast min xs =>
    let count := xs.attach.foldl (fun acc x =>
      have := Array.sizeOf_lt_of_mem x.property
      if evalFormula events x.val then acc + 1 else acc) 0
    min ≤ count

private def children (c : Catalog) (n : Guide.Node) : Array String := Id.run do
  let some sectionId := c.sectionsByNode[n.id]? | return #[]
  let some ch := c.chapters[sectionId]? | return #[]
  return (ch.edges.filter (·.fromId == n.id)).map (·.to)

def formulaGuards (c : Catalog) (n : Guide.Node) (expected : Bool) : Array CardSite :=
  match n.conditionMatch with
  | some (.stage matched) =>
    ((children c n).filter fun id => (id == matched) == expected).flatMap (sitesFor c)
  | some .inverted =>
    ((children c n).flatMap (sitesFor c)).filter fun g => g.site.branch.any (·.2 == !expected)
  | none =>
    ((children c n).flatMap (sitesFor c)).filter fun g => g.site.branch.any (·.2 == expected)

/-- Replay the strict prefix independently of corpus indexes, plus any earlier-stage
card firing at the same instruction as the guard. All physical variants of a
referenced card use their own scope and preceding choices. -/
def formulaHistory (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (names : NameMode) (actions : List Action) (atState : State) (atChoices : Choices)
    (guardOrder : Nat) : Option FormulaEvents := do
  let cards := (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList
  let mut events : FormulaEvents := {}
  let mut mem : Choices := {}
  let mut s : State := {names}
  for a in actions do
    if a matches .enter _ then events := events.onEnter
    for card in cards do
      if card.matches s a mem then events := events.record card
    if a == .advance then
      if let some pos := s.cursor then
        if schoolTransfer p pos true then events := events.transfer true
        if schoolTransfer p pos false then events := events.transfer false
    mem := recordChoice p mem s a
    s ← transition p s a
  for card in cards do
    if card.site.order < guardOrder && card.matches atState .advance atChoices then
      events := events.record card
  return { events with regs := s.regs.filter (·.1.bank == .g) }

def checkFormulaWitness (p : Program) (c : Catalog) (n : Guide.Node) (expected : Bool)
    (cert : Certificate) : Bool :=
  validProfile p cert.names && n.conditionFormula.any fun f =>
    (withHistory p {names := cert.names} {} cert.history).any fun (s,m) =>
      cert.actions == [.advance] && transition p s .advance == some cert.target &&
      (formulaGuards c n expected).any fun g =>
        g.matches s .advance m &&
        (formulaHistory p c f cert.names cert.history s m g.site.order).any fun events =>
          evalFormula events f == expected

private theorem anySome {α : Type} {o : Option α} {q : α → Bool} :
    o.any q = true ↔ ∃ x, o = some x ∧ q x = true := by
  cases o <;> simp

theorem checkFormulaWitness_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {expected : Bool} {cert : Certificate} (h : checkFormulaWitness p c n expected cert = true) :
    validProfile p cert.names = true ∧ ∃ f s m g events,
      n.conditionFormula = some f ∧
      withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      Reachable p {names := cert.names} s ∧
      cert.actions = [.advance] ∧ transition p s .advance = some cert.target ∧
      g ∈ formulaGuards c n expected ∧ g.matches s .advance m = true ∧
      formulaHistory p c f cert.names cert.history s m g.site.order = some events ∧
      evalFormula events f = expected := by
  simp only [checkFormulaWitness, Bool.and_eq_true, anySome, Array.any_eq_true, beq_iff_eq] at h
  obtain ⟨profile,f,hf,⟨s,m⟩,hist,⟨acts,step⟩,i,hi,guard,events,recorded,value⟩ := h
  exact ⟨profile,f,s,m,(formulaGuards c n expected)[i],events,hf,hist,
    recorded_reachable (withHistory_sound hist),acts,step,Array.getElem_mem hi,guard,recorded,value⟩

private def armOutcome (n : Guide.Node) (armId : String) (branch : Option Bool) : Option Bool :=
  match n.conditionMatch with
  | some (.stage matched) => some (armId == matched)
  | some .inverted => branch.map (!·)
  | none => branch

private def hitsFor (c : Catalog) (n : Guide.Node) (db : Corpus) : Array (FormulaHit × Bool) :=
  (children c n).flatMap fun id =>
    (db.formulaHits[id]?.getD #[]).filterMap fun row =>
      (armOutcome n id row.branch).map (row, ·)

private def witnessed (p : Program) (c : Catalog) (n : Guide.Node) (expected : Bool)
    (db : Corpus) (hits : Array (FormulaHit × Bool)) : Option Hit := do
  let (row,_) ← hits.find? fun (row, outcome) => outcome == expected &&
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
    indexed := some fun db => ((hitsFor c n db).filter (·.2 == b)).map (·.1.hit)
    titleStateOnly := true }

def formulaFindings (p : Program) (c : Catalog) (n : Guide.Node) (db : Corpus) : Array Finding := Id.run do
  let some f := n.conditionFormula | return #[]
  let row := finding "conditionFormula" n.id
  for (r,pick) in formulaRefs f do
    if let .error why := checkRefSection c r then return #[row "ERROR" why none]
    unless (sitesFor c r.nodeId).any (fun g => !pick || (g.site.action matches some (.choose _))) do
      return #[row "ERROR" s!"no matching event for {r.nodeId}" none]
  let hits := hitsFor c n db
  -- The guide's top-level point checklists also claim an exact score.
  -- Count an alternative group once, even when both paths were taken.
  if let .atLeast _ items := f then
    for (h,_) in hits do
      let points := (items.filter (evalFormula h.events)).size
      unless h.impression == Int.ofNat points do
        return #[row "ERROR" s!"trace {h.hit.trace} step {h.hit.start} earned {h.impression} points, checklist gives {points}" (some h.hit.stop)]
  if let some (bad, outcome) := hits.find? (fun (h, outcome) => evalFormula h.events f != outcome) then
    let line := (p.fetch bad.cursor).map (·.line) |>.getD 0
    return #[row "ERROR" s!"trace {bad.hit.trace} step {bad.hit.start} seen{bad.cursor.scene}:{line} took {outcome}, formula returned {!outcome}" (some bad.hit.stop)]
  let mut steps := 0
  for b in [true,false] do
    let some hit := witnessed p c n b db hits | return #[row "EVIDENCE_GAP" s!"no checked {b} witness" none]
    steps := steps + hit.stop
  return #[row "PASS" s!"replayed both outcomes and checked {hits.size} guard executions" (some steps)]

end Clannad.Verify
