import Clannad.Verify

namespace Clannad.Verify

/-- One goal of an ordered persistent binding. The tag decides which checker
runs. Only the mapped card is matched with its prior, skip and exclusion
history; a plain goal matches the observation itself, including the register
change carried in its scope. Cursor equality is not evidence. -/
structure BindingGoal where
  observation : Observation
  /-- True exactly for the guide card's own mapped site. -/
  mappedCard : Bool := false
  deriving Inhabited

/-- A persistent effect may have a card on the changing instruction, or a
declared first-clear light card under the very guard disabled by the write. -/
structure PersistentBinding where
  card : String
  site : Observation
  goals : List BindingGoal
  span : Nat
  /-- A write that is not a general guide observation. It must occur in the
  same uninterrupted run as the mapped card site, and it is checked separately
  from the card's original graph timing. -/
  write : Option Observation := none
  deriving Inhabited

structure PersistentClaim where
  key : String
  change : Observation
  bindings : Array PersistentBinding
  deriving Inhabited

/-- Exact source sites withdrawn from the persistent outcome inventory because
they are cleanup/reset writes, internal counters or shared subtitle switches,
not guide outcomes. Entries are (scene, source line, register). -/
private def withdrawnStoryWrites : List (Nat × Nat × Nat) := [
  (2508, 340, 22), (2513, 240, 22), (2511, 740, 23),
  (415, 314, 20), (415, 367, 20), (415, 370, 20),
  (422, 1562, 21), (1422, 195, 21), (2422, 1195, 21),
  (9999, 265, 41)]

/-- Source-side inventory. G0 is the orb count. The low persistent story
flags record route and event progress. G117 and G118 are not guide outcomes:
their user events keep complete formal witnesses through G22
(`1430:1818` → `fuuko_0850`) and G23 (`2511:1081`).
Save-copy and system-register writes have separate semantics. -/
def storyWrites (p : Program) : Array (String × Observation) := Id.run do
  let mut out := #[]
  for scene in p.scenes do
    let code := scene.code
    for pc in [:code.size] do
      let ins := code[pc]!
      let .set slot value := ins.op | continue
      unless slot.bank == .g && slot.index < 50 do continue
      unless !withdrawnStoryWrites.contains (scene.id, ins.line, slot.index) do continue
      let changed := Expr.bin .ne (.read slot) value
      let goal : Observation := ⟨⟨scene.id,pc⟩,some .advance,none,some (changed,true),0⟩
      out := out.push (s!"{scriptKey scene.id ins.line}/G{slot.index}",goal)
  return out

/-- Decode a write-only persistent point from the chapter JSON. It must be a
plain source instruction; predicates and branches belong in `scriptPoints`,
where they are ordinary guide observations. -/
private def persistentPointObservation (p : Program) (n : Guide.Node)
    (point : Guide.ScriptPoint) : R Observation := do
  let cursor ← atLine p (← sceneId point.scene) point.line
  unless point.predicate.isNone && point.branch.isNone && point.conjunct.isNone do
    throw s!"{n.id}: persistent point may not carry a predicate or branch"
  let mut scope ← point.scope.mapM (sourceGuard p)
  for required in point.additionalScope.getD #[] do
    scope := requireGuard scope (← sourceGuard p required)
  for i in point.ifConjuncts.getD #[] do
    let some (.test e _) := (p.fetch cursor).map Instr.op
      | throw s!"{n.id}: persistent point expected a compound test"
    let some term := (conjuncts e)[i]?
      | throw s!"{n.id}: persistent point names a nonexistent conjunct {i}"
    scope := requireGuard scope (term,true)
  return {cursor, action := none, branch := none, scope, stage := point.stage.getD 0}

/-- The write observations declared on one guide card. These are read by the
persistent checker and by historical-event checks, never as graph observations. -/
def writeOnlySites (p : Program) (c : Catalog) (card : String) : Array Observation :=
  match c.nodes[card]? with
  | none => #[]
  | some n => (n.persistentPoints.getD #[]).filterMap fun point =>
    match persistentPointObservation p n point with
    | .ok o => some {o with action := some .advance}
    | .error _ => none

/-- A first-clear award may spend one light orb (`.sub`) as well as gain one
(`.add`). Both must still target the orb register and change it by exactly one. -/
private def lightChange (light : Slot) : Expr → Bool
  | .bin .add (.read l) (.lit 1) => l == light
  | .bin .sub (.read l) (.lit 1) => l == light
  | _ => false

def clearAwardBindings (p : Program) (c : Catalog) (ch : Guide.Section) (a : Guide.ClearAward) :
    R (Cursor × Array PersistentBinding) := do
  let sc ← sceneId a.scene
  let w ← atLine p sc a.line
  let slot := Slot.mk .g a.flag
  let clear := Expr.bin .eq (.read slot) (.lit 0)
  let gate := Cursor.mk sc (w.pc-1)
  let light := Slot.mk .g 0
  unless a.flag != 0 && w.pc > 0 && (p.fetch w).map Instr.op == some (.set slot (.lit 1)) do
    throw s!"{a.cardId}: expected the declared clear flag to be set to one"
  let some (.test e exitPC) := (p.fetch gate).map Instr.op | throw s!"{a.cardId}: missing clear test"
  unless e == clear && c.sectionsByNode[a.cardId]? == some ch.sectionId do
    throw s!"{a.cardId}: wrong first-clear guard or award chapter"
  let mut bindings := #[]
  for site in c.goals[a.cardId]?.getD #[] do
    let endPC := site.cursor.pc
    unless site.cursor.scene == sc && w.pc < endPC && endPC < exitPC &&
        (p.fetch site.cursor).any (fun ins => match ins.op with
          | .set l v => l == light && lightChange light v
          | _ => false) do continue
    -- Both arms of every internal test must progress to the increment. Menus,
    -- interruptible narration and any intervening change to either effect end the block.
    let straight := (List.range (endPC-w.pc-1)).all fun i =>
      let pc := w.pc+1+i
      (p.fetch ⟨sc,pc⟩).any fun ins => match ins.op with
        | .set k _ => k != light && k != slot
        | .test _ next | .go next => pc < next && next ≤ endPC
        | .event _ => true
        | _ => false
    unless straight do continue
    let start := Observation.mk gate (some .advance) (some (clear,true)) none 0
    let change := Observation.mk w (some .advance) none (some (clear,true)) 0
    bindings := bindings.push ⟨a.cardId,site,
      [⟨start,false⟩,⟨change,false⟩,⟨site,false⟩],endPC-gate.pc+1,none⟩
  if bindings.isEmpty then throw s!"{a.cardId}: no mapped light increment in the same uninterrupted clear award"
  return (w,bindings)

def persistentClaims (p : Program) (book : Array Guide.Section) (c : Catalog) : R (Array PersistentClaim) := do
  let writes := storyWrites p
  let changes := Std.HashMap.ofList (writes.toList.map fun (_,o) => (o.cursor,o))
  let mut bound : Std.HashMap Cursor (Array PersistentBinding) := {}
  for ch in book do
    for n in ch.nodes do
      for site in c.goals[n.id]?.getD #[] do
        let some o := changes[site.cursor]? | continue
        let some required := o.scope | continue
        let goal := {site with action := some .advance, scope := requireGuard site.scope required}
        bound := bound.insert site.cursor
          ((bound[site.cursor]?.getD #[]).push ⟨n.id,site,[⟨goal,false⟩],1,none⟩)
    for award in ch.clearAwards.getD #[] do
      let (w,bs) ← clearAwardBindings p c ch award
      unless changes.contains w do throw s!"{award.cardId}: write outside the persistent outcome inventory"
      bound := bound.insert w ((bound[w]?.getD #[]) ++ bs)
  for ch in book do
    for n in ch.nodes do
      for point in n.persistentPoints.getD #[] do
        let obs ← persistentPointObservation p n point
        let some o := changes[obs.cursor]?
          | throw s!"{n.id}: persistent point at {point.scene}:{point.line} is not a story write"
        let some changed := o.scope
          | throw s!"{n.id}: persistent point has no register change"
        let writeObs := {o with action := some .advance, scope := requireGuard obs.scope changed}
        let writeGoal : BindingGoal := ⟨writeObs,false⟩
        for site in c.goals[n.id]?.getD #[] do
          let cardGoal : BindingGoal := ⟨{site with action := some .advance},true⟩
          -- The run decides the order. Both statements are checked against the
          -- actual execution; a cross-scene numeric comparison would be wrong.
          for goals in [[writeGoal,cardGoal],[cardGoal,writeGoal]] do
            let binding : PersistentBinding :=
              { card := n.id, site := site, goals := goals, span := 0, write := some writeObs }
            bound := bound.insert o.cursor ((bound[o.cursor]?.getD #[]).push binding)
  return writes.map fun (key,o) => ⟨key,o,bound[o.cursor]?.getD #[]⟩

/-- Match one goal of an ordered persistent binding against an executed step. -/
def BindingGoal.matches (c : Catalog) (b : PersistentBinding) (g : BindingGoal)
    (s : State) (a : Action) (mem : Choices) : Bool :=
  if g.mappedCard then
    (sitesFor c b.card).any fun site => site.site == b.site && site.matches s a mem
  else g.observation.matches s a

private def advanceSpan (p : Program) (s : State) (mem : Choices) (goals : List Observation) :
    Nat → Option (State × Choices × List Observation)
  | 0 => some (s, mem, goals)
  | n + 1 => do
    let next ← transition p s .advance
    advanceSpan p next (recordChoice p mem s .advance) (observe s .advance goals) n

/-- The bounded suffix check shared by certificates and forward scans: apply
`count` consecutive advances to the given state and choices, observe the
binding goals, then require its site and the declared write. -/
def checkPersistentSpan (p : Program) (c : Catalog) (b : PersistentBinding)
    (start : State) (mem : Choices) (count : Nat) (target : State) : Bool :=
  match advanceSpan p start mem (b.goals.map (·.observation)) count with
  | none => false
  | some (s, mem', goals) =>
    let goals' := if b.span > 0 then observe s .advance goals else goals
    (sitesFor c b.card).any (fun site => site.site == b.site && site.matches s .advance mem') &&
    goals'.isEmpty &&
    transition p s .advance == some target

/-- Consume the longest prefix of goals proved by the same executed action. A
write and the mapped card can be the same physical instruction, so one legal
execution can satisfy both. Each goal is still matched with its own checker:
the write enforces the register change even when it shares the card's cursor. -/
private def consumeOrdered (c : Catalog) (b : PersistentBinding)
    (s : State) (a : Action) (mem : Choices) : List BindingGoal → List BindingGoal × Bool
  | [] => ([],false)
  | g :: rest =>
    if g.matches c b s a mem then
      let (tail, _) := consumeOrdered c b s a mem rest
      (tail,true)
    else (g :: rest,false)

private def isRunBoundary : Action → Bool
  | .enter _ | .interrupt => true
  | _ => false

private def checkOrderedLoop (p : Program) (c : Catalog) (b : PersistentBinding)
    (goals : List BindingGoal) (target : State) :
    State → Choices → List BindingGoal → Bool → List Action → Bool
  | s, _, pending, started, [] => pending.isEmpty && started && s == target
  | s, mem, pending, started, a :: rest =>
    let (pending, started) :=
      if started && !pending.isEmpty && isRunBoundary a then (goals, false)
      else (pending, started)
    let (remaining, matched) := consumeOrdered c b s a mem pending
    let (pending', started') := if matched then (remaining, true) else (pending, started)
    match transition p s a with
    | none => false
    | some next => checkOrderedLoop p c b goals target next (recordChoice p mem s a) pending' started' rest

/-- Interval-start variant of `checkOrderedRun` when `(start, mem)` is already
the result of `withHistory` on the certificate's history prefix. -/
def checkOrderedRunFrom (p : Program) (c : Catalog) (b : PersistentBinding)
    (goals : List BindingGoal) (start : State) (mem : Choices)
    (actions : List Action) (target : State) : Bool :=
  checkOrderedLoop p c b goals target start mem goals false actions

/-- A write-only binding is complete only when every stated goal is visited in
order in one uninterrupted run. In particular, the write alone cannot stand in
for the mapped card, and a title entry between the write and that card breaks
the claim. -/
private def checkOrderedRun (p : Program) (c : Catalog) (b : PersistentBinding)
    (goals : List BindingGoal) (cert : Certificate) : Bool :=
  match withHistory p {names := cert.names} {} cert.history with
  | none => false
  | some (start, mem) => checkOrderedRunFrom p c b goals start mem cert.actions cert.target

/-- Cut a stored run at the first step that completes both the write and the
mapped card site. The returned certificate is replayed independently from the
title and never relies on a later title entry to justify the pair. -/
def completionCut (p : Program) (c : Catalog) (b : PersistentBinding)
    (goals : List BindingGoal) (names : NameMode) (moves : List Action) :
    Option (Nat × List Action × State) := Id.run do
  let some (start,mem) := withHistory p {names} {} [] | return none
  let mut s := start
  let mut mem := mem
  let mut pending := goals
  let mut count := 0
  let mut started := false
  for a in moves do
    if started && !pending.isEmpty && isRunBoundary a then
      pending := goals
      started := false
    let (remaining, matched) := consumeOrdered c b s a mem pending
    if matched then
      started := true
      pending := remaining
    let some next := transition p s a | return none
    mem := recordChoice p mem s a
    s := next
    count := count + 1
    if pending.isEmpty then return some (count, moves.take count, s)
  return none

/-- The certificate ends on the named card. Only the bounded suffix of consecutive
advances can witness the ordered guard, changing write and light increment. -/
def checkPersistent (p : Program) (c : Catalog) (b : PersistentBinding) (cert : Certificate) : Bool :=
  if !validProfile p cert.names then false
  else if b.write.isSome then checkOrderedRun p c b b.goals cert
  else
    match cert.actions.reverse ++ cert.history.reverse with
    | .advance :: earlier =>
      let count := ((earlier.take (b.span-1)).takeWhile (· == .advance)).length
      match withHistory p {names := cert.names} {} (earlier.drop count).reverse with
      | none => false
      | some (start, history) => checkPersistentSpan p c b start history count cert.target
    | _ => false

/-! ## Soundness of Persistent Outcome Checkers -/

/-- Continuation of an ordered same-run persistent witness once at least one
goal has already matched: no `.enter _` or `.interrupt` boundary may occur
until every remaining goal has been matched. -/
inductive OrderedGoalsRest (p : Program) (c : Catalog) (b : PersistentBinding) :
    State → Choices → List BindingGoal → State → Prop where
  | done {s : State} {mem : Choices} :
      OrderedGoalsRest p c b s mem [] s
  | step {s u t : State} {mem : Choices} {a : Action} {pref rem : List BindingGoal} :
      isRunBoundary a = false →
      (∀ g ∈ pref, g.matches c b s a mem = true) →
      transition p s a = some u →
      OrderedGoalsRest p c b u (recordChoice p mem s a) rem t →
      OrderedGoalsRest p c b s mem (pref ++ rem) t

/-- An uninterrupted same-run witness of a non-empty ordered list of persistent
binding goals: the first step matches a non-empty prefix of `goals`, and all
remaining goals (if any) are matched in order without crossing a title-entry or
interrupt boundary. -/
inductive OrderedGoals (p : Program) (c : Catalog) (b : PersistentBinding) :
    State → Choices → List BindingGoal → State → Prop where
  | finish {s u : State} {mem : Choices} {a : Action} {goals : List BindingGoal} :
      goals ≠ [] →
      (∀ g ∈ goals, g.matches c b s a mem = true) →
      transition p s a = some u →
      OrderedGoals p c b s mem goals u
  | more {s u t : State} {mem : Choices} {a : Action} {pref rem : List BindingGoal} :
      pref ≠ [] → rem ≠ [] →
      (∀ g ∈ pref, g.matches c b s a mem = true) →
      transition p s a = some u →
      OrderedGoalsRest p c b u (recordChoice p mem s a) rem t →
      OrderedGoals p c b s mem (pref ++ rem) t

private theorem advanceSpan_sound {p : Program} {s s' : State} {mem mem' : Choices}
    {goals rem : List Observation} {n : Nat}
    (h : advanceSpan p s mem goals n = some (s', mem', rem)) :
    withHistory p s mem (List.replicate n .advance) = some (s', mem') ∧
    replayVisits p s goals (List.replicate n .advance) = some (s', rem) := by
  induction n generalizing s mem goals with
  | zero =>
    cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    simp only [advanceSpan, Option.bind_eq_bind] at h
    cases ht : transition p s .advance with
    | none => simp [ht] at h
    | some u =>
      simp only [ht, Option.some_bind] at h
      obtain ⟨hw, hv⟩ := ih h
      exact ⟨by simp [List.replicate_succ, withHistory, ht, hw],
             by simp [List.replicate_succ, replayVisits, ht, hv]⟩

private theorem replayVisits_append_step {p : Program} {s s' target : State}
    {goals rem : List Observation} {xs : List Action} {a : Action}
    (hv : replayVisits p s goals xs = some (s', rem))
    (ht : transition p s' a = some target) :
    replayVisits p s goals (xs ++ [a]) = some (target, observe s' a rem) := by
  induction xs generalizing s goals with
  | nil =>
    cases Option.some.inj hv
    simp [replayVisits, ht]
  | cons x rest ih =>
    simp only [List.cons_append, replayVisits, Option.bind_eq_bind] at hv ⊢
    cases hx : transition p s x with
    | none => simp [hx] at hv
    | some u =>
      simp only [hx, Option.some_bind] at hv ⊢
      exact ih hv

private theorem replay_append {p : Program} {s u t : State} {xs ys : List Action}
    (h1 : replay p s xs = some u) (h2 : replay p u ys = some t) :
    replay p s (xs ++ ys) = some t := by
  induction xs generalizing s with
  | nil => cases Option.some.inj h1; exact h2
  | cons a rest ih =>
    simp only [List.cons_append, replay, Option.bind_eq_bind] at h1 ⊢
    cases ht : transition p s a with
    | none => simp [ht] at h1
    | some v =>
      simp only [ht, Option.some_bind] at h1 ⊢
      exact ih h1

private theorem visits_nil_of_step {p : Program} {s target : State} {a : Action}
    (ht : transition p s a = some target) : Visits p s [] target :=
  .skip ht .done

private theorem visits_append_step {p : Program} {s u target : State} {os : List Observation} {a : Action}
    (hv : Visits p s os u) (ht : transition p u a = some target) :
    Visits p s os target := by
  induction hv with
  | done => exact .skip ht .done
  | skip hstep _ ih => exact .skip hstep (ih ht)
  | hit hm hstep _ ih => exact .hit hm hstep (ih ht)

/-- Soundness of `checkPersistentSpan`: passing the bounded suffix check
establishes `count + 1` consecutive `.advance` transitions from `start` to
`target`, exact ordered observation visits of `b.goals`, and a matching site
for `b.card` with full choice history on the final step. -/
theorem checkPersistentSpan_sound {p : Program} {c : Catalog} {b : PersistentBinding}
    {start target : State} {mem : Choices} {count : Nat}
    (h : checkPersistentSpan p c b start mem count target = true) :
    replay p start (List.replicate (count + 1) .advance) = some target ∧
    Visits p start (b.goals.map (·.observation)) target ∧
    ∃ s mem',
      withHistory p start mem (List.replicate count .advance) = some (s, mem') ∧
      ((sitesFor c b.card).any fun site => site.site == b.site && site.matches s .advance mem') = true ∧
      transition p s .advance = some target := by
  unfold checkPersistentSpan at h
  cases has : advanceSpan p start mem (b.goals.map (·.observation)) count with
  | none => simp [has] at h
  | some res =>
    rcases res with ⟨s, mem', goals⟩
    simp only [has, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨hsite, hgoals⟩, hstep⟩ := h
    obtain ⟨hwh, hrv⟩ := advanceSpan_sound has
    have hrepCount : replay p start (List.replicate count .advance) = some s := withHistory_replay hwh
    have hrepFull : replay p start (List.replicate (count + 1) .advance) = some target := by
      have hcat : List.replicate (count + 1) Action.advance = List.replicate count .advance ++ [.advance] := by
        rw [List.replicate_succ']
      rw [hcat]
      exact replay_append hrepCount (by simp [replay, hstep])
    have hvis : Visits p start (b.goals.map (·.observation)) target := by
      by_cases hspan : b.span > 0
      · simp only [hspan, ↓reduceIte] at hgoals
        have hrvFull := replayVisits_append_step hrv hstep
        rw [hgoals] at hrvFull
        exact replayVisits_sound hrvFull
      · simp only [hspan, ↓reduceIte] at hgoals
        rw [hgoals] at hrv
        exact visits_append_step (replayVisits_sound hrv) hstep
    exact ⟨hrepFull, hvis, s, mem', hwh, hsite, hstep⟩

private theorem consumeOrdered_spec (c : Catalog) (b : PersistentBinding)
    (s : State) (a : Action) (mem : Choices) (pending : List BindingGoal) :
    let (rem, matched) := consumeOrdered c b s a mem pending
    ∃ pref, pending = pref ++ rem ∧
      (∀ g ∈ pref, g.matches c b s a mem = true) ∧
      (matched = true ↔ pref ≠ []) := by
  induction pending with
  | nil =>
    exact ⟨[], rfl, (fun _ hc => by cases hc), by simp⟩
  | cons g rest ih =>
    dsimp only [consumeOrdered]
    by_cases hm : g.matches c b s a mem = true
    · simp only [hm, ↓reduceIte]
      rcases hrec : consumeOrdered c b s a mem rest with ⟨tail, m⟩
      rw [hrec] at ih
      obtain ⟨pref, hpend, hall, _⟩ := ih
      refine ⟨g :: pref, by simp [hpend], ?_, by simp⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hm
      · exact hall x hmem
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ⟨[], rfl, (fun _ hc => by cases hc), by simp⟩

private theorem checkOrderedLoop_replay {p : Program} {c : Catalog} {b : PersistentBinding}
    {goals : List BindingGoal} {target s : State} {mem : Choices}
    {pending : List BindingGoal} {started : Bool} {actions : List Action}
    (h : checkOrderedLoop p c b goals target s mem pending started actions = true) :
    replay p s actions = some target := by
  induction actions generalizing s mem pending started with
  | nil =>
    simp only [checkOrderedLoop, Bool.and_eq_true, beq_iff_eq] at h
    simp [replay, h.2]
  | cons a rest ih =>
    simp only [checkOrderedLoop] at h
    cases ht : transition p s a with
    | none => simp [ht] at h
    | some u =>
      simp only [ht] at h
      simp only [replay, ht, Option.bind_eq_bind, Option.some_bind]
      exact ih h

private theorem checkOrderedLoop_sound_aux {p : Program} {c : Catalog} {b : PersistentBinding}
    {goals : List BindingGoal} {target : State} :
    ∀ {actions : List Action} {s : State} {mem : Choices} {pending : List BindingGoal} {started : Bool},
    checkOrderedLoop p c b goals target s mem pending started actions = true →
    (started = false → pending = goals →
      ∃ s₁ m₁ s₂, Recorded p s mem s₁ m₁ ∧ OrderedGoals p c b s₁ m₁ goals s₂ ∧ Reachable p s₂ target) ∧
    (started = true →
      (∃ s₂, OrderedGoalsRest p c b s mem pending s₂ ∧ Reachable p s₂ target) ∨
      (∃ s₁ m₁ s₂, Recorded p s mem s₁ m₁ ∧ OrderedGoals p c b s₁ m₁ goals s₂ ∧ Reachable p s₂ target)) := by
  intro actions
  induction actions with
  | nil =>
    intro s mem pending started h
    simp only [checkOrderedLoop, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h
    obtain ⟨⟨hpe, hst⟩, heq⟩ := h
    subst hpe; subst heq
    exact ⟨(fun hf _ => by rw [hf] at hst; cases hst),
           fun _ => Or.inl ⟨s, .done, .refl _⟩⟩
  | cons a rest ih =>
    intro s mem pending started h
    have hrep := checkOrderedLoop_replay h
    simp only [checkOrderedLoop] at h
    cases ht : transition p s a with
    | none => simp [ht] at h
    | some u =>
      simp only [ht] at h
      have hreachU : Reachable p u target := by
        simp only [replay, ht, Option.bind_eq_bind, Option.some_bind] at hrep
        exact replay_sound hrep
      constructor
      · intro hst hpg
        subst hst; cases hpg
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        have hspec := consumeOrdered_spec c b s a mem goals
        cases hc : consumeOrdered c b s a mem goals with
        | mk rem matched =>
          rw [hc] at hspec h
          obtain ⟨pref, hgp, hall, hne⟩ := hspec
          by_cases hm : matched = true
          · simp only [hm, ↓reduceIte] at h
            have hprefNe : pref ≠ [] := hne.mp hm
            cases rem with
            | nil =>
              rw [List.append_nil] at hgp
              rw [← hgp] at hprefNe hall
              exact ⟨s, mem, u, .nil, .finish hprefNe hall ht, hreachU⟩
            | cons g' gs' =>
              have hremNe : g' :: gs' ≠ [] := List.cons_ne_nil _ _
              rcases (ih h).2 rfl with ⟨s₂, hrest, hreach₂⟩ | ⟨s₁, m₁, s₂, hrec, hord, hreach₂⟩
              · rw [hgp]
                exact ⟨s, mem, s₂, .nil, .more hprefNe hremNe hall ht hrest, hreach₂⟩
              · exact ⟨s₁, m₁, s₂, .cons ht hrec, hord, hreach₂⟩
          · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨s₁, m₁, s₂, hrec, hord, hreach₂⟩ := (ih h).1 rfl rfl
            exact ⟨s₁, m₁, s₂, .cons ht hrec, hord, hreach₂⟩
      · intro hst
        subst hst
        by_cases hreset : (!pending.isEmpty && isRunBoundary a) = true
        · simp only [Bool.true_and, hreset, ↓reduceIte] at h
          have hspec := consumeOrdered_spec c b s a mem goals
          cases hc : consumeOrdered c b s a mem goals with
          | mk rem matched =>
            rw [hc] at hspec h
            obtain ⟨pref, hgp, hall, hne⟩ := hspec
            by_cases hm : matched = true
            · simp only [hm, ↓reduceIte] at h
              have hprefNe : pref ≠ [] := hne.mp hm
              cases rem with
              | nil =>
                rw [List.append_nil] at hgp
                rw [← hgp] at hprefNe hall
                exact Or.inr ⟨s, mem, u, .nil, .finish hprefNe hall ht, hreachU⟩
              | cons g' gs' =>
                have hremNe : g' :: gs' ≠ [] := List.cons_ne_nil _ _
                rcases (ih h).2 rfl with ⟨s₂, hrest, hreach₂⟩ | ⟨s₁, m₁, s₂, hrec, hord, hreach₂⟩
                · rw [hgp]
                  exact Or.inr ⟨s, mem, s₂, .nil, .more hprefNe hremNe hall ht hrest, hreach₂⟩
                · exact Or.inr ⟨s₁, m₁, s₂, .cons ht hrec, hord, hreach₂⟩
            · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨s₁, m₁, s₂, hrec, hord, hreach₂⟩ := (ih h).1 rfl rfl
              exact Or.inr ⟨s₁, m₁, s₂, .cons ht hrec, hord, hreach₂⟩
        · cases pending with
          | nil =>
            exact Or.inl ⟨s, .done, .cons ⟨a, ht⟩ hreachU⟩
          | cons g gs =>
            have hnb : isRunBoundary a = false := by
              simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, Bool.not_eq_true] at hreset
              exact hreset
            simp only [Bool.true_and, hreset, Bool.false_eq_true, ↓reduceIte] at h
            have hspec := consumeOrdered_spec c b s a mem (g :: gs)
            cases hc : consumeOrdered c b s a mem (g :: gs) with
            | mk rem matched =>
              rw [hc] at hspec h
              obtain ⟨pref, hgp, hall, _⟩ := hspec
              by_cases hm : matched = true
              · simp only [hm, ↓reduceIte] at h
                rcases (ih h).2 rfl with ⟨s₂, hrest, hreach₂⟩ | ⟨s₁, m₁, s₂, hrec, hord, hreach₂⟩
                · rw [hgp]; exact Or.inl ⟨s₂, .step hnb hall ht hrest, hreach₂⟩
                · exact Or.inr ⟨s₁, m₁, s₂, .cons ht hrec, hord, hreach₂⟩
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
                rcases (ih h).2 rfl with ⟨s₂, hrest, hreach₂⟩ | ⟨s₁, m₁, s₂, hrec, hord, hreach₂⟩
                · exact Or.inl ⟨s₂, .step (pref := []) hnb (fun _ hx => by cases hx) ht hrest, hreach₂⟩
                · exact Or.inr ⟨s₁, m₁, s₂, .cons ht hrec, hord, hreach₂⟩

/-- Soundness of `checkOrderedRunFrom`: passing the ordered persistent run check
proves `actions` replays `start` to `target` and contains a contiguous same-run
segment witnessing all `goals` in order without crossing `.enter _` or `.interrupt`. -/
theorem checkOrderedRunFrom_sound {p : Program} {c : Catalog} {b : PersistentBinding}
    {goals : List BindingGoal} {start target : State} {mem : Choices} {actions : List Action}
    (h : checkOrderedRunFrom p c b goals start mem actions target = true) :
    replay p start actions = some target ∧
    ∃ s₁ m₁ s₂, Recorded p start mem s₁ m₁ ∧ OrderedGoals p c b s₁ m₁ goals s₂ ∧ Reachable p s₂ target :=
  ⟨checkOrderedLoop_replay h, (checkOrderedLoop_sound_aux h).1 rfl rfl⟩

private theorem length_takeWhile_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.takeWhile p).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    simp only [List.takeWhile]
    cases p a
    · exact Nat.zero_le _
    · simp only [List.length_cons]; omega

private theorem takeWhile_beq_eq_replicate {α : Type} [BEq α] [LawfulBEq α]
    (x : α) (xs : List α) :
    xs.take ((xs.takeWhile (· == x)).length) = List.replicate (xs.takeWhile (· == x)).length x := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.takeWhile]
    by_cases ha : (a == x) = true
    · have hax : a = x := eq_of_beq ha
      simp only [ha, List.length_cons, List.take_succ_cons, List.replicate_succ]
      rw [hax]
      exact congrArg (x :: ·) ih
    · simp only [Bool.not_eq_true] at ha
      simp [ha]

private theorem list_drop_reverse_append_advances (earlier : List Action) (k : Nat) :
    let count := ((earlier.take k).takeWhile (· == .advance)).length
    (earlier.drop count).reverse ++ List.replicate (count + 1) .advance = earlier.reverse ++ [.advance] := by
  intro count
  have hle : count ≤ k := by
    have h1 := length_takeWhile_le (· == Action.advance) (earlier.take k)
    have h2 : (earlier.take k).length ≤ k := List.length_take_le k earlier
    omega
  have htake : earlier.take count = List.replicate count .advance := by
    have h1 : earlier.take count = (earlier.take k).take count := by
      rw [List.take_take, Nat.min_eq_left hle]
    rw [h1]
    exact takeWhile_beq_eq_replicate .advance (earlier.take k)
  have hsplit : earlier = List.replicate count .advance ++ earlier.drop count := by
    rw [← htake, List.take_append_drop]
  have hrev : earlier.reverse = (earlier.drop count).reverse ++ List.replicate count .advance := by
    have := congrArg List.reverse hsplit
    simpa [List.reverse_append, List.reverse_replicate] using this
  rw [hrev, List.append_assoc, ← List.replicate_succ']

/-- Full soundness of `checkPersistent`: every certificate accepted by
`checkPersistent` uses a valid name profile, replays `cert.history ++ cert.actions`
from the initial title state to `cert.target` (hence `Reachable p {names := cert.names} cert.target`),
and witnesses either:
- for write-only bindings (`b.write.isSome = true`): a contiguous same-run segment
  matching every goal in `b.goals` in order without crossing `.enter _` or `.interrupt`;
- for bounded-span bindings (`b.write.isSome = false`): a suffix of at most `b.span`
  consecutive `.advance` transitions matching `b.goals` and `b.site` with full choice
  history ending on `cert.target`. -/
theorem checkPersistent_sound {p : Program} {c : Catalog} {b : PersistentBinding} {cert : Certificate}
    (h : checkPersistent p c b cert = true) :
    validProfile p cert.names = true ∧
    replay p {names := cert.names} (cert.history ++ cert.actions) = some cert.target ∧
    Reachable p {names := cert.names} cert.target ∧
    (b.write.isSome = true →
      ∃ start mem s₁ m₁ s₂,
        withHistory p {names := cert.names} {} cert.history = some (start, mem) ∧
        Recorded p start mem s₁ m₁ ∧
        OrderedGoals p c b s₁ m₁ b.goals s₂ ∧
        Reachable p s₂ cert.target) ∧
    (b.write.isSome = false →
      ∃ prefixActs start mem count s mem',
        count ≤ b.span - 1 ∧
        cert.history ++ cert.actions = prefixActs ++ List.replicate (count + 1) .advance ∧
        withHistory p {names := cert.names} {} prefixActs = some (start, mem) ∧
        withHistory p start mem (List.replicate count .advance) = some (s, mem') ∧
        ((sitesFor c b.card).any fun site => site.site == b.site && site.matches s .advance mem') = true ∧
        transition p s .advance = some cert.target ∧
        Visits p start (b.goals.map (·.observation)) cert.target) := by
  unfold checkPersistent at h
  by_cases hprof : validProfile p cert.names = true
  · simp only [hprof, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hw : b.write.isSome = true
    · simp only [hw, ↓reduceIte, checkOrderedRun] at h
      cases hwh : withHistory p {names := cert.names} {} cert.history with
      | none => simp [hwh] at h
      | some sm =>
        rcases sm with ⟨start, mem⟩
        simp only [hwh] at h
        obtain ⟨hrepActs, s₁, m₁, s₂, hrec, hord, hreach₂⟩ := checkOrderedRunFrom_sound h
        have hrepAll := replay_append (withHistory_replay hwh) hrepActs
        exact ⟨hprof, hrepAll, replay_sound hrepAll,
          fun _ => ⟨start, mem, s₁, m₁, s₂, rfl, hrec, hord, hreach₂⟩,
          fun hwf => by rw [hw] at hwf; cases hwf⟩
    · simp only [hw, ↓reduceIte] at h
      cases hrev : cert.actions.reverse ++ cert.history.reverse with
      | nil => simp [hrev] at h
      | cons last earlier =>
        cases last <;> simp only [hrev] at h <;> try contradiction
        let count := ((earlier.take (b.span - 1)).takeWhile (· == .advance)).length
        have h' : (match withHistory p {names := cert.names} {} (earlier.drop count).reverse with
            | none => false
            | some (start, history) => checkPersistentSpan p c b start history count cert.target) = true := h
        cases hwh : withHistory p {names := cert.names} {} (earlier.drop count).reverse with
        | none => simp [hwh] at h'
        | some sm =>
          rcases sm with ⟨start, mem⟩
          simp only [hwh] at h'
          obtain ⟨hrepSpan, hvis, s, mem', hwhSpan, hsite, hstep⟩ := checkPersistentSpan_sound h'
          have hcat : cert.history ++ cert.actions = (earlier.drop count).reverse ++ List.replicate (count + 1) .advance := by
            have h1 : (cert.history ++ cert.actions).reverse = Action.advance :: earlier := by
              rw [List.reverse_append]; exact hrev
            have h2 : cert.history ++ cert.actions = earlier.reverse ++ [.advance] := by
              have := congrArg List.reverse h1
              simpa [List.reverse_reverse] using this
            rw [h2, list_drop_reverse_append_advances earlier (b.span - 1)]
          have hrepAll : replay p {names := cert.names} (cert.history ++ cert.actions) = some cert.target := by
            rw [hcat]
            exact replay_append (withHistory_replay hwh) hrepSpan
          have hle : count ≤ b.span - 1 := by
            have h1 := length_takeWhile_le (· == Action.advance) (earlier.take (b.span - 1))
            have h2 := List.length_take_le (b.span - 1) earlier
            omega
          exact ⟨hprof, hrepAll, replay_sound hrepAll,
            fun hwt => absurd hwt hw,
            fun _ => ⟨(earlier.drop count).reverse, start, mem, count, s, mem', hle, hcat,
              hwh, hwhSpan, hsite, hstep, hvis⟩⟩
  · simp only [Bool.not_eq_true] at hprof
    simp [hprof] at h

end Clannad.Verify
