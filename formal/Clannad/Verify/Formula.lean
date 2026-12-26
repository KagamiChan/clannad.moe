import Clannad.PlannerEntry
import Clannad.Verify.Task
import Clannad.Verify.Progress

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

/-- A necessary VM test for a formula outcome. Unknown history is never guessed. -/
private def requiredTest : Guide.ConditionFormula → Bool → Option (Expr × Bool)
  | .not f, b => requiredTest f (!b)
  | .flag i, b => some (.bin .eq (.read ⟨.g,i⟩) (.lit 0), !b)
  | .orbs none none (some n), b => some (.bin .eq (.read ⟨.g,0⟩) (.lit n), b)
  | .orbs (some n) none none, b => some (.bin .lt (.read ⟨.g,0⟩) (.lit n), !b)
  | _, _ => none

private def holdsTest (r : Store) (t : Expr × Bool) := (t.1.eval r != 0) = t.2

private theorem requiredTest_sound (f : Guide.ConditionFormula) (events : FormulaEvents)
    (r : Store) (hr : events.regs = r.filter (·.1.bank == .g)) (b : Bool)
    (value : evalFormula events f = b) (t : Expr × Bool)
    (h : requiredTest f b = some t) : holdsTest r t := by
  induction f, b using requiredTest.induct <;> simp_all [requiredTest, evalFormula, Store.read_persistent] <;>
    subst_vars <;> simp [holdsTest, Expr.eval, truth] <;> split <;> simp_all <;> omega

/-- Two positive equalities cannot assign different values to the same term. -/
private def distinctValues : Expr × Bool → Expr × Bool → Bool
  | (.bin .eq x (.lit a), true), (.bin .eq y (.lit b), true) => x == y && a != b
  | _, _ => false

private theorem distinctValues_sound (r : Store) (x y : Expr × Bool)
    (hx : holdsTest r x) (hy : holdsTest r y) (h : distinctValues x y = true) : False := by
  unfold distinctValues at h
  split at h <;> simp_all [holdsTest, Expr.eval, truth]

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
private def formulaCards (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (names : NameMode) (actions : List Action) (atState : State) (atChoices : Choices)
    (guardOrder : Nat) : Option FormulaEvents := do
  let cards := (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList
  -- With no card references the event sets stay empty across every
  -- transfer. Keep the legality check without scanning for card matches.
  if cards.isEmpty then
    let _ ← replay p {names} actions
    return {}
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
  return events

/-- Read the globals at the guard from the independently checked interval start. -/
def formulaHistory (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (names : NameMode) (actions : List Action) (atState : State) (atChoices : Choices)
    (guardOrder : Nat) : Option FormulaEvents :=
  (formulaCards p c f names actions atState atChoices guardOrder).map fun events =>
    { events with regs := atState.regs.filter (·.1.bank == .g) }

/-- Compare a legal guard outcome and the declared value independently.
Agreement supplies a witness, disagreement refutes the whole declaration. -/
def checkFormulaObservation (p : Program) (c : Catalog) (n : Guide.Node) (expected value : Bool)
    (cert : Certificate) : Bool :=
  validProfile p cert.names && n.conditionFormula.any fun f =>
    (withHistory p {names := cert.names} {} cert.history).any fun (s,m) =>
      cert.actions == [.advance] && transition p s .advance == some cert.target &&
      (formulaGuards c n expected).any fun g =>
        g.matches s .advance m &&
        (formulaHistory p c f cert.names cert.history s m g.site.order).any fun events =>
          evalFormula events f == value

def checkFormulaWitness (p : Program) (c : Catalog) (n : Guide.Node) (expected : Bool) :=
  checkFormulaObservation p c n expected expected

private theorem anySome {α : Type} {o : Option α} {q : α → Bool} :
    o.any q = true ↔ ∃ x, o = some x ∧ q x = true := by
  cases o <;> simp

theorem checkFormulaObservation_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {expected value : Bool} {cert : Certificate} (h : checkFormulaObservation p c n expected value cert = true) :
    validProfile p cert.names = true ∧ ∃ f s m g events,
      n.conditionFormula = some f ∧
      withHistory p {names := cert.names} {} cert.history = some (s,m) ∧
      Reachable p {names := cert.names} s ∧
      cert.actions = [.advance] ∧ transition p s .advance = some cert.target ∧
      g ∈ formulaGuards c n expected ∧ g.matches s .advance m = true ∧
      formulaHistory p c f cert.names cert.history s m g.site.order = some events ∧
      evalFormula events f = value := by
  simp only [checkFormulaObservation, Bool.and_eq_true, anySome, Array.any_eq_true, beq_iff_eq] at h
  obtain ⟨profile,f,hf,⟨s,m⟩,hist,⟨acts,step⟩,i,hi,guard,events,recorded,value⟩ := h
  exact ⟨profile,f,s,m,(formulaGuards c n expected)[i],events,hf,hist,
    recorded_reachable (withHistory_sound hist),acts,step,Array.getElem_mem hi,guard,recorded,value⟩

/-- Every physical alternative must contradict the requested outcome. -/
def refuteFormula (c : Catalog) (n : Guide.Node) (b : Bool) : Bool :=
  n.conditionFormula.any fun f => (requiredTest f b).any fun t =>
    let guards := formulaGuards c n b
    !guards.isEmpty && guards.all fun g => g.site.branch.any fun u =>
      (u.1 == t.1 && u.2 != t.2) || distinctValues u t

/-- Even an arbitrary VM state cannot match a mapped guard and the requested
formula outcome at once. This includes every state reachable by legal transitions. -/
theorem refuteFormula_no_state {c : Catalog} {n : Guide.Node} {b : Bool}
    (h : refuteFormula c n b = true) {f : Guide.ConditionFormula} (hf : n.conditionFormula = some f)
    {g : CardSite} (hg : g ∈ formulaGuards c n b) {s : State} {m : Choices}
    (matched : g.matches s .advance m = true) (events : FormulaEvents)
    (regs : events.regs = s.regs.filter (·.1.bank == .g)) (value : evalFormula events f = b) : False := by
  simp only [refuteFormula, hf, Option.any_some, anySome, Bool.and_eq_true,
    Array.all_eq_true_iff_forall_mem, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨t,ht,_,all⟩ := h
  obtain ⟨u,hu,conflict⟩ := all g hg
  simp only [CardSite.matches, Observation.matches, hu, Option.all_some, Bool.and_eq_true, beq_iff_eq] at matched
  have taken : holdsTest s.regs u := matched.1.1.1.2
  have needed := requiredTest_sound f events s.regs regs b value t ht
  exact conflict.elim (fun ne => ne.2 (taken.symm.trans
    ((congrArg (fun e : Expr => e.eval s.regs != 0) ne.1).trans needed)))
    (distinctValues_sound s.regs u t taken needed)

theorem refuteFormula_sound {p : Program} {c : Catalog} {n : Guide.Node} {b : Bool}
    (h : refuteFormula c n b = true) (cert : Certificate) :
    ¬ checkFormulaWitness p c n b cert = true := by
  intro accepted
  obtain ⟨_,f,s,m,g,events,hf,_,_,_,_,hg,matched,recorded,value⟩ :=
    checkFormulaObservation_sound accepted
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp recorded
  exact refuteFormula_no_state h hf hg matched _ rfl value

private theorem count_mono {α : Type} {f g : α → Bool}
    (le : ∀ x, f x = true → g x = true) (xs : Array α) :
    xs.foldl (fun n x => if f x then n+1 else n) 0 ≤
    xs.foldl (fun n x => if g x then n+1 else n) 0 := by
  simp only [← Array.foldl_toList]
  suffices ∀ (l : List α) (a b : Nat), a ≤ b →
      l.foldl (fun n x => if f x then n+1 else n) a ≤
      l.foldl (fun n x => if g x then n+1 else n) b from this _ _ _ (Nat.le_refl _)
  intro l
  induction l <;> simp only [List.foldl]
  · exact fun _ _ h => h
  rename_i x _ ih
  intro a b h
  apply ih
  by_cases hx : f x <;> simp [hx, le, h]
  split <;> omega

/-- Upper and lower truth bounds. Negation swaps bounds, while threshold
groups count all possible or all mandatory votes respectively. -/
private def estimate (read : Nat → Option Int) (count : Int) (upper : Bool) :
    Guide.ConditionFormula → Bool
  | .picked _ | .observed _ => upper
  | .flag i => ((read i).map (· != 0)).getD upper
  | .orbs lo hi eq =>
    lo.all (fun m => (m : Int) ≤ count) && hi.all (fun m => count ≤ (m : Int)) &&
      eq.all (fun m => count == (m : Int))
  | .not f => !estimate read count (!upper) f
  | .all xs => xs.attach.all fun x =>
    have := Array.sizeOf_lt_of_mem x.property
    estimate read count upper x.val
  | .any xs => xs.attach.any fun x =>
    have := Array.sizeOf_lt_of_mem x.property
    estimate read count upper x.val
  | .atLeast k xs =>
    let votes := xs.attach.foldl (fun n x =>
      have := Array.sizeOf_lt_of_mem x.property
      if estimate read count upper x.val then n+1 else n) 0
    k ≤ votes

private theorem estimate_sound (events : FormulaEvents) (read : Nat → Option Int)
    (known : ∀ i v, read i = some v → events.regs.read ⟨.g,i⟩ = v)
    (count : Int) (hcount : events.regs.read ⟨.g,0⟩ = count)
    (f : Guide.ConditionFormula) (upper : Bool) :
    evalFormula events f = upper → estimate read count upper f = upper := by
  induction f using evalFormula.induct events generalizing upper <;>
    simp only [evalFormula, estimate, hcount]
  case case8 k xs ih =>
    cases upper <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    · exact fun h h' => h (Nat.le_trans h' (count_mono (fun x => by
        simpa only [Bool.not_eq_true, Bool.not_eq_false] using mt (ih x false)) xs.attach))
    · exact fun h => Nat.le_trans h (count_mono (fun x => ih x true) xs.attach)
  case case3 i => cases h : read i <;> simp [known, h]
  case case5 e ih => cases upper <;> simp <;> apply ih
  all_goals try simp only [imp_self, implies_true]
  all_goals rename_i xs ih
  all_goals cases upper <;> simp only [Array.all_eq_true, Array.any_eq_true, Bool.eq_false_iff, ne_eq, not_exists]
  · exact fun h h₂ => h fun i hi => (show estimate read count false xs.attach[i].val = true →
      evalFormula events xs.attach[i].val = true by simpa only [Bool.not_eq_false] using mt (ih xs.attach[i] false)) (h₂ i hi)
  · exact fun h i hi => ih _ true (h i hi)
  · exact fun h i hi => by
      simpa only [Bool.not_eq_true] using
        ih xs.attach[i] false (by simpa only [Bool.not_eq_true] using h i hi)
  · exact fun ⟨i,hi,v⟩ => ⟨i,hi,ih _ true v⟩

namespace FormulaArms

/-- The additional chapter guard can restrict a physical variant to the
positive outcome. Only that implication licenses a missing negative arm. -/
private def forced (z : CardSite) (e : Expr) : Bool :=
  match z.site.scope with
  | some (.bin .and (.bin .ne a (.lit 0)) _,true) => a == e
  | _ => false

private theorem forced_sound {z : CardSite} {e : Expr} {s : State} {m : Choices}
    (h : forced z e = true) (hit : z.matches s .advance m = true) : e.eval s.regs ≠ 0 := by
  unfold forced at h
  split at h <;> simp at h
  subst e
  rename_i eq
  intro zero
  simp [CardSite.matches,Observation.matches,eq,Expr.eval,zero,truth] at hit

private def arm (z : CardSite) (e : Expr) (b : Bool) (g : CardSite) :=
  decide (g = {z with id := g.id, site := {z.site with stage := g.site.stage, branch := some (e,b)}})

private def side (z : CardSite) (e : Expr) (b : Bool) (gs : Array CardSite) :=
  let localArms := gs.filter (·.site.cursor == z.site.cursor)
  (localArms.size == 1 || (localArms.isEmpty && !b && forced z e)) &&
    localArms.all (arm z e b)

private theorem side_sound {z : CardSite} {e : Expr} {b : Bool} {gs : Array CardSite}
    (ok : side z e b gs = true) {s : State} {m : Choices}
    (hit : z.matches s .advance m = true) :
    gs.any (·.matches s .advance m) = ((e.eval s.regs != 0) == b) := by
  have cur : s.cursor = some z.site.cursor := by
    simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
    exact hit.1.1.1.1.1.1
  simp only [side,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Array.all_eq_true_iff_forall_mem] at ok
  have spec : ∀ g ∈ gs.filter (·.site.cursor == z.site.cursor),
      g.matches s .advance m = ((e.eval s.regs != 0) == b) := by
    intro g hg
    have eq := of_decide_eq_true (ok.2 g hg)
    rw [eq]
    simp only [CardSite.matches,Observation.matches,Bool.and_eq_true] at hit
    simp [CardSite.matches,Observation.matches,hit.1.1.1.1,hit.1.1.2,hit.1.2,hit.2]
  apply Bool.eq_iff_iff.mpr
  rw [Array.any_eq_true']
  constructor
  · rintro ⟨g,hg,h⟩
    have same : z.site.cursor = g.site.cursor := by
      simp only [CardSite.matches,Observation.matches,cur,Bool.and_eq_true,beq_iff_eq,
        Option.some.injEq] at h
      exact h.1.1.1.1.1.1
    exact (spec g (Array.mem_filter.mpr ⟨hg,beq_iff_eq.mpr same.symm⟩)).symm.trans h
  · intro pass
    rcases ok.1 with one | ⟨⟨_,neg⟩,force⟩
    · let xs := gs.filter (·.site.cursor == z.site.cursor)
      have lt : 0 < xs.size := by simp [xs,one]
      have mem := Array.getElem_mem lt
      exact ⟨_,(Array.mem_filter.mp mem).1,(spec _ mem).trans pass⟩
    · simp [forced_sound force hit,show b = false by simpa using neg] at pass

/-- VM sources for predicates presented away from their test. Anchor these
independently of the guide so moving both children cannot change the test. -/
def source : Cursor → Cursor
  | ⟨1004,574⟩ | ⟨425,3⟩ | ⟨6425,3⟩ | ⟨426,4⟩ | ⟨6426,4⟩ => ⟨424,8⟩
  | ⟨423,302⟩ | ⟨6423,461⟩ => ⟨423,10⟩
  | ⟨421,151⟩ => ⟨421,159⟩
  | ⟨419,107⟩ => ⟨419,199⟩
  | ⟨6800,7486⟩ | ⟨6800,7502⟩ => ⟨6800,7485⟩
  | x => x

def project (x : Cursor) (e : Expr) : Option Expr :=
  match x with
  | ⟨7400,223⟩ => (conjuncts e)[1]?
  | ⟨424,376⟩ => (conjuncts e)[0]?
  | ⟨6800,7485⟩ => (conjuncts e)[0]?.bind fun a => (disjuncts a)[1]?
  | _ => some e

def inverted (x : Cursor) := x == ⟨7400,223⟩ || x == ⟨4505,340⟩

def check (p : Program) (c : Catalog) (n : Guide.Node) (z : CardSite) (e term : Expr) :=
  let x := source z.site.cursor
  Planner.guardAt p x e x.pc && project x e == some term &&
    side z term true (formulaGuards c n (!inverted x)) &&
    side z term false (formulaGuards c n (inverted x))

/-- Evaluate the cited VM test with the card's store. At a direct test
this is the actual next step. A projected arm tracks only its selected
subexpression. History-formula truth still requires independent replay. -/
theorem check_sound {p : Program} {c : Catalog} {n : Guide.Node} {z : CardSite} {e term : Expr}
    (ok : check p c n z e term = true) {s : State} {m : Choices}
    (hit : z.matches s .advance m = true) :
    let x := source z.site.cursor
    project x e = some term ∧
    (∃ d, x.pc+1 < d ∧ transition p {s with cursor := some x} .advance =
      some {s with cursor := some ⟨x.scene,if e.eval s.regs != 0 then x.pc+1 else d⟩}) ∧
    ∀ b, (formulaGuards c n b).any (·.matches s .advance m) =
      ((term.eval s.regs != 0) == (b != inverted x)) := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨guard,proj⟩,yes⟩,no⟩ := ok
  refine ⟨proj,Planner.guard_step guard rfl,?_⟩
  have pos := side_sound yes hit
  have neg := side_sound no hit
  intro b
  cases h : inverted (source z.site.cursor) <;> cases b <;> rw [h] at pos neg
  · exact neg
  · exact pos
  · exact pos
  · exact neg

/-- Staged outcomes, a short-circuit chain and arms with additional
choice prerequisites retain their existing witness checks. -/
private def separate (z : CardSite) : Bool :=
  match z.site.cursor with
  | ⟨6428,169⟩ | ⟨6428,1356⟩ => true
  | ⟨6430,pc⟩ => [431,603,692,861,944,1140,1304,1539,1609,1818].contains pc
  | ⟨1430,539⟩ | ⟨6418,230⟩ | ⟨1517,74⟩ => true
  | ⟨7400,223⟩ => z.site.stage == 0
  | _ => false

def invalid (p : Program) (c : Catalog) (n : Guide.Node) : Bool := Id.run do
  let parents := sitesFor c n.id
  -- Only physical conditions have a parent to partition. Synthetic
  -- formulas with child witnesses alone still use replay.
  if parents.isEmpty then return n.kind == "condition" || n.scriptPoints.isSome
  if parents.all separate then return false
  let yes := formulaGuards c n true
  let no := formulaGuards c n false
  let mapped := yes ++ no
  let some left := yes[0]? | return true
  let some right := no[0]? | return true
  unless left.id != right.id && yes.all (·.id == left.id) && no.all (·.id == right.id) &&
      mapped.size == ((children c n).flatMap (sitesFor c)).size do return true
  if mapped.any (fun g => !parents.any (·.site.cursor == g.site.cursor)) then
    return true
  for z in parents do
    let x := source z.site.cursor
    for loc in [z.site.cursor,x] do
      unless (p.fetch loc).map Instr.op == (Generated.program.fetch loc).map Instr.op do return true
    let some (.test e _) := (p.fetch x).map Instr.op | return true
    let some term := project x e | return true
    unless z.site.branch.isNone && z.site.action.isNone &&
        (c.conditionTests[n.id]?.getD #[]).contains (z.site,term) &&
        check p c n z e term do return true
  return false

end FormulaArms

namespace FormulaFork

/-- The guard's read set determines the quotient, independently of the
declaration. Unknown history and unrelated flags remain unconstrained. -/
private def readAt (keys : List Nat) (r : Store) (i : Nat) : Option Int :=
  if i ∈ keys then some (r.read ⟨.g,i⟩) else none

private def agrees (f : Guide.ConditionFormula) (e : Expr) (positive : Bool) :=
  let keys := 0 :: ((Solver.readSlots e).map (·.index)).eraseDups.filter (· != 0)
  keys.all Planner.bounded && Ending.readsOnly (Planner.allows keys) e &&
    (Planner.representatives keys).all fun r =>
      let expected := (e.eval r != 0) == positive
      estimate (readAt keys r) (r.read ⟨.g,0⟩) (!expected) f == expected

private theorem agrees_sound {f : Guide.ConditionFormula} {e : Expr} {positive : Bool}
    (ok : agrees f e positive = true) {s : State} {names : NameMode}
    (reach : Reachable Generated.program {names} s) (events : FormulaEvents)
    (regs : events.regs = s.regs.filter (·.1.bank == .g)) :
    evalFormula events f = ((e.eval s.regs != 0) == positive) := by
  simp only [agrees,Bool.and_eq_true] at ok
  obtain ⟨⟨bounds,reads⟩,table⟩ := ok
  obtain ⟨r,m,eq⟩ := Planner.cover reach bounds
  have eval : e.eval s.regs = e.eval r := by
    apply Ending.eval_eq_on_reads _ reads
    rintro ⟨bank,i⟩ h
    simp only [Planner.allows,Bool.and_eq_true,beq_iff_eq,List.contains_iff] at h
    rw [h.1]
    exact eq i h.2
  rw [eval]
  have predicted := eq_of_beq (List.all_eq_true.mp table r m)
  apply Classical.byContradiction
  intro wrong
  have opposite := Bool.eq_not_of_ne wrong
  apply wrong
  refine (opposite.trans (estimate_sound events _ ?_ _ ?_ f _ opposite).symm).trans predicted
  · intro i v h
    unfold readAt at h
    split at h <;> simp_all only [Option.some.injEq,reduceCtorEq,Store.read_persistent]
  · rw [regs,Store.read_persistent,eq 0 (by simp)]

private def branch (pos : Cursor) (e : Expr) (taken : Bool) : Observation :=
  {cursor := pos, branch := some (e,taken)}

private def plain (g : CardSite) : Bool := g.prior.isNone && g.excludedChoices.isEmpty

/-- Fallthrough selects the positive arm, except on inverted cards. A
short-circuit failure can occur at either physical test. -/
def arms (first last : Cursor) (a b : Expr) (passed : Bool) : Array Observation :=
  if passed then #[branch last b true]
  else if first = last then #[branch last b false]
  else #[branch first a false,branch last b false]

def check (p : Program) (c : Catalog) (n : Guide.Node) (f : Guide.ConditionFormula)
    (first last source : Cursor) (a b : Expr) (positive : Bool) :=
  let yes := formulaGuards c n positive
  let no := formulaGuards c n (!positive)
  yes.all plain && no.all plain &&
    decide (yes.map (·.site) = arms first last a b true) &&
    decide (no.map (·.site) = arms first last a b false) &&
    (if first = last then Planner.guardAt p source b source.pc && agrees f b positive
     else source == last && Planner.guardChain p first last a b && agrees f (.bin .and a b) positive)

/-- All histories, including histories absent from the corpus, select the
formula arm according to the VM. A projected predicate is evaluated
with the store at the card and the cursor at the cited test. This does
not assert that the execution at the card reaches the cited test. -/
theorem check_sound {p : Program} {c : Catalog} {n : Guide.Node} {f : Guide.ConditionFormula}
    {first last source : Cursor} {a b : Expr} {positive : Bool}
    (ok : check p c n f first last source a b positive = true)
    {s : State} {names : NameMode} (reach : Reachable Generated.program {names} s)
    (cur : s.cursor = some first) (events : FormulaEvents)
    (regs : events.regs = s.regs.filter (·.1.bank == .g)) :
    ∃ k t, replay p (if first = last then {s with cursor := some source} else s)
        (List.replicate k .advance) = some t ∧
      evalFormula events f = ((t.cursor == some ⟨source.scene,source.pc+1⟩) == positive) ∧
      (formulaGuards c n (evalFormula events f)).map (·.site) =
        arms first last a b (t.cursor == some ⟨source.scene,source.pc+1⟩) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,yes⟩,no⟩,path⟩ := ok
  suffices ∃ k t, replay p (if first = last then {s with cursor := some source} else s)
        (List.replicate k .advance) = some t ∧
      evalFormula events f = ((t.cursor == some ⟨source.scene,source.pc+1⟩) == positive) by
    obtain ⟨k,t,run,out⟩ := this
    refine ⟨k,t,run,out,?_⟩
    rw [out]
    cases (t.cursor == some ⟨source.scene,source.pc+1⟩) <;> simp [yes,no]
  split at path
  · subst first
    obtain ⟨test,table⟩ := Bool.and_eq_true_iff.mp path
    obtain ⟨d,lt,run⟩ := Planner.guard_step test (s := {s with cursor := some source}) rfl
    rw [agrees_sound table reach events regs]
    refine ⟨1,_,by simpa [replay] using run,?_⟩
    have ne : ((⟨source.scene,d⟩ : Cursor) == ⟨source.scene,source.pc+1⟩) = false := by simp [show d ≠ source.pc+1 by omega]
    dsimp only
    split <;> rename_i h <;> simp [h,ne]
    rw [show (b.eval s.regs != 0) = true by simpa using h]; simp
  · rename_i different
    simp only [Bool.and_eq_true,beq_iff_eq] at path
    obtain ⟨⟨rfl,chain⟩,table⟩ := path
    rw [if_neg different]
    obtain ⟨t,run,out⟩ := Planner.guardChain_sound chain cur
    exact ⟨_,t,run,by rw [agrees_sound table reach events regs,out]⟩

/-- Select the obligation from the shipped bytecode, not the formula or
the candidate program. Neither an added history term nor a changed guard
can turn a progress fork back into a corpus-only check. -/
private def progressTest (pos : Cursor) : Bool :=
  match (Generated.program.fetch pos).map Instr.op with
  | some (.test e _) =>
    let slots := Solver.readSlots e
    !slots.isEmpty && slots.all fun r => r.bank == .g && Planner.bounded r.index
  | _ => false

def invalid (p : Program) (c : Catalog) (n : Guide.Node) (f : Guide.ConditionFormula) : Bool := Id.run do
  let parents := sitesFor c n.id
  let yes := formulaGuards c n true
  unless parents.any (fun g => progressTest g.site.cursor) ||
      yes.any (fun g => progressTest g.site.cursor) ||
      (formulaGuards c n false).any (fun g => progressTest g.site.cursor) do
    return FormulaArms.invalid p c n
  let #[parent] := parents | return true
  let #[arm] := yes | return true
  let first := parent.site.cursor
  let last := arm.site.cursor
  let some (b,positive) := arm.site.branch | return true
  let some (.test a _) := (Generated.program.fetch first).map Instr.op | return true
  let mut source := last
  if let some g := (n.scriptPoints.bind (·[0]?)).bind (·.predicate) then
    let .ok sc := sceneId g.scene | return true
    let .ok loc := atLine Generated.program sc g.line | return true
    unless first == last && g.taken && g.conjunct.isNone && g.disjunct.isNone &&
        Planner.guardChain p first loc a b do return true
    source := loc
  for pos in [first,last,source] do
    unless (p.fetch pos).map Instr.op == (Generated.program.fetch pos).map Instr.op do return true
  return !check p c n f first last source a b positive

end FormulaFork

def refuteReachableFormula (p : Program) (c : Catalog) (n : Guide.Node) (b : Bool) : Bool :=
  refuteFormula c n b || n.conditionFormula.any fun f =>
    Progress.refutes p (formulaGuards c n b) fun w => estimate w.read w.count b f == b

theorem refuteReachableFormula_sound {p : Program} {c : Catalog} {n : Guide.Node} {b : Bool}
    (h : refuteReachableFormula p c n b = true) (cert : Certificate) :
    ¬ checkFormulaWitness p c n b cert = true := by
  intro accepted
  obtain ⟨_,f,s,m,g,events,hf,_,reach,_,_,hg,matched,recorded,value⟩ :=
    checkFormulaObservation_sound accepted
  simp only [refuteReachableFormula, hf, Option.any_some, Bool.or_eq_true] at h
  refine h.elim (fun localHit => refuteFormula_sound localHit cert accepted)
    (fun hit => Progress.refutes_sound hit reach hg matched ?_)
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some.mp recorded
  intro w cover
  apply beq_iff_eq.mpr
  refine estimate_sound _ _ ?_ _ ?_ _ _ value
  · exact fun i v hv => (Store.read_persistent _ i).trans (cover i v hv)
  · exact (Store.read_persistent _ 0).trans (cover 0 _ (by simp [Progress.Cell.read]))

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
  if FormulaFork.invalid p c n f then return #[]
  let sites := (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList.map (·.site.cursor)
  -- Refuted outcomes never enter Worklist or any subsequent entry pass.
  return (#[true,false].filter (!refuteReachableFormula p c n ·)).map fun b => {
    key := ("formulaWitness",s!"{n.id}/{b}")
    reportKey := ("conditionFormula",n.id)
    plans := (formulaGuards c n b).toList.map fun g => [g.site]
    covered := fun db =>
      let hits := hitsFor c n db
      (witnessed p c n b db hits).isSome || hits.any fun (row,outcome) =>
        evalFormula row.events f != outcome &&
          (extract db p row.hit).toOption.any (checkFormulaObservation p c n outcome (!outcome))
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
  if FormulaFork.invalid p c n f then
    return #[row "ERROR" "formula or mapped arms disagree with the VM tests" none]
  for b in [true,false] do
    if refuteReachableFormula p c n b then
      return #[row "ERROR" s!"no reachable state can satisfy the {b} formula witness at a mapped guard" none]
  let mut steps := 0
  for b in [true,false] do
    let some hit := witnessed p c n b db hits | return #[row "EVIDENCE_GAP" s!"no checked {b} witness" none]
    steps := steps + hit.stop
  return #[row "PASS" s!"replayed both outcomes and checked {hits.size} guard executions" (some steps)]

end Clannad.Verify
