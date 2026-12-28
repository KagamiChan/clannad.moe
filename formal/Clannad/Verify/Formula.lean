import Clannad.KotomiScore
import Clannad.FormulaParts
import Clannad.FormulaArchive
import Clannad.SkipCut
import Clannad.FreshFlag
import Clannad.PlannerEntry
import Clannad.Verify.Task
import Clannad.Verify.Progress

namespace Clannad.Verify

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
  let cards := FormulaTruth.references c f
  -- With no card references the event sets stay empty across every
  -- transfer. Keep the legality check without scanning for card matches.
  if cards.isEmpty then
    let _ ← replay p {names} actions
    return {}
  let mut events : FormulaEvents := {}
  let mut mem : Choices := {}
  let mut s : State := {names}
  for a in actions do
    events := FormulaTruth.record p cards s a mem events
    mem := recordChoice p mem s a
    s ← transition p s a
  return FormulaTruth.collect (FormulaTruth.earlier cards guardOrder) atState .advance atChoices events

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
subexpression. FormulaTruth checks the independent history at the arm. -/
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

end FormulaArms

namespace FormulaDispatch

private def opAt (p : Program) (x : Cursor) := (p.fetch x).map Instr.op

/-- Master uses two physical tests with a nontrivial system-menu call between them. -/
def chain (p : Program) (a b : Expr) :=
  opAt p ⟨1430,539⟩ == some (.test a 555) &&
  (opAt p ⟨1430,540⟩ matches some (.nar _)) &&
  opAt p ⟨1430,541⟩ == some (.call 9070 1) &&
  opAt p ⟨9070,1⟩ == some (.syscom false) &&
  opAt p ⟨9070,2⟩ == some (.syscom true) &&
  opAt p ⟨9070,3⟩ == some .ret &&
  opAt p ⟨1430,542⟩ == some (.test b 552)

private theorem advance (p : Program) (x : Cursor) (st : List Cursor) (r : Store) (sys : Bool) (n : NameMode) :
    transition p ⟨some x,st,r,sys,n⟩ .advance =
      (opAt p x).bind fun op => execute p ⟨some x,st,r,sys,n⟩ x op .advance := by
  cases h : p.fetch x <;> simp [transition,opAt,h]

theorem chain_sound {p : Program} {a b : Expr} (ok : chain p a b = true) (s : State) :
    ∃ k t, replay p {s with cursor := some ⟨1430,539⟩} (List.replicate k .advance) = some t ∧
      t.regs = s.regs ∧ t.stack = s.stack ∧
      t.cursor = some ⟨1430,if a.eval s.regs != 0 then
        if b.eval s.regs != 0 then 543 else 552 else 555⟩ := by
  simp only [chain,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨ha,hn⟩,hc⟩,h₁⟩,h₂⟩,hr⟩,hb⟩ := ok
  split at hn <;> try contradiction
  refine ⟨if a.eval s.regs != 0 then 7 else 1,?_⟩
  cases h : (a.eval s.regs != 0) <;> cases j : (b.eval s.regs != 0) <;>
    simp_all [List.replicate_succ,replay,advance,execute]


/-- A stage is selected by the physical test reached, not its polarity.
Projected tests can carry additional choice requirements on each side. -/
inductive Rule where
  | stage (outcome : Bool) (tested : Bool)
  | projected (term : Expr) (positive : Bool) (yes no : CardSite)
  | both (second : Expr)

private def bare (g : CardSite) := {g with id := ""}

private def localSide (gs : Array CardSite) (x : Cursor) :=
  (gs.filter (·.site.cursor == x)).map bare

private theorem localSide_sound (gs : Array CardSite) (s : State) (m : Choices)
    {x : Cursor} (cur : s.cursor = some x) :
    (localSide gs x).any (·.matches s .advance m) = gs.any (·.matches s .advance m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [localSide,Array.any_eq_true',Array.mem_map,Array.mem_filter,beq_iff_eq]
  refine ⟨fun ⟨_,⟨g,⟨mem,_⟩,eq⟩,h⟩ => ⟨g,mem,(show (bare g).matches s .advance m = true from eq.symm ▸ h)⟩,
    fun ⟨g,mem,h⟩ => ⟨bare g,⟨g,⟨mem,?_⟩,rfl⟩,h⟩⟩
  simp only [CardSite.matches,Observation.matches,cur,Bool.and_eq_true,beq_iff_eq,Option.some.injEq] at h
  exact h.1.1.1.1.1.1.symm

private def layout (z : CardSite) (e : Expr) (b : Bool) : Rule → Array CardSite
  | .stage value tested =>
    if b != value then #[] else
      #[{bare z with site := {z.site with
        stage := if tested then 3 else 2,
        branch := if tested then some (e,true) else none}}]
  | .projected term positive yes no =>
    #[{(if b then yes else no) with site := {z.site with branch := some (term,b == positive)}}]
  | .both second =>
    let inner := {bare z with site := {z.site with branch := some (second,b), scope := some (e,true)}}
    if b then #[inner] else #[{bare z with site := {z.site with branch := some (e,false)}},inner]

def check (p : Program) (c : Catalog) (n : Guide.Node) (z : CardSite) (e : Expr) (r : Rule) :=
  Planner.guardAt p z.site.cursor e z.site.cursor.pc &&
  z.site.branch.isNone &&
  (match r with
   | .stage _ tested => z.site.scope == some (e,true) || (!tested && z.site.scope == some (e,false))
   | .both second => z.site.cursor == ⟨1430,539⟩ && z.site.scope.isNone && chain p e second
   | .projected term _ _ _ => term == e || (conjuncts e).contains term || (disjuncts e).contains term) &&
  [true,false].all fun b => decide (localSide (formulaGuards c n b) z.site.cursor = layout z e b r)

def outcome (e : Expr) (s : State) : Rule → Bool
  | .stage value _ => value
  | .projected term positive _ _ => (term.eval s.regs != 0) == positive
  | .both second => e.eval s.regs != 0 && second.eval s.regs != 0

def eligible (s : State) (m : Choices) (b : Bool) : Rule → Bool
  | .projected _ _ yes no =>
    ({(if b then yes else no) with site := {cursor := s.cursor.getD ⟨0,0⟩}} : CardSite).matches s .advance m
  | _ => true

theorem check_sound {p : Program} {c : Catalog} {n : Guide.Node} {z : CardSite}
    {e : Expr} {r : Rule} (ok : check p c n z e r = true)
    {s : State} {m : Choices} (hit : z.matches s .advance m = true) :
    (∃ d, z.site.cursor.pc+1 < d ∧ transition p s .advance =
      some {s with cursor := some ⟨z.site.cursor.scene,
        if e.eval s.regs != 0 then z.site.cursor.pc+1 else d⟩}) ∧
    ∀ b, (formulaGuards c n b).any (·.matches s .advance m) =
      ((outcome e s r == b) && eligible s m b r) := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at ok
  have cur : s.cursor = some z.site.cursor := by
    simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
    exact hit.1.1.1.1.1.1
  refine ⟨Planner.guard_step ok.1.1.1 cur,fun b => ?_⟩
  rw [← localSide_sound _ _ _ cur,ok.2 b (by cases b <;> simp)]
  simp only [CardSite.matches,Observation.matches,Bool.and_eq_true] at hit
  cases r with
  | stage value tested =>
    cases tested <;> cases b <;> cases value <;>
      simp_all [layout,bare,CardSite.matches,Observation.matches,outcome,eligible]
  | projected term positive yes no =>
    cases b <;> cases positive <;>
      simp_all [layout,eligible,outcome,CardSite.matches,Observation.matches,Bool.and_assoc,show (Action.advance != Action.interrupt) = true from rfl]
  | both second =>
    cases b <;>
      simp_all [layout,bare,CardSite.matches,Observation.matches,outcome,eligible,
        show (Action.advance != Action.interrupt) = true from rfl] <;> cases (e.eval s.regs != 0) <;> simp

private def eqF (i : Nat) (v : Int) := Expr.bin .eq (.read ⟨.f,i⟩) (.lit v)
private def choice (x : Cursor) (i : Nat) (scope : Option (Expr × Bool) := none) : Observation :=
  {cursor := x,action := some (.choose i),scope}
private def school := some (eqF 410 1,false)
private def earlier := #[#[choice ⟨423,288⟩ 0 school,choice ⟨6423,434⟩ 0 school],#[choice ⟨6424,20⟩ 0]]
private def plain : CardSite := {id := "", site := {cursor := ⟨0,0⟩}}
private def prior (opts : Array Observation) := {plain with prior := some opts}

private def sameOp (p : Program) (x : Cursor) :=
  (opAt p x).isSome && opAt p x == opAt Generated.program x

/-- Compare the complete physical input of an atom, including the two
scoped variants of the last common-route prank menu. -/
private def atom (p : Program) (c : Catalog) (r : Guide.Ref) (os : Array Observation) :=
  decide ((sitesFor c r.nodeId).map bare = os.map fun o => {plain with site := o}) &&
    os.all fun o => sameOp p o.cursor && match o.action with
      | none => true
      | some (.choose i) => match opAt p o.cursor with
        | some (.menu _ opts) => decide (i < opts.size)
        | _ => false
      | _ => false

private def picks (p : Program) (c : Catalog) (fs : Array Guide.ConditionFormula)
    (os : Array (Array Observation)) :=
  fs.size == os.size && (fs.zip os).all fun
    | (.picked r,xs) => atom p c r xs
    | _ => false

private def prank (i : Nat) (x : Cursor) :=
  if x.scene == 1005 then
    #[choice x i (some (eqF 11 1,true)),
      choice x i (some (.bin .and (.bin .eq (eqF 11 1) (.lit 0)) (.bin .eq (eqF 320 4) (.lit 0)),true))]
  else #[choice x i (if x.scene ≤ 1003 then school else none)]

private def master (p : Program) (c : Catalog) : Guide.ConditionFormula → Bool
  | .all #[.atLeast 2 a,.atLeast 2 b,.atLeast 2 d,.atLeast 2 e,x,y,z] =>
    let menus : Array Cursor := #[⟨1001,0⟩,⟨1002,4⟩,⟨1003,31⟩,⟨1004,113⟩,⟨1005,41⟩,
      ⟨1006,12⟩,⟨1008,3⟩,⟨1009,13⟩]
    picks p c a (menus.map (prank 0)) &&
    picks p c b ((menus.filter fun x => x.scene != 1001 && x.scene != 1008).map (prank 1)) &&
    picks p c d ((menus.extract 2 5).map (prank 2)) &&
    picks p c e ((menus.filter fun x => x.scene ≥ 1004 && x.scene != 1006).map (prank 3)) &&
    picks p c #[x,y,z] #[#[choice ⟨1427,190⟩ 0],#[choice ⟨1009,0⟩ 0],#[choice ⟨1430,510⟩ 1]]
  | _ => false


private def recruits : Array (Nat × Nat) :=
  #[(550,826),(686,834),(872,835),(1069,827),(1166,832),(1327,833)]

private def selected := recruits.toList.map fun (pc,_) =>
  ({id := "",site := {cursor := ⟨6428,pc⟩}} : CardSite)

private def gate : CardSite := {id := "",site := {cursor := ⟨6428,1356⟩}}

private def cut : SkipCut.Cut where
  spans := ((recruits.toList.map fun (x : Nat × Nat) => x.1+1) ++ [250,899,904,1092,1059,1071,1091]).map
    (fun i => (6428,i,i)) ++ [(6428,1348,1356)]
  dispatch := ([(250,[0,1]),(899,[1]),(904,[0,1]),(1092,[1]),(1059,[0,1]),(1071,[1])] : List (Nat × List Int)).map
    fun (i,vs) => (⟨6428,i⟩,vs)

private def late : Fence where
  terminal c :=
    let sc := c.scene
    (sc == 6428 && (recruits.any (fun z => z.1+1 == c.pc) || 1348 ≤ c.pc)) ||
    sc == 444 || (1426 ≤ sc && sc ≤ 1518) || (6429 ≤ sc && sc ≤ 6514) ||
    sc == 6728 || sc == 6729 || sc == 7300
  helper sc := [1006,1008,1009,6900,9035,9054,9070,9074,9079,9600,9999].contains sc
  jumps := true

def recruitment (p : Program) :=
  SkipCut.check p cut selected gate && late.check p && recruits.all fun (pc,i) =>
    (p.fetch ⟨6428,pc⟩).map Instr.op == some (.set ⟨.f,i⟩ (.lit 1)) &&
    late.terminal ⟨6428,pc+1⟩

/-- Observations since the last title. Every transition is concrete and the
choice memory at each step is arbitrary. No step can cross another title. -/
inductive RecruitmentHistory (p : Program) : State → State → Bool → Prop where
  | nil (s) : RecruitmentHistory p s s false
  | cons {s u t a b} (m : Choices) (run : transition p s a = some u)
      (live : u.cursor.isSome = true) (tail : RecruitmentHistory p u t b) :
      RecruitmentHistory p s t (selected.any (·.matches s a m) || b)

variable {p : Program} {s t : State} {b : Bool}

private theorem unseen (h : RecruitmentHistory p s t b) (no : b = false) :
    SkipCut.Avoid p selected s t := by
  induction h with
  | nil => exact .refl _
  | cons m run _ _ ih =>
    simp only [Bool.or_eq_false_iff,List.any_eq_false] at no
    exact .cons run ⟨m,fun g hg => Bool.eq_false_iff.mpr (no.1 g hg)⟩ (ih no.2)

private theorem before (ok : recruitment p = true) (h : RecruitmentHistory p s t b)
    (early : ¬late.Trapped t) : ¬late.Trapped s ∧ b = false := by
  induction h with
  | nil => exact ⟨early,rfl⟩
  | @cons s u t a b m run live _ ih =>
    obtain ⟨outside,rfl⟩ := ih early
    simp only [recruitment,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,beq_iff_eq] at ok
    refine ⟨fun pre => (late.check_sound ok.1.2 pre (.act a run)).elim outside
      (fun eq => by simp [eq,title] at live),?_⟩
    simp [selected,CardSite.matches,Observation.matches,allowsHistory]
    intro i hi pos
    obtain ⟨op,inside⟩ := ok.2 _ (Array.getElem_mem hi)
    obtain ⟨ins,f,eq⟩ := Option.map_eq_some.mp op
    cases a <;> simp [transition,pos,f,eq,execute] at run
    exact (outside (late.trapped (by rw [← run]) inside)).elim

/-- Both scope variants use this partition. The early stage has seen no
recruitment, and every route into the late stage has seen at least one. -/
theorem recruitment_sound (ok : recruitment p = true) (idle : s.cursor = none)
    (h : RecruitmentHistory p s t b) :
    (t.cursor = some ⟨6428,169⟩ → b = false) ∧ (t.cursor = some ⟨6428,1356⟩ → b = true) := by
  refine ⟨fun pos => (before ok h (late.outside pos (by decide) (by decide))).2,fun pos => ?_⟩
  cases b <;> try rfl
  have blocked := SkipCut.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    idle (unseen h rfl) .advance {}
  simp [gate,CardSite.matches,Observation.matches,pos,allowsHistory] at blocked

private def lineup : Array (Nat × Nat) :=
  #[(431,826),(603,827),(692,831),(861,832),(944,833),(1304,828),(1609,834),(1818,835)]

private def invited (p : Program) (c : Catalog) (fs : Array Guide.ConditionFormula)
    (slots : Array Nat) :=
  fs.size == slots.size && (fs.zip slots).all fun
    | (.observed r,i) =>
      if i == 828 then atom p c r #[{cursor := ⟨6430,1304⟩,scope := some (eqF 828 1,true)}]
      else
        let x : Cursor := if i == 831 then ⟨6430,381⟩ else
          ⟨6428,((recruits.find? (·.2 == i)).getD (0,0)).1⟩
        opAt p x == some (.set ⟨.f,i⟩ (.lit 1)) && atom p c r #[{cursor := x}]
    | _ => false

private def finalScope : Option (Expr × Bool) :=
  let yes := fun e => Expr.bin .ne e (.lit 0)
  .some (Expr.bin .and (yes (.bin .and (yes (eqF 136 0)) (.bin .eq (eqF 144 1) (.lit 0))))
    (yes (eqF 146 1)),true)

def required (z : CardSite) : Bool :=
  match z.site.cursor with
  | ⟨6428,169⟩ | ⟨6428,1356⟩ => z.site.stage == 1
  | ⟨6430,i⟩ => z.site.stage == 3 && (i == 1539 || i == 1140 || lineup.any (·.1 == i))
  | ⟨1430,539⟩ | ⟨6418,230⟩ | ⟨7400,223⟩ => z.site.stage == 0
  | ⟨1517,74⟩ => z.site.stage == 4 && z.site.scope == finalScope
  | _ => false

/-- Derive obligations from physical parents. Stage labels are independent
of the guide's chosen positive child. The same F828 test also supplies an
earlier observation at the same instruction. -/
private def rule (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (parents : Array CardSite) (z : CardSite) (e : Expr) : Option Rule := do
  let pcs := parents.map (·.site.cursor.pc)
  let x := z.site.cursor
  guard (parents.all fun g => g.site.cursor.scene == x.scene && required g &&
    g.site.action.isNone && g.prior.isNone && !g.skipped && !g.fromSave &&
    g.excludedChoices == (if x.scene == 1517 then earlier else #[]))
  match x with
  | ⟨6428,i⟩ =>
    let .not (.any fs) := f | none
    guard (pcs == #[169,1356] && parents.all (·.site.scope == z.site.scope) &&
      invited p c fs (recruits.map Prod.snd))
    return .stage (i == 169) false
  | ⟨6430,_⟩ =>
    let .any fs := f | none
    let slots := #[826,831,833,828,834]
    guard (pcs == (lineup.map Prod.fst ++ #[1539,1140]) && invited p c fs slots)
    return .stage (slots.any (fun k => e == eqF k 1)) true
  | _ =>
    guard (parents.size == 1 && (x.scene == 1517 || z.site.scope.isNone))
    match x, f with
    | ⟨1430,539⟩, _ =>
      guard (master p c f && sameOp p ⟨1430,542⟩)
      let some (.test b _) := opAt p ⟨1430,542⟩ | none
      return .both b
    | ⟨7400,223⟩, .picked r =>
      let opts := #[choice ⟨6421,49⟩ 0 school]
      guard (atom p c r opts)
      return .projected (← (conjuncts e)[0]?) true (prior opts)
        {plain with excludedChoices := #[opts,#[choice ⟨6421,49⟩ 1 school]]}
    | ⟨6418,230⟩, .any #[a,.all #[b,.not d]] =>
      guard (picks p c #[a,b,d] #[#[choice ⟨4418,493⟩ 0],#[choice ⟨4418,417⟩ 0],#[choice ⟨416,481⟩ 0]])
      return .projected e true plain {prior #[choice ⟨4418,493⟩ 1] with skipped := true}
    | ⟨1517,74⟩, .any fs =>
      let opts := fun i => #[choice ⟨6425,425⟩ i]
      guard (picks p c fs (earlier.push (opts 0)))
      let arm := fun i => {prior (opts i) with excludedChoices := earlier}
      return .projected (← (disjuncts e)[2]?) false (arm 0) (arm 1)
    | _, _ => none

def valid (p : Program) (c : Catalog) (n : Guide.Node) (parents : Array CardSite) :=
  (!parents.any (·.site.cursor.scene == 6428) || recruitment p) &&
  n.conditionFormula.any fun f => parents.all fun z =>
    let x := z.site.cursor
    sameOp p x && match opAt p x with
    | some (.test e _) => (rule p c f parents z e).any fun r =>
      let term := if x.scene == 7400 then (conjuncts e).headD e else e
      (c.conditionTests[n.id]?.getD #[]).contains (z.site,term) && check p c n z e r
    | _ => false

end FormulaDispatch

namespace FormulaArms

def invalid (p : Program) (c : Catalog) (n : Guide.Node) : Bool := Id.run do
  let parents := sitesFor c n.id
  -- Only physical conditions have a parent to partition. Synthetic
  -- formulas with child witnesses alone still use replay.
  if parents.isEmpty then return n.kind == "condition" || n.scriptPoints.isSome
  let yes := formulaGuards c n true
  let no := formulaGuards c n false
  let mapped := yes ++ no
  let some left := yes[0]? | return true
  let some right := no[0]? | return true
  unless left.id != right.id && yes.all (·.id == left.id) && no.all (·.id == right.id) &&
      mapped.size == ((children c n).flatMap (sitesFor c)).size do return true
  if mapped.any (fun g => !parents.any (·.site.cursor == g.site.cursor)) then
    return true
  if parents.any FormulaDispatch.required then return !FormulaDispatch.valid p c n parents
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

def progress (c : Catalog) (n : Guide.Node) :=
  (sitesFor c n.id).any (fun g => progressTest g.site.cursor) ||
    (formulaGuards c n true).any (fun g => progressTest g.site.cursor) ||
    (formulaGuards c n false).any (fun g => progressTest g.site.cursor)

def invalid (p : Program) (c : Catalog) (n : Guide.Node) (f : Guide.ConditionFormula) : Bool := Id.run do
  unless progress c n do return FormulaArms.invalid p c n
  let parents := sitesFor c n.id
  let yes := formulaGuards c n true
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

namespace FormulaTruth

/-- Retain two projected test sites that would otherwise be compressed
as narration. The checker validates this graph against the input VM. -/
private def graph := Solver.buildGraph Generated.program
  #[{cursor := ⟨423,302⟩}, {cursor := ⟨6423,461⟩}]

/-- Precision hints only. The branch and observation operands are included
automatically. These extra F slots preserve correlations through detours. -/
private def extra : Cursor → List Nat
  | ⟨4505,340⟩ => [400]
  | ⟨418,168⟩ => [1]
  | ⟨420,116⟩ => [3,9,302,405]
  | ⟨6418,230⟩ | ⟨419,199⟩ | ⟨419,107⟩ | ⟨420,23⟩ => [3]
  | ⟨419,105⟩ | ⟨420,8⟩ | ⟨421,7⟩ | ⟨421,80⟩ => [3,405]
  | ⟨5424,172⟩ => [3,5,7]
  | ⟨423,256⟩ | ⟨424,376⟩ => [500,501,11,610,213,214,9]
  | ⟨422,221⟩ => [214]
  | ⟨423,7⟩ => [814]
  | ⟨424,518⟩ => [814,9,213,214]
  | ⟨1004,574⟩ | ⟨425,3⟩ | ⟨426,4⟩ => [9]
  | ⟨6430,431⟩ => [829]
  | ⟨6444,319⟩ => [17,18,24,26,11,9]
  | ⟨1517,74⟩ => [11,9]
  | _ => []

/-- Physical parents select the proof strategy independently of the formula. -/
inductive Method where
  | direct | april | skills | archive
  deriving DecidableEq

def method (c : Catalog) (n : Guide.Node) : Method :=
  match ((sitesFor c n.id)[0]?.map (·.site.cursor) : Option Cursor) with
  | some ⟨6800,_⟩ => .archive
  | some ⟨1430,539⟩ => .skills
  | some ⟨423,226⟩ => .april
  | _ => .direct

def required (c : Catalog) (n : Guide.Node) :=
  !FormulaFork.progress c n && !(sitesFor c n.id).isEmpty

def armsFor (c : Catalog) (n : Guide.Node) :=
  [true,false].flatMap fun b => (formulaGuards c n b).toList.map (·,b)

/-- Only the top-level points checklist claims a numeric Impression score.
Nested thresholds (e.g. skill groups) remain Boolean predicates. -/
def directQuery (c : Catalog) (n : Guide.Node) (f : Guide.ConditionFormula) :=
  let q := query c f (armsFor c n) ((sitesFor c n.id).toList.flatMap fun z => extra z.site.cursor)
  {q with counter := if f matches .atLeast .. then some ⟨.f,impressionCounter⟩ else none}

def certify (p : Program) (c : Catalog) (n : Guide.Node) (f : Guide.ConditionFormula) :=
  let arms := armsFor c n
  match method c n with
  | .archive => FormulaArchive.check p graph c f arms
  | .april => parts p graph c f arms false
  | .skills => parts p graph c f arms true
  | .direct => check p graph (directQuery c n f)

/-- The school archive is a claim about a session, starting with an empty
history and no saved meeting. Other formulas admit arbitrary title stores. -/
def Prefix (p : Program) (cards : List CardSite) (s : State) (m : Choices) (es : FormulaEvents) :
    Method → Prop
  | .archive => FormulaArchive.Session p cards s m es
  | _ => Run p cards s m es

theorem certify_sound {p : Program} {c : Catalog} {n : Guide.Node} {f : Guide.ConditionFormula}
    (ok : certify p c n f = true) {s : State} {m : Choices} {es : FormulaEvents}
    (run : Prefix p (references c f) s m es (method c n)) {b : Bool} {z : CardSite}
    (arm : z ∈ formulaGuards c n b) (hit : z.site.matches s .advance = true) :
    evalFormula {collect (earlier (references c f) z.site.order) s .advance m es with
      regs := s.regs.filter (·.1.bank == .g)} f = b := by
  have mem : (z,b) ∈ armsFor c n := List.mem_flatMap.mpr ⟨b,by cases b <;> simp,
    List.mem_map.mpr ⟨z,by simpa using arm,rfl⟩⟩
  cases h : method c n <;> simp only [Prefix,certify,h] at ok run
  · exact check_sound ok run mem hit
  · exact parts_sound ok run mem hit
  · exact parts_sound ok run mem hit
  · exact FormulaArchive.check_sound ok run mem hit

end FormulaTruth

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
  let row := finding "conditionFormula" n.id
  let some f := n.conditionFormula | do
    if n.kind == "condition" && (sitesFor c n.id).any FormulaDispatch.required then
      return #[row "ERROR" "missing formula at a staged or compound VM test" none]
    return #[]
  for (r,pick) in formulaRefs f do
    if let .error why := checkRefSection c r then return #[row "ERROR" why none]
    unless (sitesFor c r.nodeId).any (fun g => !pick || (g.site.action matches some (.choose _))) do
      return #[row "ERROR" s!"no matching event for {r.nodeId}" none]
  let hits := hitsFor c n db
  -- The guide's top-level point checklists also claim an exact score.
  -- Count an alternative group once, even when both paths were taken.
  if let .atLeast _ items := f then
    for (h,_) in hits do
      let points := FormulaTruth.points h.events items
      unless h.impression == points do
        return #[row "ERROR" s!"trace {h.hit.trace} step {h.hit.start} earned {h.impression} points, checklist gives {points}" (some h.hit.stop)]
  if let some (bad, outcome) := hits.find? (fun (h, outcome) => evalFormula h.events f != outcome) then
    let line := (p.fetch bad.cursor).map (·.line) |>.getD 0
    return #[row "ERROR" s!"trace {bad.hit.trace} step {bad.hit.start} seen{bad.cursor.scene}:{line} took {outcome}, formula returned {!outcome}" (some bad.hit.stop)]
  if FormulaFork.invalid p c n f then
    return #[row "ERROR" "formula or mapped arms disagree with the VM tests" none]
  if FormulaTruth.required c n && !FormulaTruth.certify p c n f then
    return #[row "ERROR" "history formula is not certified at the VM arms" none]
  if let .atLeast .. := f then
    unless KotomiScore.check p do
      return #[row "ERROR" "Impression score failed the VM frame, single-visit or gate certificate" none]
  for b in [true,false] do
    if refuteReachableFormula p c n b then
      return #[row "ERROR" s!"no reachable state can satisfy the {b} formula witness at a mapped guard" none]
  let mut steps := 0
  for b in [true,false] do
    let some hit := witnessed p c n b db hits | return #[row "EVIDENCE_GAP" s!"no checked {b} witness" none]
    steps := steps + hit.stop
  return #[row "PASS" s!"replayed both outcomes and checked {hits.size} guard executions" (some steps)]

end Clannad.Verify
