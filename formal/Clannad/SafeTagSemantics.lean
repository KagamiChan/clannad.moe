import Clannad.RunMonitor
import Clannad.ChoiceHistory
import Clannad.MenuPartition

namespace Clannad.Verify.SafeTag

/-- Common ending presentations are finite unions of register cubes.
For separation we may forget an enclosing chapter guard but never a
disjunct. Keep ordinary conjunctions intact for MenuPartition. -/
def pieces : Expr → List Expr
  | .bin .or x y => pieces x ++ pieces y
  | .lit 0 => []
  | e => [e]

private theorem cover {e : Expr} {r : Store} (h : e.eval r ≠ 0) :
    ∃ x ∈ pieces e, x.eval r ≠ 0 := by
  induction e using pieces.induct
  all_goals rw [pieces] <;> simp [Expr.eval,truth] at *
  all_goals try assumption
  case case1 x y left right =>
    exact if hx : x.eval r = 0 then
      (right (h hx)).imp fun _ m => ⟨.inr m.1,m.2⟩
    else (left hx).imp fun _ m => ⟨.inl m.1,m.2⟩

private def inner : Expr → Expr
  | .bin .and (.bin .ne x (.lit 0)) _ => x
  | x => x

private theorem inner_ok {e : Expr} {r : Store} (h : e.eval r ≠ 0) : (inner e).eval r ≠ 0 := by
  unfold inner
  split <;> simp_all [Expr.eval,truth]

def apart (x y : Observation) : Bool :=
  x.cursor != y.cursor || MenuPartition.separate x y ||
    match x.scope,y.scope with
    | some (a,true),some (b,true) =>
      (pieces (inner a)).all fun u => (pieces (inner b)).all fun v =>
        MenuPartition.separate {x with scope := some (u,true)} {y with scope := some (v,true)}
    | _,_ => false

private theorem uniqueSite {x y : Observation} {s : State} {a : Action}
    (ok : apart x y) (hx : x.matches s a) (hy : y.matches s a) : False := by
  simp only [apart,Bool.or_eq_true] at ok
  rcases ok with (ne|sep)|hs
  · simp [Observation.matches] at hx hy <;> simp_all
  · exact MenuPartition.separate_sound sep hx hy
  split at hs <;> try contradiction
  rename_i e f he hf
  simp [Observation.matches,he,hf] at hx hy
  obtain ⟨u,hu,tu⟩ := cover (inner_ok hx.2)
  obtain ⟨v,hv,tv⟩ := cover (inner_ok hy.2)
  exact MenuPartition.separate_sound (s := s) (a := a) (b := a)
    (List.all_eq_true.mp (List.all_eq_true.mp hs u hu) v hv)
    (by simpa [Observation.matches] using And.intro hx.1 tu)
    (by simpa [Observation.matches] using And.intro hy.1 tv)

abbrev Row := String × Observation

/-- One family per section. A card may have several observations.
A wish is observed at the debit, even when play subsequently continues. -/
def partition (xs : List Row) :=
  xs.all fun x => xs.all fun y => x.1 == y.1 || apart x.2 y.2

theorem unique {xs : List Row} (ok : partition xs) {s : State} {a : Action}
    {x y : Row} (mx : x ∈ xs) (my : y ∈ xs)
    (hx : x.2.matches s a) (hy : y.2.matches s a) : x.1 = y.1 :=
  (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp ok x mx) y my)).elim
    eq_of_beq fun h => False.elim (uniqueSite h hx hy)

/-- Any executed step, including a restored state. An interruption itself
does not qualify. There is no assumption that a play reaches an ending. -/
def decode (xs : List Row) (s : State) (a : Action) :=
  (xs.find? (fun x => x.2.matches s a)).map Prod.fst

theorem decode_iff {xs : List Row} (ok : partition xs) (s : State) (a : Action) (k : String) :
    decode xs s a = some k ↔ ∃ o, (k,o) ∈ xs ∧ o.matches s a := by
  unfold decode
  cases f : xs.find? (fun x => x.2.matches s a) with
  | none => simp; exact fun o h => by simpa using List.find?_eq_none.mp f (k,o) h
  | some y =>
    simp
    have m := List.mem_of_find?_eq_some f
    have h := List.find?_some f
    exact ⟨fun eq => eq ▸ ⟨y.2,m,h⟩,fun ⟨_,mem,hit⟩ => unique ok m mem h hit⟩

/-- The answer bit starts false, so declining and bypassing agree. Track
F26 as well as F17/F18. The early basketball exit can enter 6429 even
on the Mei path, but cannot pass the practice test before the debit. -/
def mei (withMei : Bool) : RunMonitor.Spec where
  goal := if withMei then ⟨6729,114⟩ else ⟨6429,151⟩
  keys := [1089,17,18,26]
  update := fun h c _ i => if c == ⟨6426,679⟩ then {first := i == 0} else h
  accept := fun h => h.first == withMei

open EventNecessity
def accompanied : History → Bool
  | [] => false
  | (s,i)::xs => if s.cursor.getD default == ⟨6426,679⟩ then i == 0 else accompanied xs

private theorem tracked (b : Bool) (xs : History) :
    (RunMonitor.history (mei b) xs).first = accompanied xs := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    simp [RunMonitor.history,mei,accompanied,apply_ite] at * <;> split <;> simp_all

/-- Conditional on executing one of the two wish debits in a single
entry run, the companion answer is both necessary and sufficient. -/
theorem mei_iff {p g} (ok : ∀ b, RunMonitor.check p g (mei b))
    {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode) {xs s}
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (debit : ∃ b, s.cursor = some (mei b).goal) (b : Bool) :
    s.cursor = some (mei b).goal ↔ accompanied xs = b := by
  have atDebit (d : Bool) (pos : s.cursor = some (mei d).goal) : accompanied xs = d :=
    (tracked d xs).symm.trans (eq_of_beq (RunMonitor.check_sound (ok d) entry r names
      (by simp [mei]) run pos))
  exact ⟨atDebit b,fun h => debit.elim fun d hd => ((atDebit d hd).symm.trans h) ▸ hd⟩

/-- The low gate takes the complement of a strict comparison. The
full-balance gate tests equality, even on out-of-range input. -/
def orbTest (n : Int) (exactCount : Bool) : Expr :=
  .bin (if exactCount then .eq else .lt) (.read ⟨.g,0⟩) (.lit n)

theorem orb_iff (r : Store) (n : Int) (exactCount : Bool) :
    ((orbTest n exactCount).eval r != 0) = exactCount ↔
      if exactCount then r.read ⟨.g,0⟩ = n else n ≤ r.read ⟨.g,0⟩ := by
  cases exactCount <;> simp [orbTest,Expr.eval,truth]
  omega

structure Label where
  slot : String
  count : Option Int := none
  deriving Lean.FromJson, BEq, Inhabited

/-- The route checker independently proves the baseball roster/deficit
law. Read its resulting slot, including the enclosing gunfight scope. -/
private def arm (o : Observation) (k : Nat) (value : Int) (b : Bool) :=
  let e := Expr.bin .eq (.read ⟨.f,k⟩) (.lit value)
  o.scope == some (e,b) || o.scope.any fun (g,t) => t && match g with
    | .bin .and x y =>
      let term := Expr.bin (if b then .ne else .eq) e (.lit 0)
      x == term || y == term
    | _ => false

/-- These captions name an actual answer. The Kotomi detour tests F412
on the following day, so the answer register alone does not suffice. -/
structure Pick where
  slot : String
  menu : Cursor
  index : Nat
  goal : Cursor

def picks : List Pick :=
  [⟨"keepWatching",⟨4430,358⟩,0,⟨4904,1⟩⟩,
   ⟨"keepGoing",⟨4511,373⟩,1,⟨4800,104⟩⟩,
   ⟨"yell",⟨6511,387⟩,0,⟨6514,340⟩⟩,
   ⟨"letSleep",⟨5430,1537⟩,1,⟨5430,2670⟩⟩]

def Pick.monitor (x : Pick) : RunMonitor.Spec where
  goal := x.goal
  keys := [1089,412]
  update := fun h c _ i => if c == x.menu then {first := i == x.index} else h
  accept := (·.first)

/-- A location-only subtitle names the entire scoped observation.
Mechanical subtitles carry an additional checked localization slot. -/
def label (o : Observation) : Option Label := do
  match o.cursor with
  | ⟨6429,151⟩ => return ⟨"withoutMei",none⟩
  | ⟨6729,114⟩ => return ⟨"withMei",none⟩
  | ⟨7200,_⟩ => return ⟨"minimum",some 11⟩
  | ⟨6803,_⟩ => return ⟨"exact",some 13⟩
  | ⟨7400,5707⟩ => return ⟨"firstClear",none⟩
  | ⟨7400,5709⟩ => return ⟨"repeatClear",none⟩
  | ⟨1518,_⟩ =>
    if arm o 146 1 true then return ⟨"kiss",none⟩
    guard (arm o 146 1 false)
    if arm o 136 0 true then return ⟨"noEmbrace",none⟩
    guard (arm o 136 0 false)
    return ⟨"embrace",none⟩
  | ⟨9999,_⟩ => return ⟨"bothRecruits",none⟩
  | ⟨429,1651⟩ =>
    if arm o 851 1 true then return ⟨"fukoOnly",none⟩
    guard (arm o 851 2 true)
    return ⟨"yoshinoOnly",none⟩
  | ⟨429,670⟩ =>
    if arm o 0 0 true then return ⟨"skipCourtyard",none⟩
    guard (arm o 0 0 false)
    return ⟨"visitCourtyard",none⟩
  | ⟨6444,_⟩ => return ⟨if arm o 128 1 false then "noCarving" else "site",none⟩
  | ⟨444,76⟩ => return ⟨if o.action == some .advance then "presentation" else "site",none⟩
  | _ => return ⟨((picks.find? (·.goal == o.cursor)).map (·.slot)).getD "site",none⟩

def checkLabels (c : Catalog) (labels : Lean.RBMap String Label compare) : Except String Unit := do
  let mut total := 0
  for ch in c.chapters.values do
    let mut rows := []
    for n in ch.nodes do
      let wish := (ch.lightOutcomes.getD #[]).any (·.cardId == n.id)
      unless n.endingKind.isSome || wish do
        if n.endingMeta.isSome then throw s!"unexpected safe tag at {n.id}"
        continue
      let key := s!"node.{n.id}.safeTag"
      let some tag := labels.find? key | throw s!"missing {key}"
      let sites := sitesFor c n.id
      unless n.endingMeta.map (·.safeTagId) == some key && !sites.isEmpty &&
          sites.all (fun z => z.prior.isNone && z.excludedChoices.isEmpty &&
            label z.site == some tag) do throw s!"incorrect safe tag at {n.id}"
      rows := sites.toList.map (key,·.site) ++ rows
      total := total + 1
    unless partition rows do throw s!"overlapping ending qualifiers in {ch.sectionId}"
  unless total == labels.toList.length do throw "safe tag inventory mismatch"

def histories (p : Program) (g : Solver.Graph) (c : Catalog) : Bool := Id.run do
  unless picks.all (fun x => RunMonitor.check p g x.monitor) do return false
  for b in [false,true] do
    unless RunMonitor.check p g (mei b) do return false
    let slot := if b then "embrace" else "noEmbrace"
    let goals := c.nodes.values.toArray.flatMap fun n =>
      if n.endingMeta.isNone then #[] else
        (c.goals[n.id]?.getD #[]).filter fun o => (label o).any (·.slot == slot)
    unless !goals.isEmpty && ChoiceHistory.certify p g
        #[{cursor := ⟨6424,249⟩, action := some (.choose b.toNat)}] #[] (!b) goals do return false
  return true

end Clannad.Verify.SafeTag
