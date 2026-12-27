import Clannad.Verify.EventNecessity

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

namespace FormulaTruth
open Solver EventNecessity

/- The worklist is untrusted. Each retained point covers a concrete stack
and a projection of F. Unknown tests fork. The log is exact for every
referenced observation, so a possibly enabled arm must agree with it even
if the guide also imposes a prior-choice restriction. -/

/-- These are also the folds used by witness replay. Only earlier stages
at the guard instruction itself are visible to the formula. -/
def collect (cards : List CardSite) (s : State) (a : Action) (m : Choices) (es : FormulaEvents) :=
  cards.foldl (fun h z => if z.matches s a m then h.record z else h) es

def update (p : Program) (cards : List CardSite) (s : State) (a : Action) (m : Choices)
    (es : FormulaEvents) :=
  let h := collect cards s a m es
  match a,s.cursor with
  | .advance,some c =>
    let h := if schoolTransfer p c true then h.transfer true else h
    if schoolTransfer p c false then h.transfer false else h
  | _,_ => h

def record (p : Program) (xs : List CardSite) (s : State) (a : Action) (m : Choices)
    (es : FormulaEvents) :=
  update p xs s a m (if a matches .enter _ then es.onEnter else es)

def localOnly : Guide.ConditionFormula → Bool
  | .picked _ | .observed _ => true
  | .flag _ | .orbs .. => false
  | .not e => localOnly e
  | .all xs | .any xs | .atLeast _ xs =>
    xs.attach.all fun x => have := Array.sizeOf_lt_of_mem x.property; localOnly x.val

def Same (id : String) (u v : FormulaEventSet) :=
  u.observed.contains id = v.observed.contains id ∧ u.picked.contains id = v.picked.contains id

theorem local_eval (x : Guide.ConditionFormula) (a b : FormulaEvents)
    (same : ∀ r ∈ formulaRefs x, Same r.1.nodeId a.current b.current ∧
      Same r.1.nodeId a.loaded b.loaded) (h : localOnly x = true) :
    evalFormula a x = evalFormula b x := by
  induction x using evalFormula.induct a <;> simp only [localOnly] at h
  all_goals try contradiction
  case case1 r =>
    have t := same (r,true) (by simp [formulaRefs])
    simp [evalFormula,t.1.2,t.2.2]
  case case2 r =>
    have t := same (r,false) (by simp [formulaRefs])
    simp [evalFormula,t.1.1,t.2.1]
  case case5 ih => simp [evalFormula,ih (by simpa [formulaRefs] using same) h]
  all_goals
    rename_i xs ih
    have eq : ∀ i : {x // x ∈ xs}, evalFormula a i.val = evalFormula b i.val := by
      intro i
      apply ih i _ (Array.all_eq_true'.mp h i (by simp))
      intro r hr
      apply same
      rw [formulaRefs]
      exact List.mem_flatMap.mpr ⟨i,Array.mem_toList.mpr (by simp),hr⟩
    simp only [evalFormula,eq]

structure Query where
  formula : Guide.ConditionFormula
  cards : List CardSite
  arms : List (CardSite × Bool)
  keys : List Nat
  counter : Option Slot := none

private def scopeKeys (o : Observation) : List Nat :=
  (o.scope.toList ++ o.branch.toList).flatMap fun (guard, _) =>
    (Solver.readSlots guard).filterMap fun r => if r.bank == .f then some r.index else none

def references (c : Catalog) (f : Guide.ConditionFormula) :=
  (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList

def query (c : Catalog) (f : Guide.ConditionFormula) (arms : List (CardSite × Bool))
    (extra : List Nat := []) : Query :=
  let cards := references c f
  let keys := (cards ++ arms.map Prod.fst).flatMap fun z => scopeKeys z.site
  {formula := f, cards, arms, keys := (1089 :: extra ++ keys).eraseDups}

private abbrev Log := List (String × Bool)

private def events : Log → FormulaEventSet
  | [] => {}
  | (id,pick)::xs =>
    let es := events xs
    { observed := es.observed.insert id
      picked := if pick then es.picked.insert id else es.picked }

/-- Retry menus can fire the same card indefinitely. Store each pair
once, preserving membership in both sets used by the evaluator. -/
private def mark (z : CardSite) (l : Log) :=
  let item := (z.id,z.site.action matches some (.choose _))
  l.insert item

private theorem mem_log (l : Log) (id : String) :
    ((events l).observed.contains id = true ↔ ∃ b, (id,b) ∈ l) ∧
    ((events l).picked.contains id = true ↔ (id,true) ∈ l) := by
  induction l with
  | nil => simp [events]
  | cons x l ih =>
    rcases x with ⟨k,b⟩
    by_cases e : k = id
    · subst k; cases b <;> simp [events,Std.HashSet.contains_insert,ih.2]
    · cases b <;> simp [events,Std.HashSet.contains_insert,ih.1,ih.2,e,Ne.symm e]

private theorem mark_ok (z : CardSite) {u : FormulaEvents} {l : Log}
    (h : ∀ id, Same id u.current (events l)) (id : String) :
    Same id (u.record z).current (events (mark z l)) := by
  have mem (k : String) (b : Bool) :
      (k,b) ∈ mark z l ↔ (k,b) ∈ (z.id,z.site.action matches some (.choose _))::l := by
    simp [mark]
  have t := h id
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [(mem_log _ _).1]
    simp only [mem,← (mem_log _ _).1]
    simp [FormulaEvents.record,events,Std.HashSet.contains_insert,t.1]
  · apply Bool.eq_iff_iff.mpr
    rw [(mem_log _ _).2,mem,← (mem_log _ _).2]
    cases act : z.site.action with
    | none => simp [FormulaEvents.record,events,act,t.2]
    | some a => cases a <;> simp [FormulaEvents.record,events,act,t.2,Std.HashSet.contains_insert]

private structure Point where
  pc : Nat
  stack : List Nat := []
  regs : Values
  log : Log := []
  deriving DecidableEq, Inhabited, Hashable

private def holds (keys : List Nat) (f : Point) (unknown : Bool) (guard : Expr × Bool) :=
  match eval (read keys f.regs) guard.1 with
  | some v => (v != 0) == guard.2
  | none => unknown

/-- Unknown scope can trigger the obligation but cannot discharge it. -/
private def inScope (keys : List Nat) (s : Point) (pos : Cursor) (unknown : Bool)
    (o : Observation) : Bool :=
  o.cursor == pos && o.scope.all (holds keys s unknown) && o.branch.all (holds keys s unknown)

open Solver

private def note (q : Query) (f : Point) (pos : Cursor) (a : Action) (cards : List CardSite) :=
  cards.foldl (fun log z =>
    if inScope q.keys f pos false z.site && z.site.action.all (· == a) then
      mark z log
    else log) f.log

def earlier (cards : List CardSite) (order : Nat) :=
  cards.filter (·.site.order < order)

/-- Each top-level item earns one point, even if multiple alternatives match. -/
def points (ev : FormulaEvents) (items : Array Guide.ConditionFormula) : Int :=
  Int.ofNat (items.filter (evalFormula ev)).size

private def scoreOK (q : Query) (f : Point) (ev : FormulaEvents) :=
  match q.counter, q.formula with
  | some k, .atLeast _ xs => read q.keys f.regs k == some (points ev xs)
  | some _, _ => false
  | none, _ => true

private def safe (p : Program) (q : Query) (f : Point) (pos : Cursor) :=
  !schoolTransfer p pos false &&
  (q.cards.all fun z => !inScope q.keys f pos true z.site ||
    (inScope q.keys f pos false z.site && z.prior.isNone && z.excludedChoices.isEmpty)) &&
  q.arms.all fun (z,b) => !inScope q.keys f pos true z.site ||
    let ev : FormulaEvents := {current := events (note q f pos .advance (earlier q.cards z.site.order))}
    evalFormula ev q.formula == b && scoreOK q f ev

private def pick (q : Query) (f : Point) (pos : Cursor) (pc : Nat) (k : Slot) (i : Nat) :=
  { f with pc, regs := write q.keys f.regs k (some i), log := note q f pos (.choose i) q.cards }

private def successors (q : Query) (f : Point) (pos : Cursor) (pc dst : Nat) (o : Op) :
    List Point :=
  let fwd := {f with log := note q f pos .advance q.cards}
  let more := {fwd with pc}
  match o with
  | .set k e => [{more with regs := write q.keys f.regs k (eval (read q.keys f.regs) e)}]
  | .test e _ =>
    match eval (read q.keys f.regs) e with
    | none => [more,{fwd with pc := dst}]
    | some v => [if v == 0 then {fwd with pc := dst} else more]
  | .go _ | .jump .. => [{fwd with pc := dst}]
  | .call .. => [{fwd with pc := dst, stack := pc::f.stack}]
  | .ret => match f.stack with
    | [] => []
    | d::ds => [{fwd with pc := d,stack := ds,regs := write q.keys f.regs ⟨.f,1089⟩ none}]
  | .returnmenu => []
  | .dialog k => [{f with pc, regs := write q.keys f.regs k none, log := note q f pos (.answer true) q.cards},
                  {f with pc, regs := write q.keys f.regs k none, log := note q f pos (.answer false) q.cards}]
  | .nameCheck k .. => [{more with regs := write q.keys f.regs k none}]
  | .menu k os => (List.range os.size).map (pick q f pos pc k)
  | .nar _ | .event _ | .syscom _ => [more]

private def expand (g : Graph) (q : Query) (f : Point) :=
  match g.nodes[f.pc]? with
  | some n => successors q f n.pos n.next n.dest (normalize n.ins.op)
  | none => []

private def active (live : Array Bool) (f : Point) :=
  hot live f.pc || f.stack.any (hot live)

private def roots (p : Program) (g : Graph) (q : Query) : List Point :=
  p.entries.toList.map fun e => {pc := g.vertex ⟨e.scene,0⟩, regs := Array.mkArray q.keys.length (some 0)}

private abbrev Points := Std.HashSet Point

private def valid (p : Program) (g : Graph) (q : Query) (f : Point) :=
  (g.nodes[f.pc]?).all fun n => safe p q f n.pos

private def search (p : Program) (g : Graph) (q : Query) (live : Array Bool) :
    Option Points := Id.run do
  let mut todo := roots p g q
  let mut seen : Points := {}
  while !todo.isEmpty do
    let f::rest := todo | break
    todo := rest
    unless active live f do continue
    let (old,updated) := seen.containsThenInsert f
    seen := updated
    if old then continue
    if seen.size > 250000 || f.log.length > 32 then
      return none
    todo := expand g q f ++ todo
  return some seen

private def covered (live : Array Bool) (fs : Points) (f : Point) :=
  !active live f || fs.contains f

private def goals (g : Graph) (q : Query) := (q.arms.map fun z => g.vertex z.1.site.cursor).toArray

private def anchored (g : Graph) (q : Query) :=
  q.cards.all (fun z =>
    g.vertex z.site.cursor != g.vertex (next z.site.cursor)) &&
  q.arms.all fun (z,_) => (g.nodes[g.vertex z.site.cursor]?).any (·.pos == z.site.cursor)

private def closed (p : Program) (g : Graph) (q : Query) (live : Array Bool) (fs : Points) :=
  localOnly q.formula && checkLive p g (goals g q) live && anchored g q &&
  (roots p g q).all (covered live fs) &&
  fs.toList.all fun f => valid p g q f && (expand g q f).all (covered live fs)

def check (p : Program) (g : Graph) (q : Query) :=
  let live := predecessors g (goals g q)
  (search p g q live).any (closed p g q live)

variable {p : Program} {g : Graph} {q : Query} {live : Array Bool} {fs : Points}
  {s t : State} {c : Cursor} {a : Action} {es : FormulaEvents} {f : Point} {m : Choices}

/-- Arbitrary initial persistent data and name profile. The saved history
may come from any previous play. Returning to title ends this run. -/
inductive Run (p : Program) (cards : List CardSite) : State → Choices → FormulaEvents → Prop where
  | start (e : Entry) (entry : e ∈ p.entries) (names : NameMode) (r : Store)
      (mem : Choices) (h : FormulaEvents) :
      Run p cards {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)}
        {saved := mem.saved} h.onEnter
  | step {s t m h a} : Run p cards s m h → s.cursor.isSome = true →
      transition p s a = some t → t.cursor.isSome = true →
      Run p cards t (recordChoice p m s a) (update p cards s a m h)

private def Models (g : Graph) (q : Query) (f : Point) (es : FormulaEvents) (s : State) :=
  f.pc = g.vertex (s.cursor.getD default) ∧ f.stack = s.stack.map g.vertex ∧
  Agree q.keys f.regs s.regs ∧ (∀ id, Same id es.current (events f.log)) ∧ es.loaded = {}

private def Inv (g : Graph) (q : Query) (live : Array Bool) (fs : Points) (es : FormulaEvents) (s : State) :=
  Dead g live s ∨ ∃ f ∈ fs, Models g q f es s

private theorem admitPoint (h : covered live fs f = true) (m : Models g q f es s) :
    Inv g q live fs es s := by
  simp only [covered,active,Bool.or_eq_true,Bool.not_eq_true',Bool.or_eq_false_iff,
    ← Std.HashSet.mem_iff_contains] at h
  rcases h with ⟨off,back⟩ | mem
  · left
    rw [m.1] at off
    rw [m.2.1] at back
    constructor
    · intro d pos; simpa [pos] using off
    · intro d hd
      exact Bool.eq_false_iff.mpr fun on => Bool.eq_false_iff.mp back
        (List.any_eq_true.mpr ⟨_,List.mem_map.mpr ⟨d,hd,rfl⟩,on⟩)
  exact .inr ⟨_,mem,m⟩

private def actual (s : State) (x : Expr × Bool) :=
  (x.1.eval s.regs != 0) == x.2

private theorem bounds (m : Models g q f es s) (x : Option (Expr × Bool)) :
    (x.all (holds q.keys f false) = true → x.all (actual s) = true) ∧
    (x.all (actual s) = true → x.all (holds q.keys f true) = true) := by
  cases x with
  | none => simp
  | some pair =>
    cases h : eval (read q.keys f.regs) pair.1 with
    | none => simp [holds,h]
    | some v => simp [holds,h,actual,eval_sound m.2.2.1.2 h]

private theorem possible (model : Models g q f es s) (pos : s.cursor = some c)
    {z : CardSite} (hit : z.site.matches s a = true) : inScope q.keys f c true z.site = true := by
  simp only [Observation.matches,pos,Bool.and_eq_true,beq_iff_eq,
    Option.some.injEq] at hit
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr hit.1.1.1.1.symm,(bounds model _).2 hit.2⟩,(bounds model _).2 hit.1.2⟩

private theorem exact_hit (model : Models g q f es s) (pos : s.cursor = some c)
    (ok : safe p q f c = true) (z : CardSite) (hz : z ∈ q.cards) :
    z.matches s a m = (inScope q.keys f c false z.site && z.site.action.all (· == a)) ∨
      a = .interrupt := by
  by_cases int : a = .interrupt
  · exact Or.inr int
  left
  simp only [safe,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at ok
  have ok := ok.1.2 z hz
  by_cases yes : inScope q.keys f c true z.site = true
  · simp only [yes, Bool.true_eq_false,false_or,Option.isNone_iff_eq_none,
      Array.isEmpty_iff] at ok
    obtain ⟨⟨definite,noPrior⟩,noExcl⟩ := ok
    rw [definite]
    simp only [inScope,Bool.and_eq_true] at definite
    have b := (bounds model _).1 definite.2
    have sc := (bounds model _).1 definite.1.2
    have ni : (a != .interrupt) = true := by simp [int]
    unfold actual at b sc
    simp only [CardSite.matches,noExcl,noPrior]
    simp [CardSite.matches,Observation.matches,pos,beq_iff_eq.mp definite.1.1,
      ni,b,sc,noPrior,noExcl,allowsHistory]
  · have neg : z.matches s a m = false := Bool.eq_false_iff.mpr fun hit =>
      yes (possible model pos (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1)
    have no : inScope q.keys f c false z.site = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      simp only [inScope,Bool.and_eq_true] at yes h
      exact yes ⟨⟨h.1.1,(bounds model _).2 ((bounds model _).1 h.1.2)⟩,
        (bounds model _).2 ((bounds model _).1 h.2)⟩
    simp [neg,no]

private theorem collect_ok (model : Models g q f es s) (pos : s.cursor = some c)
    (ok : safe p q f c = true) (act : a ≠ .interrupt)
    (cards : List CardSite) (sub : cards ⊆ q.cards) :
    (∀ id, Same id (collect cards s a m es).current (events (note q f c a cards))) ∧
    (collect cards s a m es).loaded = {} := by
  unfold collect note
  generalize h : es = u
  generalize hl : f.log = l
  have cur : ∀ id, Same id u.current (events l) := by rw [← h,← hl]; exact model.2.2.2.1
  have load : u.loaded = {} := h ▸ model.2.2.2.2
  clear h hl
  induction cards generalizing u l with
  | nil => exact ⟨cur,load⟩
  | cons z zs ih =>
    simp only [List.foldl_cons,← (exact_hit (m := m) model pos ok z (sub (by simp))).resolve_right act]
    apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    · split
      · exact mark_ok z cur
      · exact cur
    · split <;> exact load

private theorem update_ok (model : Models g q f es s) (pos : s.cursor = some c)
    (ok : safe p q f c = true) (act : a ≠ .interrupt) :
    (∀ id, Same id (update p q.cards s a m es).current (events (note q f c a q.cards))) ∧
    (update p q.cards s a m es).loaded = {} := by
  have h := collect_ok (m := m) model pos ok act q.cards (by intro _ h; exact h)
  simp only [safe,Bool.and_eq_true,Bool.not_eq_true'] at ok
  have no := ok.1.1
  cases a <;> try exact h
  simp only [update,pos,no,Bool.false_eq_true,if_false]
  split <;> exact h

private def Closed (g : Graph) (q : Query) (live : Array Bool) (fs : Points) (f : Point)
    (c : Cursor) (o : Op) :=
  ∀ z ∈ successors q f c (g.vertex (next c)) (dest g c o) (normalize o), covered live fs z = true

private theorem branch_mem {e : Expr} {d : Nat} (model : Models g q f es s) :
    {f with pc := if e.eval s.regs != 0 then g.vertex (next c) else d
            log := note q f c .advance q.cards} ∈
      successors q f c (g.vertex (next c)) d (.test e 0) := by
  cases h : eval (read q.keys f.regs) e with
  | none => by_cases b : e.eval s.regs = 0 <;> simp [successors,h,b]
  | some v =>
    have eq := eval_sound model.2.2.1.2 h
    by_cases b : v = 0 <;> simp [successors,h,eq,b]

private theorem concrete {o : Op} (model : Models g q f es s) (pos : s.cursor = some c)
    (run : execute p s c o a = some t) (ok : safe p q f c = true)
    (closed : Closed g q live fs f c o) (stay : t.cursor.isSome = true) :
    Inv g q live fs (update p q.cards s a m es) t := by
  obtain ⟨stack,agree,_⟩ := model.2
  have obs := update_ok (m := m) (a := .advance) model pos ok (by decide)
  revert closed stay
  apply execute_cases (motive := fun op act v => Closed g q live fs f c op →
    v.cursor.isSome = true → Inv g q live fs (update p q.cards s act m es) v) run
  all_goals intros; rename_i cl st
  all_goals try contradiction
  all_goals try exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,agree,obs⟩
  case set k e =>
    exact admitPoint (cl _ (List.mem_singleton_self _))
      ⟨rfl,stack,write_ok agree k (fun _ => eval_sound agree.2),obs⟩
  case test e j =>
    have h := cl _ (branch_mem (c := c) (d := g.vertex ⟨c.scene,j⟩) (e := e) model)
    split <;> rename_i b <;> simp only [b,if_true,if_false] at h
    · exact admitPoint h ⟨rfl,stack,agree,obs⟩
    · exact admitPoint h ⟨rfl,stack,agree,obs⟩
  case call =>
    exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,by simp [stack,next],agree,obs⟩
  case ret =>
    split at st <;> try contradiction
    rename_i d ds eq
    rw [eq,List.map_cons] at stack
    simp only [Closed,normalize,successors,stack] at cl
    refine admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,rfl,?_,obs⟩
    let k : Slot := ⟨.f,1089⟩
    have w := write_ok (v := none) (n := s.regs.read k) agree k (by simp)
    refine ⟨w.1,fun j v hit => ?_⟩
    have eq := w.2 j v hit
    rw [Store.read_write] at eq
    split at eq
    · rename_i same; rw [same]; exact eq
    · exact eq
  case menuChoose k os i lt =>
    exact admitPoint (cl _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))
      ⟨rfl,stack,write_ok agree k (by simp),update_ok (m := m) (a := .choose i) model pos ok (by simp)⟩
  case dialog k b =>
    have h := update_ok (m := m) (a := .answer b) model pos ok (by simp)
    cases b
    · exact admitPoint (cl _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        ⟨rfl,stack,write_ok (n := truth false) (v := none) agree k (by simp),h⟩
    · exact admitPoint (cl _ (List.mem_cons_self ..)) ⟨rfl,stack,write_ok (n := truth true) (v := none) agree k (by simp),h⟩
  all_goals exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,write_ok agree _ (by simp),obs⟩

private theorem move (ok : checkLive p g (goals g q) live = true)
    (anchors : anchored g q = true) (inSet : f ∈ fs) (model : Models g q f es s)
    (good : valid p g q f = true) (cl : ∀ z ∈ expand g q f, covered live fs z = true)
    (inside : s.cursor.isSome = true) (step : transition p s a = some t)
    (stay : t.cursor.isSome = true) : Inv g q live fs (update p q.cards s a m es) t := by
  cases pos : s.cursor <;> simp [pos] at inside
  rename_i c
  cases fetch : p.fetch c <;> simp [transition,pos,fetch] at step
  rename_i i
  have pc : f.pc = g.vertex c := by simpa [pos] using model.1
  have line := checked ok fetch
  simp only [lineOK,Bool.and_eq_true,Bool.or_eq_true] at line
  rcases line.2 with quiet | node
  · have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp quiet).2
    have skip : collect q.cards s .advance m es = es := by
      have no : ∀ z ∈ q.cards, z.matches s .advance m = false := by
        intro z mem
        have diff := List.all_eq_true.mp (Bool.and_eq_true_iff.mp anchors).1 z mem
        have ne : c ≠ z.site.cursor := by
          rintro rfl
          simp [eq] at diff
        simp [CardSite.matches,Observation.matches,pos,ne]
      unfold collect
      generalize q.cards = xs at no ⊢
      induction xs with
      | nil => rfl
      | cons z zs ih =>
        simp only [List.foldl_cons,no z (by simp),Bool.false_eq_true,if_false]
        exact ih (fun w hw => no w (by simp [hw]))
    have same : Inv g q live fs es {s with cursor := some (next c)} :=
      .inr ⟨f,inSet,pc.trans eq,model.2⟩
    have unchanged : update p q.cards s .advance m es = es := by
      cases op : i.op <;> simp [stutter,op] at quiet
      all_goals simp [update,pos,skip,schoolTransfer,fetch,op]
    cases op : i.op <;> simp [stutter,op] at quiet
    all_goals cases a <;> simp [op,execute] at step <;> try (cases step; rw [unchanged]; exact same)
    simp [guard] at step
    split at step <;> cases step
    contradiction
  · cases get : g.nodes[g.vertex c]? <;> simp [get] at node
    obtain ⟨⟨⟨loc,op⟩,nx⟩,dst⟩ := node
    apply concrete model pos step _ _ stay
    · simpa only [valid,pc,get,loc,Option.all_some] using good
    · simpa only [expand,pc,get,loc,op,nx,dst,Closed] using cl

private theorem invariant (ok : closed p g q live fs = true) (run : Run p q.cards s m es) :
    Inv g q live fs es s := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  induction run with
  | start e entry names r mem h =>
    apply admitPoint (ok.1.2 _ (List.mem_map.mpr ⟨e,by simpa using entry,rfl⟩))
    refine ⟨rfl,rfl,⟨by simp,?_⟩,fun _ => ⟨rfl,rfl⟩,rfl⟩
    intro k v hit
    simp only [EventNecessity.read,Array.getElem?_mkArray] at hit
    split at hit <;> try contradiction
    rename_i bank
    split at hit <;> simp at hit
    subst v
    rw [Store.read,Store.lookupFilter r (·.bank == .g)]
    simp [beq_iff_eq.mp bank]
  | step _ inside step stay ih =>
    rcases ih with dead | ⟨z,mem,model⟩
    · exact .inl (dead_step ok.1.1.1.2 dead inside step)
    · exact move ok.1.1.1.2 ok.1.1.2 mem model (ok.2 z mem).1 (ok.2 z mem).2 inside step stay

/-- Both polarities use the actual observation and the exact replay fold,
including any earlier-stage observations on the same VM instruction. -/
theorem check_exact (ok : check p g q = true) (run : Run p q.cards s m es)
    {z : CardSite} {b : Bool} (arm : (z,b) ∈ q.arms) (hit : z.site.matches s .advance = true) :
    let ev : FormulaEvents := {collect (earlier q.cards z.site.order) s .advance m es with
      regs := s.regs.filter (·.1.bank == .g)}
    evalFormula ev q.formula = b ∧
    ∀ k n xs, q.counter = some k → q.formula = .atLeast n xs → s.regs.read k = points ev xs := by
  unfold check at ok
  generalize predecessors g (goals g q) = l at ok
  cases get : search p g q l <;> simp [get] at ok
  have inv := invariant ok run
  simp only [closed,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  have pos : s.cursor = some z.site.cursor := by
    simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq] at hit
    exact hit.1.1.1.1
  rcases inv with dead | ⟨w,mem,model⟩
  · have h := Array.all_eq_true'.mp (Bool.and_eq_true_iff.mp ok.1.1.1.2).1
      (g.vertex z.site.cursor) (by simp only [goals,Array.mem_toArray]; exact List.mem_map.mpr ⟨(z,b),arm,rfl⟩)
    simp [dead.1 _ pos] at h
  have atArm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok.1.1.2).2 _ arm
  cases node : g.nodes[g.vertex z.site.cursor]? <;> simp [node] at atArm
  have good : safe p q w z.site.cursor = true := by
    simpa [valid,model.1,pos,node,atArm] using (ok.2 w mem).1
  have val := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 _ arm
  simp only [possible model pos hit,Bool.not_true,Bool.false_or,beq_iff_eq] at val
  have agree := collect_ok (m := m) (a := .advance) model pos good (by decide)
    (earlier q.cards z.site.order) (fun _ h => (List.mem_filter.mp h).1)
  have localF := ok.1.1.1.1
  obtain ⟨truth,score⟩ := Bool.and_eq_true_iff.mp val
  refine ⟨(local_eval _ _ _ ?_ localF).trans (beq_iff_eq.mp truth), ?_⟩
  · exact fun _ _ => ⟨agree.1 _,by simp [Same,agree.2]⟩
  intro k n xs key shape
  simp only [scoreOK,key,shape,beq_iff_eq] at score
  rw [model.2.2.1.2 _ _ score]
  rw [shape,localOnly,Array.all_eq_true'] at localF
  unfold points
  congr 2
  apply Array.toList_inj.mp
  rw [Array.toList_filter,Array.toList_filter]
  symm
  apply List.filter_congr
  intro x hx
  exact local_eval x _ _ (fun _ _ => ⟨agree.1 _,by simp [Same,agree.2]⟩)
    (localF ⟨x,Array.mem_toList.mp hx⟩ (by simp))

theorem check_sound (ok : check p g q = true) (run : Run p q.cards s m es)
    {z : CardSite} {b : Bool} (arm : (z,b) ∈ q.arms) (hit : z.site.matches s .advance = true) :
    evalFormula {collect (earlier q.cards z.site.order) s .advance m es with
      regs := s.regs.filter (·.1.bank == .g)} q.formula = b :=
  (check_exact ok run arm hit).1

/-- A component may discard unrelated observations. Compare the physical
sites for each referenced ID, including every variant and scope. -/
def projects (cards : List CardSite) (q : Query) :=
  localOnly q.formula && (formulaRefs q.formula).all fun r =>
    decide (cards.filter (·.id == r.1.nodeId) = q.cards.filter (·.id == r.1.nodeId))

private theorem collect_filter (id : String) (xs : List CardSite) {u v : FormulaEvents}
    (h : Same id u.current v.current) :
    Same id (collect xs s a m u).current (collect (xs.filter (·.id == id)) s a m v).current := by
  induction xs generalizing u v with
  | nil => exact h
  | cons z xs ih =>
    by_cases k : z.id = id
    · simp only [collect,List.filter_cons,k,beq_self_eq_true,if_true,List.foldl_cons]
      apply ih
      split
      · simp only [Same,FormulaEvents.record]
        split <;> simp [Std.HashSet.contains_insert,h.1,h.2]
      · exact h
    · simp only [collect,List.filter_cons,beq_eq_false_iff_ne.mpr k,Bool.false_eq_true,
        if_false,List.foldl_cons]
      apply ih
      split
      · simp only [Same,FormulaEvents.record]
        split <;> simp [Std.HashSet.contains_insert,k,h.1,h.2]
      · exact h

private def Related (id : String) (u v : FormulaEvents) :=
  Same id u.current v.current ∧ Same id u.loaded v.loaded ∧ Same id u.saved v.saved

private theorem relates {xs ys : List CardSite} {id : String} {u v : FormulaEvents}
    (eq : xs.filter (·.id == id) = ys.filter (·.id == id)) (h : Related id u v) :
    Related id (update p xs s a m u) (update p ys s a m v) := by
  have left := collect_filter (s := s) (a := a) (m := m) id xs h.1
  rw [eq] at left
  have right := collect_filter (s := s) (a := a) (m := m) (u := v) (v := v) id ys ⟨rfl,rfl⟩
  have cur : Same id (collect xs s a m u).current (collect ys s a m v).current :=
    ⟨left.1.trans right.1.symm,left.2.trans right.2.symm⟩
  have other (zs : List CardSite) (e : FormulaEvents) :
      (collect zs s a m e).loaded = e.loaded ∧ (collect zs s a m e).saved = e.saved := by
    induction zs generalizing e with
    | nil => exact ⟨rfl,rfl⟩
    | cons z zs ih =>
      simp only [collect,List.foldl_cons]
      split
      · exact ih (e.record z)
      · exact ih e
  have t : Related id (collect xs s a m u) (collect ys s a m v) :=
    ⟨cur,by rw [(other xs u).1,(other ys v).1]; exact h.2.1,
      by rw [(other xs u).2,(other ys v).2]; exact h.2.2⟩
  unfold update
  split
  · split <;> split <;> first | exact t | exact ⟨t.1,t.2.1,t.1⟩ | exact ⟨t.1,t.2.2,t.2.2⟩ | exact ⟨t.1,t.1,t.1⟩
  · exact t

def testSite (c : Cursor) (guard : Expr) (scope : Option (Expr × Bool)) (b : Bool) : CardSite :=
  {id := "",site := {cursor := c, branch := some (guard,b),scope}}

def paired (c : Cursor) (guard : Expr) (scope : Option (Expr × Bool)) :=
  [true,false].map fun b => (testSite c guard scope b,b)

def away (cards : List CardSite) (c : Cursor) :=
  cards.all fun z => z.site.cursor != c

theorem collect_away {cards : List CardSite} (h : away cards c = true)
    (pos : s.cursor = some c) : collect cards s a m es = es := by
  induction cards with
  | nil => rfl
  | cons z xs ih =>
    simp [away] at h
    simp only [collect,List.foldl_cons]
    have no : z.matches s a m = false := by
      simp [CardSite.matches,Observation.matches,pos,Ne.symm h.1]
    rw [no,if_neg (by decide)]
    exact ih (by simpa [away] using h.2)

theorem earlier_away {cards : List CardSite} (h : away cards c = true)
    (pos : s.cursor = some c) (order : Nat) : collect (earlier cards order) s a m es = es := by
  apply collect_away _ pos
  exact List.all_eq_true.mpr fun z hz => List.all_eq_true.mp h z (List.mem_filter.mp hz).1

def component (p : Program) (g : Graph) (cards : List CardSite) (q : Query) :=
  projects cards q && check p g q && q.arms.all (fun z => away q.cards z.1.site.cursor)

theorem component_sound {cards : List CardSite} (ok : component p g cards q = true)
    (run : Run p cards s m es) {e : Expr} {sc : Option (Expr × Bool)}
    (arms : q.arms = paired c e sc) (pos : s.cursor = some c)
    (scope : sc.all (fun t => (t.1.eval s.regs != 0) == t.2) = true) :
    evalFormula es q.formula = (e.eval s.regs != 0) := by
  simp only [component,projects,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨ok,off⟩ := ok
  have sub : ∃ u, Run p q.cards s m u ∧ ∀ r ∈ formulaRefs q.formula, Related r.1.nodeId es u := by
    clear pos scope
    induction run with
    | start e entry names r mem h =>
      exact ⟨_,.start e entry names r mem h,fun _ _ => ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩⟩
    | step _ inside step stay ih =>
      obtain ⟨v,rr,agree⟩ := ih
      exact ⟨_,.step rr inside step stay,fun r hr => relates (ok.1.2 r hr) (agree r hr)⟩
  obtain ⟨u,path,rel⟩ := sub
  let b := e.eval s.regs != 0
  have arm : (testSite c e sc b,b) ∈ q.arms := by
    rw [arms]
    exact List.mem_map.mpr ⟨b,by cases b <;> simp,rfl⟩
  have hit : (testSite c e sc b).site.matches s .advance = true := by
    simp [testSite,Observation.matches,pos,b,scope]
  have h := check_sound ok.2 path arm hit
  rw [earlier_away (off _ arm) pos] at h
  refine Eq.trans (local_eval _ _ _ ?_ ok.1.1) h
  exact fun r hr => ⟨(rel r hr).1,(rel r hr).2.1⟩

end FormulaTruth
end Clannad.Verify
