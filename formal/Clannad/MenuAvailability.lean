import Clannad.Verify.EventNecessity
import Clannad.Verify.Formula

namespace Clannad.Verify.MenuAvailability
open EventNecessity Solver

abbrev Guard := Expr × Bool

/-- The formula is tested before the current action. A return prompt is
compared only against other returns from the same room. -/
inductive Demand where
  | latest (sources : List (Cursor × Option Nat))
  | required
  | decision (test : Guard)
  | prompt (source : Cursor) (room : List Cursor) (gate : Option (Cursor × Guard))

structure Spec where
  goals : List Cursor
  scope : List Guard
  formula : Guide.ConditionFormula
  demand : Demand
  cards : List CardSite
  keys : List Nat

structure Log where
  hits : List (String × Bool) := []
  last : Option Cursor := none
  -- Previous numbered cursor paired with the newest serial.
  previous : Option (Cursor × Nat) := none
  arm : Option Bool := none
  deriving DecidableEq, Hashable, Inhabited

def Log.events (l : Log) : FormulaEvents :=
  {current := {picked := .ofList (l.hits.filterMap fun (id,b) => if b then some id else none)
               observed := .ofList (l.hits.map Prod.fst)}}

def remember (l : Log) (z : CardSite) : Log :=
  let key := (z.id,z.site.action matches some (.choose _))
  if l.hits.contains key then l else {l with hits := key :: l.hits}

def Demand.atSite (d : Demand) (c : Cursor) :=
  match d with
  | .prompt _ _ (some (pos,u)) => if pos == c then Demand.decision u else d
  | _ => d

def decideArm (d : Demand) (c : Cursor) (l : Log) (taken : Bool) : Log :=
  match d with
  | .prompt _ _ (some (pos,u)) =>
    if pos == c then {l with arm := some (taken == u.2)} else l
  | _ => l

def message (d : Demand) (c : Cursor) (serial : Nat) (l : Log) : Log :=
  match d with
  | .latest _ => {l with last := some c, previous := l.last.map (·,serial)}
  | .prompt src room _ => {l with last := if src == c || room.contains c then some c else none}
  | _ => l

def holds (get : Slot → Option Int) (x : Guard) :=
  (eval get x.1).map fun v => (v != 0) == x.2

def hit (get : Slot → Option Int) (c : Cursor) (a : Action) (z : CardSite) :=
  z.site.cursor == c && z.site.action.all (· == a) &&
    z.site.scope.all (fun x => holds get x == some true)

def record (q : Spec) (get : Slot → Option Int) (c : Cursor) (a : Action) (l : Log) :=
  q.cards.foldl (fun acc z => if hit get c a z then remember acc z else acc) l

def expected (d : Demand) (l : Log) (get : Slot → Option Int) (b : Bool) :=
  match d with
  | .latest sources => sources.any fun (c,silence) => match silence with
    | none => l.last == some c
    | some n => l.previous == some (c,n)
  | .required => b
  | .decision x => holds get x == some b
  | .prompt src room gate => (!room.isEmpty && !l.last.any room.contains) ||
      ((l.last == some src) == b && (gate.isNone || l.arm == some b))

structure Point where
  pos : Cursor
  stack : List Cursor := []
  vs : Values
  log : Log := {}
  deriving DecidableEq, Hashable, Inhabited

def safe (q : Spec) (x : Point) :=
  let get := read q.keys x.vs
  (x.pos.scene != 6800 && (!q.goals.contains x.pos || q.scope.any (fun g => holds get g == some false) ||
    expected (q.demand.atSite x.pos) x.log get (evalFormula x.log.events q.formula))) &&
  q.cards.all fun z => z.site.cursor != x.pos ||
    (z.site.branch.isNone && z.site.scope.all (fun g => (holds get g).isSome))

def successors (q : Spec) (x : Point) (op : Op) : List Point :=
  let c := x.pos
  let n := {x with pos := {c with pc := c.pc+1}}
  let get := read q.keys x.vs
  match op with
  | .test e pc =>
    let j := {x with pos := {c with pc}, log := decideArm q.demand c x.log false}
    let n := {n with log := decideArm q.demand c x.log true}
    match eval get e with
    | none => [n,j]
    | some v => [if v == 0 then j else n]
  | .go pc => [{x with pos := {c with pc}}]
  | .jump sc pc => [{x with pos := ⟨sc,pc⟩}]
  | .call sc pc => [{x with pos := ⟨sc,pc⟩, stack := n.pos :: x.stack}]
  | .ret => match x.stack with
    | [] => []
    | d::ds => [{x with pos := d, stack := ds}]
  | .returnmenu => []
  | .set k e => [{n with vs := write q.keys x.vs k (eval get e), log := record q get c .advance x.log}]
  | .menu k os => (List.range os.size).map fun i =>
      {n with vs := write q.keys x.vs k (some (Int.ofNat i)), log := record q get c (.choose i) x.log}
  | .dialog k | .nameCheck k .. => [{n with vs := write q.keys x.vs k none}]
  | .nar (some serial) => [{n with log := message q.demand c serial x.log}]
  | _ => [n]

def roots (p : Program) (q : Spec) : List Point :=
  p.entries.toList.map fun e => {pos := ⟨e.scene,0⟩,vs := Array.mkArray q.keys.length (some 0)}

def active (g : Graph) (live : Array Bool) (x : Point) :=
  hot live (g.vertex x.pos) || x.stack.any fun c => hot live (g.vertex c)

def expand (p : Program) (q : Spec) (x : Point) :=
  ((p.fetch x.pos).map fun i => successors q x i.op).getD []

abbrev Table := Std.HashSet Point

/-- Only memoize periodic checkpoints. Intermediate points remain in
the logical invariant even though the executable drops them. -/
def memo (x : Point) := x.pos.pc % 12 == 0

/-- Refuse vacuous prompt certificates when the declared source is
absent even in the over-approximation. Actual witnesses are still required. -/
private def witnessed (q : Spec) (x : Point) :=
  match q.demand with
  | .prompt src _ _ => x.log.last == some src && q.goals.contains x.pos
  | _ => true

def walk (p : Program) (g : Graph) (q : Spec) (live : Array Bool) :
    Nat → List Point → Table → Bool → Bool
  | 0, _, _, _ => false
  | _+1, [], _, found => found
  | n+1, x::xs, seen, found =>
    if memo x && (!active g live x || seen.contains x) then walk p g q live n xs seen found
    else if !safe q x then false
    else walk p g q live n (expand p q x ++ xs) (if memo x then seen.insert x else seen) (found || witnessed q x)

def check (p : Program) (g : Graph) (q : Spec) :=
  let goals := (q.goals.map g.vertex).toArray
  let live := predecessors g goals
  checkLive p g goals live && walk p g q live 5000000 (roots p q) {} false

variable {p : Program} {g : Graph} {q : Spec} {live : Array Bool}

/-- A successful traversal yields a post-fixpoint, independent of the
memoization policy and of the fuel used to bound malformed programs. -/
private theorem closed {n : Nat} {todo : List Point} {seen : Table} {found : Bool}
    (ok : walk p g q live n todo seen found = true) :
    ∃ P : Point → Prop, (∀ x ∈ todo, P x) ∧ ∀ x, P x → x ∈ seen ∨
      active g live x = false ∨ (safe q x = true ∧ ∀ y ∈ expand p q x, P y) := by
  induction n generalizing todo seen found
  · contradiction
  cases todo with
  | nil => exact ⟨fun _ => False,by simp,by simp⟩
  | cons x xs =>
    rename_i n ih
    rw [walk] at ok
    split at ok
    · rename_i skip
      obtain ⟨P,base,step⟩ := ih ok
      refine ⟨fun y => y = x ∨ P y,fun y hy => (List.mem_cons.mp hy).imp_right (base y),?_⟩
      rintro y (rfl|h)
      · simp [← Std.HashSet.mem_iff_contains] at skip
        exact skip.2.elim (fun a => .inr (.inl a)) (fun b => .inl b)
      · specialize step y h
        exact step.imp_right fun a => a.imp_right fun b => ⟨b.1,fun z hz => .inr (b.2 z hz)⟩
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨P,base,step⟩ := ih ok
    simp only [List.mem_append] at base
    simp at good
    refine ⟨fun y => y = x ∨ P y,fun y hy => (List.mem_cons.mp hy).imp_right (fun a => base y (.inr a)),?_⟩
    rintro y (rfl|h)
    · exact .inr (.inr ⟨good,fun z hz => .inr (base z (.inl hz))⟩)
    specialize step y h
    rcases step with mem | rest
    · split at mem
      · rcases Std.HashSet.mem_insert.mp mem with eq | old
        · cases eq_of_beq eq
          exact .inr (.inr ⟨good,fun z hz => .inr (base z (.inl hz))⟩)
        exact .inl old
      exact .inl mem
    exact .inr (rest.imp_right fun b => ⟨b.1,fun z hz => .inr (b.2 z hz)⟩)

def test (s : State) (g : Guard) := (g.1.eval s.regs != 0) == g.2

/-- Single play, starting with any persistent store and name profile.
Only current-play atoms enter the projection. The check refuses to cross
an archive load or rely on a prior-choice filter. -/
def observe (q : Spec) (s : State) (c : Cursor) (op : Op) (a : Action) (l : Log) :=
  match op with
  | .test e _ => decideArm q.demand c l (e.eval s.regs != 0)
  | .nar (some serial) => message q.demand c serial l
  | .menu .. | .set .. =>
    q.cards.foldl (fun acc (z : CardSite) => if z.site.matches s a then remember acc z else acc) l
  | _ => l

inductive Play (p : Program) (q : Spec) : State → Log → Prop where
  | start (e : Entry) (entry : e ∈ p.entries) (r : Store) (names : NameMode) :
      Play p q {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} {}
  | step {s t : State} {l : Log} {c : Cursor} {i : Instr} {a : Action} :
      Play p q s l → s.cursor = some c → p.fetch c = some i →
      transition p s a = some t → t.cursor.isSome = true →
      Play p q t (observe q s c i.op a l)

variable {x : Point} {s t : State} {a : Action} {l : Log}

private theorem known (agr : Agree q.keys x.vs s.regs) {u : Guard} {b : Bool}
    (h : holds (read q.keys x.vs) u = some b) : test s u = b := by
  obtain ⟨v,ev,rfl⟩ := Option.map_eq_some.mp h
  simp [test,eval_sound agr.2 ev]

private theorem recorded (ok : safe q x = true) (pos : s.cursor = some x.pos)
    (agr : Agree q.keys x.vs s.regs) (act : a ≠ .interrupt) :
    record q (read q.keys x.vs) x.pos a l =
      q.cards.foldl (fun acc (z : CardSite) => if z.site.matches s a then remember acc z else acc) l := by
  have agree : ∀ z ∈ q.cards, hit (read q.keys x.vs) x.pos a z = z.site.matches s a := by
    intro z mem
    have bound := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 z mem
    by_cases loc : z.site.cursor = x.pos
    · simp [loc] at bound
      have eq : z.site.scope.all (fun g => holds (read q.keys x.vs) g == some true) =
          z.site.scope.all (test s) := by
        cases h : z.site.scope <;> simp [h] at bound ⊢
        obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp bound.2
        simp [hb,known agr hb]
      simp [hit,Observation.matches,eq,pos,loc,bne_iff_ne.mpr act,bound.1]
      rfl
    · simp [hit,Observation.matches,pos,beq_eq_false_iff_ne.mpr loc,beq_eq_false_iff_ne.mpr (Ne.symm loc)]
  unfold record
  generalize q.cards = cs at agree ⊢
  clear ok
  induction cs generalizing l <;> simp_all

private def Models (q : Spec) (x : Point) (s : State) (l : Log) :=
  s.cursor = some x.pos ∧ s.stack = x.stack ∧ Agree q.keys x.vs s.regs ∧ x.log = l

private theorem simulate {o : Op} (m : Models q x s l) (ok : safe q x = true)
    (step : execute p s x.pos o a = some t) (stay : t.cursor.isSome = true) :
    ∃ y ∈ successors q x o, Models q y t (observe q s x.pos o a l) := by
  obtain ⟨pos,stack,agr,rfl⟩ := m
  revert stay
  apply execute_cases (motive := fun op act u => u.cursor.isSome = true →
    ∃ y ∈ successors q x op, Models q y u (observe q s x.pos op act x.log)) step
  all_goals intros; rename_i stay
  all_goals try contradiction
  all_goals try exact ⟨_,List.mem_singleton_self _,rfl,stack,agr,rfl⟩
  case set k e =>
    exact ⟨_,List.mem_singleton_self _,rfl,stack,write_ok agr k (fun _ => eval_sound agr.2),
      recorded ok pos agr (by decide)⟩
  case menuChoose k os i lt =>
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩,rfl,stack,write_ok agr k (by simp),
      recorded ok pos agr (by simp)⟩
  case test e j =>
    cases h : eval (read q.keys x.vs) e with
    | none =>
      by_cases b : e.eval s.regs = 0 <;> simp [successors,h,b,Models,stack,agr,observe,bne_iff_ne.mpr]
    | some v =>
      rw [eval_sound agr.2 h]
      by_cases b : v = 0 <;> simp [successors,h,b,Models,stack,agr,observe,eval_sound agr.2 h,bne_iff_ne.mpr]
  case call => exact ⟨_,List.mem_singleton_self _,rfl,by simp [stack],agr,rfl⟩
  case ret =>
    split at stay <;> try contradiction
    rename_i d ds eq
    simp [successors,← stack,eq,Models,agr,observe]
  case narAdvance => rename_i serial; cases serial <;> exact ⟨_,List.mem_singleton_self _,rfl,stack,agr,rfl⟩
  all_goals exact ⟨_,List.mem_singleton_self _,rfl,stack,write_ok agr _ (by simp),rfl⟩

def Valid (d : Demand) (s : State) (l : Log) (b : Bool) : Prop :=
  match d with
  | .latest sources => ∃ pair ∈ sources, match pair.2 with
    | none => l.last = some pair.1
    | some n => l.previous = some (pair.1,n)
  | .required => b = true
  | .decision u => test s u = b
  | .prompt src room gate => (room = [] ∨ ∃ c ∈ room, l.last = some c) →
      (l.last == some src) = b ∧ (gate = none ∨ l.arm = some b)

/-- Every entry, any starting G bank, and every finite prefix of a
concrete play. Scope and the decision are evaluated on the concrete VM. -/
theorem check_sound (ok : check p g q = true) (play : Play p q s l)
    {c : Cursor} (pos : s.cursor = some c) (goal : c ∈ q.goals)
    (scope : ∀ u ∈ q.scope, test s u = true) :
    Valid (q.demand.atSite c) s l (evalFormula l.events q.formula) := by
  let goals := (q.goals.map g.vertex).toArray
  let live := predecessors g goals
  have vm : checkLive p g goals live = true := (Bool.and_eq_true_iff.mp ok).1
  obtain ⟨P,base,step⟩ := closed (Bool.and_eq_true_iff.mp ok).2
  have admit : ∀ x s l, P x → Models q x s l → Dead g live s ∨
      ∃ y, Models q y s l ∧ safe q y = true ∧ ∀ z ∈ expand p q y, P z := by
    intro x u m hx models
    rcases step x hx with old | off | good
    · simp at old
    · left
      simp [active] at off
      rcases models with ⟨cur,stack,_⟩
      constructor
      · intro d h
        cases Option.some.inj (cur.symm.trans h)
        exact off.1
      · intro d hd
        rw [stack] at hd
        exact off.2 d hd
    exact .inr ⟨_,models,good⟩
  have inv : Dead g live s ∨
      ∃ y, Models q y s l ∧ safe q y = true ∧ ∀ z ∈ expand p q y, P z := by
    clear pos scope
    induction play with
    | start e entry r names =>
      apply admit _ _ _ (base _ (List.mem_map.mpr ⟨e,by simpa using entry,rfl⟩))
      refine ⟨rfl,rfl,⟨by simp,?_⟩,rfl⟩
      intro k v hit
      simp only [EventNecessity.read,Array.getElem?_mkArray] at hit
      split at hit <;> try contradiction
      rename_i bank
      split at hit <;> simp at hit
      subst v
      rw [Store.read,Store.lookupFilter r (·.bank == .g)]
      simp [beq_iff_eq.mp bank]
    | step _ loc fetch run stay ih =>
      rcases ih with dead | ⟨x,m,safe,cl⟩
      · exact .inl (dead_step vm dead (by simp [loc]) run)
      cases Option.some.inj (loc.symm.trans m.1)
      simp [transition,loc,fetch] at run
      obtain ⟨y,mem,model⟩ := simulate m safe run stay
      exact admit _ _ _ (cl y (by simpa [expand,fetch] using mem)) model
  rcases inv with dead | ⟨x,model,good,_⟩
  · have on := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp vm).1
      (g.vertex c) (by simp [goals]; exact ⟨c,goal,rfl⟩)
    simp [dead.1 c pos] at on
  obtain ⟨loc,_,agr,rfl⟩ := model
  cases Option.some.inj (pos.symm.trans loc)
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).1).2
  simp only [List.contains_iff_mem.mpr goal,Bool.not_true,Bool.false_or,Bool.or_eq_true,List.any_eq_true,beq_iff_eq] at h
  rcases h with ⟨u,mem,bad⟩ | want
  · have eq := known agr bad
    simp [scope u mem] at eq
  cases d : q.demand.atSite x.pos <;> simp [expected,Valid,d] at want ⊢
  · obtain ⟨a,b,mem,h⟩ := want
    exact ⟨a,b,mem,by cases b <;> exact eq_of_beq h⟩
  · exact want
  · exact known agr want
  · intro hit
    rcases want with miss | yes
    · rcases hit with zero | ⟨a,mem,src⟩ <;> simp_all
    exact yes

/-- Projection hints only. Missing register values explore both arms,
and may never discharge an unknown history or decision test. -/
private def slice (c : Cursor) : List Nat :=
  match c.scene with
  | 417 => [203,204,205,206]
  | 418 => [3,130,404,1]
  | 421 => [500,501,213,410,1110,9,610]
  | 5422 => [202,203,204]
  | 422 => [9,410,11,814,320,214,213,128]
  | 423 => if c.pc == 226 then [3,410] else [9,410,11,320]
  | 6423 => [9,410,11,320]
  | 1427 => [410,133,11,9,214]
  | 6428 => if c.pc >= 1369 then [17,18,22] else [630]
  | 424 => if c.pc == 65 then [213,410] else [410,306,307]
  | 5424 => if c.pc == 172 then [410,507] else [410,306,307]
  | 1517 => if c.pc == 64 then [136] else [136,126,410,320,9,11]
  | _ => []

/-- The backward live slice includes saved continuations. Within it, track the
last two numbered messages across all steps, including calls and returns. -/
def latestSpec (goal : Cursor) (scope : Option Guard) (sources : List (Cursor × Option Nat)) : Spec :=
  -- Projection hints only. In particular, track both sides of the April 21
  -- route split to distinguish the two scoped April 22 prompts.
  let keys := match goal.scene with
    | 417 => [203,205,206]
    | 422 => [1089,9,11,212,213,214,814,320,128]
    | 1427 => [133,1089]
    | 6428 => [1089,500,630,21]
    | _ => []
  let guards := scope.toList.flatMap fun (e,_) =>
    (readSlots e).filterMap fun k => if k.bank == .f then some k.index else none
  ⟨[goal],scope.toList,.all #[],.latest sources,[],(keys ++ guards).eraseDups⟩

theorem latest_sound {goal : Cursor} {scope : Option Guard} {sources : List (Cursor × Option Nat)}
    (ok : check p g (latestSpec goal scope sources))
    (play : Play p (latestSpec goal scope sources) s l)
    (pos : s.cursor = some goal) (sc : ∀ u ∈ scope.toList, test s u = true) :
    ∃ pair ∈ sources, match pair.2 with
      | none => l.last = some pair.1
      | some n => l.previous = some (pair.1,n) :=
  check_sound ok play pos (List.mem_singleton_self _) sc

private def historyOnly : Guide.ConditionFormula → Bool
  | .picked _ | .observed _ => true
  | .not f => historyOnly f
  | .all xs | .any xs => !xs.isEmpty && xs.attach.all fun x =>
      have := Array.sizeOf_lt_of_mem x.property
      historyOnly x.val
  | _ => false

def spec (c : Catalog) (goals : List Cursor) (scope : List Guard)
    (f : Guide.ConditionFormula) (d : Demand) : Spec :=
  let cards := (formulaRefs f).flatMap fun (r,_) => (sitesFor c r.nodeId).toList
  ⟨goals,scope,f,d,cards,1089 :: slice goals.head!⟩

def certify (p : Program) (g : Graph) (c : Catalog) (goals : List Cursor)
    (scope : List Guard) (f : Guide.ConditionFormula) (d : Demand := .required) :=
  !goals.isEmpty && historyOnly f &&
  (formulaRefs f).all (fun (r,pick) =>
    let cards := sitesFor c r.nodeId
    !cards.isEmpty && cards.all fun z =>
      z.id == r.nodeId && z.prior.isNone && z.excludedChoices.isEmpty &&
      match (p.fetch z.site.cursor).map Instr.op, z.site.action with
      | some (.menu _ opts), some (.choose i) => i < opts.size
      | some (.set ..), none => !pick
      | _ , _ => false) &&
    check p g (spec c goals scope f d)

theorem certify_sound {c : Catalog} {goals : List Cursor} {scope : List Guard}
    {f : Guide.ConditionFormula} {d : Demand}
    (ok : certify p g c goals scope f d = true)
    (play : Play p (spec c goals scope f d) s l)
    {pc : Cursor} (pos : s.cursor = some pc) (goal : pc ∈ goals)
    (sc : ∀ u ∈ scope, test s u = true) :
    Valid (d.atSite pc) s l (evalFormula l.events f) :=
  check_sound (Bool.and_eq_true_iff.mp ok).2 play pos goal sc

theorem exclusive_sound {c : Catalog} {goals : List Cursor} {scope : List Guard}
    {a b : Guide.ConditionFormula}
    (ok : certify p g c goals scope (.not (.all #[a,b])) = true)
    (play : Play p (spec c goals scope (.not (.all #[a,b])) .required) s l)
    {pc : Cursor} (pos : s.cursor = some pc) (goal : pc ∈ goals)
    (sc : ∀ u ∈ scope, test s u = true) :
    ¬(evalFormula l.events a = true ∧ evalFormula l.events b = true) := by
  have h := certify_sound ok play pos goal sc
  rintro ⟨ha,hb⟩
  change evalFormula l.events (.not (.all #[a,b])) = true at h
  have all : evalFormula l.events (.all #[a,b]) = true := by
    rw [evalFormula,Array.all_eq_true_iff_forall_mem]
    rintro ⟨x,hx⟩ _
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  rw [evalFormula,all] at h
  contradiction

/-- Rebuilding the scene index for a worker does not change any play.
Both the entry list and the executable instruction stream are identical. -/
def localIndex (p : Program) : Program := {p with sceneTable := p.sceneList}

theorem localIndex_play (h : Play p q s l) : Play (localIndex p) q s l := by
  induction h with
  | start e entry r names => exact Play.start (p := localIndex p) e entry r names
  | @step u v log c i act _ pos fetch step stay ih =>
    apply Play.step (a := act) ih pos (show (localIndex p).fetch c = some i from fetch) _ stay
    simp [transition,pos,fetch] at step
    simp [transition,pos,show (localIndex p).fetch c = some i from fetch]
    exact step
end Clannad.Verify.MenuAvailability
