import Clannad.AutoDag
import Clannad.RouteExclusion

namespace Clannad.Verify
def bypassChainSatisfied (causes : Guide.SkipCauses) (seen : Std.HashSet String) :
    Nat → String → Bool
  | 0, _ => false
  | fuel + 1, menuId =>
    match causes.causes[menuId]? with
    | none => false
    | some cause =>
      if cause.explicitBypasses.isNone then
        cause.entrances.all fun e => !seen.contains e.ref.nodeId
      else
        cause.bypasses.any fun b =>
          seen.contains b.nodeId &&
          match b.skipped with
          | none => true
          | some prev =>
            if seen.contains prev then true
            else bypassChainSatisfied causes seen fuel prev

namespace SkipBypass
open EventNecessity Solver
open RouteExclusion (put Agree put_sound)

structure Spec where
  menu : String
  causes : Guide.SkipCauses
  watch : List CardSite
  targets : List Observation
  keys : List Nat
  priorKeys : List Nat
  only : Bool := false
  blocked : List String := []

structure Point where
  pc : Nat
  stack : List Nat := []
  vs : Store := []
  history : MenuVisits := []
  seen : List String := []
  deriving DecidableEq, Hashable, Inhabited

def priorAt (q : Spec) (c : Cursor) :=
  q.watch.any fun z => z.prior.any fun os => os.any (·.cursor == c)

def log (q : Spec) (s : State) (a : Action) (xs : MenuVisits) (seen : List String) :=
  q.watch.foldl (fun ids z =>
    if z.matches s a {current := xs} then z.id :: ids else ids) seen

def view (c : Cursor) (x : Point) : State := {cursor := some c, regs := x.vs}

def snapshot (q : Spec) (x : Point) :=
  {x with vs := x.vs.filter (fun k => q.priorKeys.contains k.1.index)}

def note (c : Cursor) (q : Spec) (x : Point) (a : Action) :=
  let hist := match a with
    | .choose i => if priorAt q c then (view c (snapshot q x),i)::x.history else x.history
    | _ => x.history
  {x with history := hist, seen := log q (view c x) a x.history x.seen}

def known (c : Cursor) (x : Point) (o : Observation) :=
  o.cursor != c || (o.branch.all (fun t => (eval x.vs.lookup t.1).isSome) &&
    o.scope.all (fun t => (eval x.vs.lookup t.1).isSome))

def possible (x : Point) (t : Expr × Bool) :=
  (eval x.vs.lookup t.1).all fun v => (v != 0) == t.2

def mayHit (g : Graph) (x : Point) (o : Observation) :=
  x.pc == g.vertex o.cursor && o.branch.all (possible x) && o.scope.all (possible x)

def valid (q : Spec) (seen : List String) :=
  if q.only then !seen.contains q.menu
  else seen.contains q.menu || bypassChainSatisfied q.causes (.ofList seen) (q.causes.causes.size+1) q.menu

def separate (q : Spec) (seen : List String) :=
  !(seen.contains q.menu && q.blocked.any seen.contains)

/-- Project a menu snapshot only at the corresponding menu. -/
private def priorKnown (q : Spec) (x : Point) (c : Cursor) (o : Observation) :=
  o.cursor != c || known c (snapshot q x) o

private theorem priorKnown_eq (q : Spec) (x : Point) (c : Cursor) :
    priorKnown q x c = known c (snapshot q x) := by
  funext o
  simp [priorKnown,known,← Bool.or_assoc]

def safe (g : Graph) (q : Spec) (x : Point) :=
  (g.nodes[x.pc]?).all (fun n =>
    q.watch.all (fun z => known n.pos x z.site && z.prior.all (·.all (priorKnown q x n.pos)))) &&
    (!q.targets.any (mayHit g x) || valid q x.seen)

def successors (q : Spec) (x : Point) (c : Cursor) (pc dst : Nat) (op : Op) : List Point :=
  let n := {x with pc}
  match op with
  | .test e _ =>
    let y := note c q x .advance
    let j := {y with pc := dst}
    let more := {y with pc}
    match eval x.vs.lookup e with
    | none => [more,j]
    | some v => [if v == 0 then j else more]
  | .go _ => [{x with pc := dst}]
  | .jump .. => [{x with pc := dst}]
  | .call .. => [{x with pc := dst, stack := pc :: x.stack}]
  | .ret => match x.stack with
    | [] => []
    | d::ds => [{x with pc := d, stack := ds}]
  | .returnmenu => []
  | .set k e =>
    let v := if k.bank == .f && q.keys.contains k.index then eval x.vs.lookup e else none
    [{n with vs := put x.vs k v}]
  | .menu k os => (List.range os.size).map fun i =>
      {note c q x (.choose i) with pc, vs := put x.vs k (some i)}
  | .dialog k | .nameCheck k .. => [{n with vs := put x.vs k none}]
  | _ => [n]

def roots (g : Graph) (p : Program) (q : Spec) : List Point :=
  p.entries.toList.map fun e => {pc := g.vertex ⟨e.scene,0⟩,vs := q.keys.map fun i => (⟨.f,i⟩,0)}

def active (_g : Graph) (live : Array Bool) (x : Point) :=
  hot live x.pc || x.stack.any (hot live)

def expand (g : Graph) (q : Spec) (x : Point) :=
  ((g.nodes[x.pc]?).map fun n => successors q x n.pos n.next n.dest (normalize n.ins.op)).getD []

abbrev Table := Std.HashSet Point

/-- Only memoize periodic checkpoints. Intermediate points remain in
the logical invariant even though the executable drops them. -/
def memo (x : Point) := x.pc % 2 == 0

def early (g : Graph) (q : Spec) (watch : Array Bool) (x : Point) :=
  (!active g watch x && valid q x.seen) ||
  (!q.only && q.blocked.isEmpty && x.seen.contains q.menu)

def walk (g : Graph) (q : Spec) (live watch : Array Bool) :
    Nat → List Point → Table → List String → Bool
  | 0, _, _, _ => false
  | _+1, [], _, pending => pending.isEmpty
  | n+1, x::xs, seen, pending =>
    if !separate q x.seen then false else
    let pending := if pending.isEmpty then [] else pending.filter (!x.seen.contains ·)
    if early g q watch x || memo x && (!active g live x || seen.contains x) then
      walk g q live watch n xs seen pending
    else if !safe g q x then false
    else walk g q live watch n (expand g q x ++ xs) (if memo x then seen.insert x else seen) pending

def watched (g : Graph) (q : Spec) := (q.watch.map fun z => g.vertex z.site.cursor).toArray

def shape (p : Program) (z : CardSite) :=
  !z.fromSave && z.excludedChoices.isEmpty && ((p.fetch z.site.cursor).map Instr.op matches
    some (.test ..) | some (.menu ..))

/-- Validate the compressed layout once. Each query need only check
closure of its two backward slices on the retained vertices. -/
def layout (p : Program) (g : Graph) :=
  checkLive p g #[] (Array.mkArray (g.nodes.size+1) true)

def mask (g : Graph) (goals : Array Nat) (live : Array Bool) :=
  goals.all (hot live) && (List.range g.nodes.size).all fun i =>
    hot live i || g.nodes[i]?.any fun n =>
      match normalize n.ins.op with
      | .call .. | .test .. => !hot live n.next && !hot live n.dest
      | .go .. | .jump .. => !hot live n.dest
      | .ret | .returnmenu => true
      | _ => !hot live n.next

def check (p : Program) (g : Graph) (q : Spec) :=
  let ws := watched g q
  let goals := ws ++ (q.targets.map (fun o => g.vertex o.cursor)).toArray
  let live := predecessors g goals
  let watch := predecessors g ws
  q.watch.all (shape p) && mask g goals live && mask g ws watch &&
    walk g q live watch 3000000 (roots g p q) {} q.blocked

def watchIds (cs : Guide.SkipCauses) : Nat → String → List String
  | 0, _ => []
  | n+1, id =>
    match cs.causes[id]? with
    | none => []
    | some cause =>
      if cause.explicitBypasses.isNone then cause.entrances.toList.map (·.ref.nodeId)
      else cause.bypasses.toList.flatMap fun b =>
        b.nodeId :: b.skipped.toList.flatMap fun prev => prev :: watchIds cs n prev

def keysFor (o : Observation) :=
  (o.scope.toList ++ o.branch.toList).flatMap fun t =>
    (readSlots t.1).filterMap fun k => if k.bank == .f then some k.index else none

/-- Precision hints only. A missing register forks both ways at an unknown test. -/
def extra : Cursor → List Nat
  | ⟨416,481⟩ => [6,300,0]
  | ⟨417,782⟩ => [203,204]
  | ⟨4418,493⟩ => [3,405]
  | ⟨2419,41⟩ => [9,208,210]
  | ⟨7100,96⟩ => [410]
  | ⟨6421,49⟩ => [9,320,11]
  | ⟨6422,45⟩ => [202,203,204,201,11,9,405,3]
  | ⟨5422,15⟩ => [214,213,610,405,9,3]
  | ⟨1003,26⟩ => [819,405,9,215]
  | ⟨423,482⟩ => [11,838,405,9,213,214,218,208,3]
  | ⟨425,204⟩ => [214,218,215,213,9]
  | ⟨1004,107⟩ => [405]
  | ⟨6428,1369⟩ => [22]
  | _ => []

/-- Check the strict prefix of *every* school save. Once copied into
the loaded history it is immutable, regardless of which later branch reads it. -/
def saves (p : Program) :=
  p.sceneList.flatMap fun sc => if sc.id != 6514 then [] else
    (List.range sc.code.size).filterMap fun pc =>
      if schoolTransfer p ⟨6514,pc⟩ true then some ({cursor := ⟨6514,pc⟩} : Observation) else none

def covers (p : Program) (q : Spec) :=
  GlobalInvariants.checkProgramAt p (fun sc pc i =>
    sc != 6514 || i.line != 738 || i.op != .set ⟨.g,63⟩ (.read ⟨.f,833⟩) ||
      q.targets.contains {cursor := ⟨sc,pc⟩}) (fun _ _ _ => true)

def certify (p : Program) (g : Graph) (c : Catalog) (cs : Guide.SkipCauses)
    (menu : String) (nodes : Array Guide.Node) (only saved : Bool) :=
  let ids := if only then [menu] else (menu :: watchIds cs (cs.causes.size+1) menu).eraseDups
  let watch := ids.flatMap fun id => (sitesFor c id).toList
  let targets := (if saved then saves p else []) ++
    nodes.toList.flatMap fun n => (sitesFor c n.id).toList.map (·.site)
  let priorKeys := (watch.flatMap fun z =>
    z.prior.toList.flatMap fun os => os.toList.flatMap keysFor).eraseDups
  let keys := ((sitesFor c menu).toList.flatMap (fun z => extra z.site.cursor) ++
    priorKeys ++ watch.flatMap (fun z => keysFor z.site) ++
    (if only then targets.flatMap keysFor else [])).eraseDups
  let blocked := if only then [] else cs.causes[menu]?.toList.flatMap fun ca =>
    ca.bypasses.toList.map (·.nodeId)
  let q : Spec := {menu,priorKeys,causes := cs,watch,targets,keys,only,blocked}
  ids.all (fun id => !(sitesFor c id).isEmpty) &&
    nodes.all (fun n => !(sitesFor c n.id).isEmpty) &&
    (!saved || (!(saves p).isEmpty && covers p q)) && !targets.isEmpty && check p g q

variable {p : Program} {g : Graph} {q : Spec} {live watch : Array Bool}
  {x : Point} {s t : State} {xs : MenuVisits} {ids : List String} {a : Action} {c : Cursor}

private theorem closed {n : Nat} {todo : List Point} {seen : Table} {pending : List String}
    (ok : walk g q live watch n todo seen pending = true) :
    ∃ P : Point → Prop, (∀ x ∈ todo, P x) ∧ ∀ x, P x → separate q x.seen = true ∧
      (x ∈ seen ∨ early g q watch x = true ∨ active g live x = false ∨
        (safe g q x = true ∧ ∀ y ∈ expand g q x, P y)) := by
  induction n generalizing todo seen pending
  · contradiction
  cases todo with
  | nil => exact ⟨fun _ => False,by simp,by simp⟩
  | cons x xs =>
    rename_i n ih
    rw [walk] at ok
    split at ok <;> try contradiction
    rename_i sep
    simp at sep
    dsimp only at ok
    split at ok
    · rename_i skip
      obtain ⟨P,base,step⟩ := ih ok
      refine ⟨fun y => y = x ∨ P y,fun y hy => (List.mem_cons.mp hy).imp_right (base y),?_⟩
      rintro y (rfl|h)
      · refine ⟨sep,?_⟩
        simp [← Std.HashSet.mem_iff_contains] at skip
        rcases skip with h|⟨_,h|h⟩
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inl h
      · obtain ⟨dis,h'⟩ := step y h
        exact ⟨dis,h'.imp_right fun a => a.imp_right fun b =>
          b.imp_right fun d => ⟨d.1,fun z hz => .inr (d.2 z hz)⟩⟩
    split at ok <;> try contradiction
    rename_i good
    obtain ⟨P,base,step⟩ := ih ok
    simp only [List.mem_append] at base
    simp at good
    refine ⟨fun y => y = x ∨ P y,fun y hy => (List.mem_cons.mp hy).imp_right (fun a => base y (.inr a)),?_⟩
    rintro y (rfl|h)
    · exact ⟨sep,.inr (.inr (.inr ⟨good,fun z hz => .inr (base z (.inl hz))⟩))⟩
    obtain ⟨dis,mem|rest⟩ := step y h
    · refine ⟨dis,?_⟩
      split at mem
      · rcases Std.HashSet.mem_insert.mp mem with eq | old
        · cases eq_of_beq eq
          exact .inr (.inr (.inr ⟨good,fun z hz => .inr (base z (.inl hz))⟩))
        exact .inl old
      exact .inl mem
    exact ⟨dis,.inr (rest.imp_right fun b => b.imp_right fun d =>
      ⟨d.1,fun z hz => .inr (d.2 z hz)⟩)⟩

def answer (os : Array Observation) (skip : Bool) (visits : MenuVisits) :=
  match lastVisit os visits with
  | some (u,i) => os.any fun o => o.matches u (.choose i)
  | none => !os.isEmpty && skip

def HistoryOK (q : Spec) (ys xs : MenuVisits) :=
  ∀ z ∈ q.watch, ∀ os, z.prior = some os → answer os z.skipped ys = answer os z.skipped xs

theorem exactObs (pos : s.cursor = some c) (agr : Agree x.vs s.regs)
    {o : Observation} (ok : known c x o = true) :
    o.matches (view c x) a = o.matches s a := by
  by_cases loc : o.cursor = c
  · simp [known,loc] at ok
    have eq : ∀ e, (eval x.vs.lookup e).isSome = true → e.eval x.vs = e.eval s.regs := by
      intro e he
      obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp he
      have self : Agree x.vs x.vs := fun k w h => by simp [Store.read,h]
      exact (eval_sound self h).trans (eval_sound agr h).symm
    cases h : o.branch <;> cases k : o.scope <;>
      simp [Observation.matches,view,h,k,loc,pos] at ok ⊢ <;> simp_all
  simp [Observation.matches,view,pos,beq_false_of_ne (Ne.symm loc)]

private def Ready (q : Spec) (x : Point) (c : Cursor) :=
  q.watch.all (fun z => known c x z.site && z.prior.all (·.all (known c (snapshot q x)))) = true

private theorem log_eq (pos : s.cursor = some c) (agr : Agree x.vs s.regs)
    (sh : q.watch.all (shape p) = true) (r : Ready q x c) (hist : HistoryOK q x.history xs) :
    log q (view c x) a x.history ids = log q s a xs ids := by
  have eq : ∀ z ∈ q.watch, z.matches (view c x) a {current := x.history} =
      z.matches s a {current := xs} := by
    intro z hz
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp r z hz)).1
    have b := List.all_eq_true.mp sh z hz
    simp [shape] at b
    unfold CardSite.matches
    rw [exactObs pos agr h,b.1.2]
    cases e : z.prior
    · simp [allowsHistory]
    · simpa [allowsHistory,b.1.1,answer] using
        congrArg (fun v => z.site.matches s a && v) (hist z hz _ e)
  unfold log
  generalize q.watch = zs at eq ⊢
  induction zs generalizing ids <;> simp_all

private theorem remember (pos : s.cursor = some c) (agr : Agree x.vs s.regs)
    (r : Ready q x c) (hist : HistoryOK q x.history xs) (i : Nat) :
    HistoryOK q (note c q x (.choose i)).history ((s,i)::xs) := by
  intro z hz os ho
  specialize hist z hz os ho
  have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp r z hz)).2
  rw [ho] at h
  have sub : Agree (snapshot q x).vs s.regs := by
    intro k v hv
    simp only [snapshot,Store.lookupFilter x.vs (fun k => q.priorKeys.contains k.index)] at hv
    split at hv <;> first | contradiction | exact agr _ _ hv
  have eq : ∀ o ∈ os, o.matches (view c (snapshot q x)) (.choose i) = o.matches s (.choose i) ∧
      ({o with action := none} : Observation).matches (view c (snapshot q x)) (.choose i) =
      ({o with action := none} : Observation).matches s (.choose i) := by
    intro o mem
    have ok := Array.all_eq_true_iff_forall_mem.mp h o mem
    exact ⟨exactObs pos sub ok,exactObs pos sub (o := {o with action := none}) ok⟩
  have same : ∀ f g : Observation → Bool, (∀ o ∈ os, f o = g o) → os.any f = os.any g := by
    intro f g e
    apply Bool.eq_iff_iff.mpr
    simp only [Array.any_eq_true]
    exact ⟨fun ⟨o,m,b⟩ => ⟨o,m,(e _ (Array.getElem_mem m)).symm.trans b⟩,fun ⟨o,m,b⟩ => ⟨o,m,(e _ (Array.getElem_mem m)).trans b⟩⟩
  by_cases b : priorAt q c = true
  · have e1 := same _ _ (fun o m => (eq o m).1)
    have e2 := same _ _ (fun o m => (eq o m).2)
    simp only [note,b,if_true,answer,lastVisit,List.find?_cons,e2] at hist ⊢
    cases os.any (fun o => ({o with action := none} : Observation).matches s (.choose i))
    · exact hist
    · exact e1
  have miss : (os.any fun o => ({o with action := none} : Observation).matches s (.choose i)) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨o,m,h'⟩ := Array.any_eq_true.mp hit
    simp [Observation.matches,pos] at h'
    apply b
    exact List.any_eq_true.mpr ⟨z,hz,by rw [ho]; exact Array.any_eq_true.mpr ⟨o,m,by simp [h'.1]⟩⟩
  simpa [note,b,answer,lastVisit,List.find?_cons,miss] using hist

private theorem unchanged (pos : s.cursor = some c) (off : ∀ z ∈ q.watch, z.site.cursor ≠ c) :
    log q s a xs ids = ids := by
  unfold log
  generalize q.watch = zs at off ⊢
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    have ne := off z (by simp)
    have miss : z.matches s a {current := xs} = false := by
      simp [CardSite.matches,Observation.matches,pos,beq_false_of_ne (Ne.symm ne)]
    simp only [List.foldl_cons,miss,Bool.false_eq_true,if_false]
    exact ih (fun w h => off w (by simp [h]))

def visits (s : State) (xs : MenuVisits) : Action → MenuVisits
  | .choose i => (s,i)::xs
  | _ => xs

/-- Histories record all choices, and matching cards strictly before the current step. -/
inductive Play (p : Program) (q : Spec) : State → MenuVisits → List String → Prop where
  | start (e : Entry) (entry : e ∈ p.entries) (r : Store) (names : NameMode) :
      Play p q {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} [] []
  | step {s t : State} {xs ids a} :
      Play p q s xs ids → s.cursor.isSome = true → transition p s a = some t →
      t.cursor.isSome = true → Play p q t (visits s xs a) (log q s a xs ids)

def Models (g : Graph) (q : Spec) (x : Point) (s : State) (xs : MenuVisits) (ids : List String) :=
  x.pc = g.vertex (s.cursor.getD default) ∧ x.stack = s.stack.map g.vertex ∧
    Agree x.vs s.regs ∧ HistoryOK q x.history xs ∧ x.seen = ids

private def observed (q : Spec) (s : State) (a : Action) (xs : MenuVisits) (ids : List String) : Op → List String
  | .test .. | .menu .. => log q s a xs ids
  | _ => ids

private theorem simulate {o : Op} (m : Models g q x s xs ids) (pos : s.cursor = some c)
    (sh : q.watch.all (shape p) = true) (r : Ready q x c)
    (step : execute p s c o a = some t) (stay : t.cursor.isSome = true) :
    ∃ y ∈ successors q x c (g.vertex (next c)) (dest g c o) (normalize o),
      Models g q y t (visits s xs a) (observed q s a xs ids o) := by
  obtain ⟨_,stack,agr,hist,rfl⟩ := m
  revert stay
  apply execute_cases (motive := fun op act u => u.cursor.isSome = true →
    ∃ y ∈ successors q x c (g.vertex (next c)) (dest g c op) (normalize op),
      Models g q y u (visits s xs act) (observed q s act xs x.seen op)) step
  all_goals intros; rename_i st
  all_goals try contradiction
  all_goals try exact ⟨_,List.mem_singleton_self _,rfl,stack,agr,hist,rfl⟩
  case set k e =>
    refine ⟨_,List.mem_singleton_self _,rfl,stack,put_sound agr ?_,hist,rfl⟩
    split
    · exact fun _ => eval_sound agr
    · simp
  case menuChoose k os i lt =>
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩,rfl,stack,put_sound (v := some i) agr (by simp),
      remember pos agr r hist i,log_eq pos agr sh r hist⟩
  case test e j =>
    refine ⟨{note c q x .advance with pc := if e.eval s.regs != 0 then g.vertex (next c) else g.vertex ⟨c.scene,j⟩},
      ?_,by split <;> rfl,by split <;> exact stack,by split <;> exact agr,hist,log_eq pos agr sh r hist⟩
    cases h : eval x.vs.lookup e with
    | none => by_cases b : e.eval s.regs = 0 <;> simp [successors,normalize,dest,h,b]
    | some v => by_cases b : v = 0 <;> simp [successors,normalize,dest,h,eval_sound agr h,b]
  case call => exact ⟨_,List.mem_singleton_self _,rfl,by simp [stack,next],agr,hist,rfl⟩
  case ret =>
    split at st <;> try contradiction
    rename_i d ds eq
    rw [eq,List.map_cons] at stack
    simp only [normalize,successors,stack]
    exact ⟨_,List.mem_singleton_self _,rfl,rfl,agr,hist,rfl⟩
  all_goals exact ⟨_,List.mem_singleton_self _,rfl,stack,put_sound (v := none) agr (by simp),hist,rfl⟩

theorem dead_step {goals : Array Nat} (layoutOK : layout p g = true)
    (vm : mask g goals live = true) (dead : Dead g live s)
    (inside : s.cursor.isSome = true) (run : transition p s a = some t) : Dead g live t := by
  refine dead_of_edges ?_ dead inside run
  intro c i f
  have line := (Bool.and_eq_true_iff.mp (checked layoutOK f)).2
  rcases Bool.or_eq_true_iff.mp line with quiet | node
  · have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp quiet).2
    cases op : i.op <;> simp [stutter,op,edges,eq] at quiet ⊢
  cases get : g.nodes[g.vertex c]? <;> simp [get] at node
  obtain ⟨⟨⟨_,op⟩,nx⟩,dst⟩ := node
  have lt := (Array.getElem?_eq_some_iff.mp get).choose
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp vm).2 _ (List.mem_range.mpr lt)
  simp only [get,Option.any_some,op,nx,dst] at h
  cases o : i.op <;> simp [o,normalize,edges] at h ⊢ <;> exact h

private theorem detailed (vm : layout p g = true)
    (sh : q.watch.all (shape p) = true) (m : Models g q x s xs ids)
    (ok : safe g q x = true) (inside : s.cursor.isSome = true)
    (run : transition p s a = some t) (stay : t.cursor.isSome = true) :
    ∃ y, ((y = x ∧ a = .advance) ∨ (y ∈ expand g q x ∧
      ∃ n, g.nodes[x.pc]? = some n ∧ s.cursor = some n.pos)) ∧ Models g q y t (visits s xs a) (log q s a xs ids) := by
  cases pos : s.cursor <;> simp [pos] at inside
  rename_i c
  cases fetch : p.fetch c <;> simp [transition,pos,fetch] at run
  rename_i i
  have pc : x.pc = g.vertex c := by simpa [pos] using m.1
  have idle : (i.op matches .test .. | .menu ..) = false → log q s a xs ids = ids := by
    intro h
    apply unchanged pos
    intro z hz eq
    have b := List.all_eq_true.mp sh z hz
    cases op : i.op <;> simp [shape,eq,fetch,op] at b h
  have line := checked vm fetch
  simp only [lineOK,Bool.and_eq_true,Bool.or_eq_true] at line
  rcases line.2 with quiet | node
  · have same : Models g q x {s with cursor := some (next c)} xs ids :=
      ⟨pc.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp quiet).2),m.2⟩
    rw [idle (by cases op : i.op <;> simp [stutter,op] at quiet ⊢)]
    refine ⟨x,?_,?_⟩
    · cases op : i.op <;> simp [stutter,op] at quiet
      all_goals cases a <;> simp [op,execute,guard] at run ⊢
      split at run <;> cases run
      contradiction
    cases op : i.op <;> simp [stutter,op] at quiet
    all_goals cases a <;> simp [op,execute] at run <;> try (cases run; exact same)
    simp [guard] at run
    split at run <;> cases run
    contradiction
  cases get : g.nodes[g.vertex c]? <;> simp [get] at node
  obtain ⟨⟨⟨loc,op⟩,nx⟩,dst⟩ := node
  have r : Ready q x c := by
    have b := (Bool.and_eq_true_iff.mp ok).1
    rw [pc,get] at b
    simpa only [loc,Option.all_some,priorKnown_eq] using b
  obtain ⟨y,mem,model⟩ := simulate m pos sh r run stay
  have e : observed q s a xs ids i.op = log q s a xs ids := by
    cases o : i.op <;> first | rfl | exact (idle (by rw [o])).symm
  rw [e] at model
  exact ⟨y,.inr ⟨by simpa [expand,pc,get,Option.map_some,Option.getD_some,loc,op,nx,dst] using mem,
    _,pc.symm ▸ get,by rw [loc]⟩,model⟩

theorem move (vm : layout p g = true)
    (sh : q.watch.all (shape p) = true) (m : Models g q x s xs ids)
    (ok : safe g q x = true) (inside : s.cursor.isSome = true)
    (run : transition p s a = some t) (stay : t.cursor.isSome = true) :
    ∃ y, (y = x ∨ y ∈ expand g q x) ∧ Models g q y t (visits s xs a) (log q s a xs ids) := by
  obtain ⟨y,h,m⟩ := detailed vm sh m ok inside run stay
  exact ⟨y,h.imp And.left And.left,m⟩

theorem inactive (m : Models g q x s xs ids) (off : active g live x = false) :
    Dead g live s := by
  simp [active,m.1,m.2.1] at off
  exact ⟨fun d h => by simpa [h] using off.1,off.2⟩

private theorem preserved (h : ids.contains q.menu = true) :
    (log q s a xs ids).contains q.menu = true := by
  unfold log
  generalize q.watch = zs
  induction zs generalizing ids with
  | nil => exact h
  | cons z zs ih =>
    rw [List.foldl_cons]
    apply ih
    split <;> simp_all

theorem onGoal {goals : Array Nat} (vm : mask g goals live = true)
    (mem : g.vertex c ∈ goals) (dead : Dead g live s) (pos : s.cursor = some c) : False := by
  have h := Array.all_eq_true_iff_forall_mem.mp (Bool.and_eq_true_iff.mp vm).1 _ mem
  simp [dead.1 c pos] at h

private theorem frozen {goals : Array Nat} (vm : mask g goals live = true)
    (sub : ∀ z ∈ q.watch, g.vertex z.site.cursor ∈ goals)
    (dead : Dead g live s) (inside : s.cursor.isSome = true) : log q s a xs ids = ids := by
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp inside
  apply unchanged h
  intro z hz eq
  exact onGoal vm (sub z hz) dead (by rw [eq,h])

private theorem hit {o : Observation} (m : Models g q x s xs ids) (h : o.matches s a = true) :
    mayHit g x o = true := by
  have test : ∀ u : Option (Expr × Bool),
      u.all (fun w => (w.1.eval s.regs != 0) == w.2) = true → u.all (possible x) = true := by
    rintro (_|⟨e,b⟩) he
    · rfl
    cases v : eval x.vs.lookup e with
    | none => simp [possible,v]
    | some n => simpa [possible,v,eval_sound m.2.2.1 v] using he
  simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq] at h
  simp only [mayHit,m.1,h.1.1.1.1,Option.getD_some,beq_self_eq_true,test _ h.1.2,test _ h.2,Bool.true_and]

/-- Every prefix separates the menu from every declared bypass. At a target
the strict prefix also satisfies the actual recursive skip-chain predicate
(or, for a skipped-only row, has no visit to the referenced menu). -/
theorem check_sound (layoutOK : layout p g = true) (ok : check p g q = true) (play : Play p q s xs ids) :
    separate q ids = true ∧
      ∀ o ∈ q.targets, ∀ a, o.matches s a = true → valid q ids = true := by
  let ws := watched g q
  let goals := ws ++ (q.targets.map (fun o => g.vertex o.cursor)).toArray
  let live := predecessors g goals
  let watch := predecessors g ws
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨sh,vm⟩,vw⟩,w⟩ := ok
  obtain ⟨P,base,cl⟩ := closed w
  have sub : ∀ z ∈ q.watch, g.vertex z.site.cursor ∈ ws := by
    intro z hz
    simp [ws,watched]; exact ⟨z,hz,rfl⟩
  have inv : (∃ y, P y ∧ Models g q y s xs ids) ∨
      (separate q ids = true ∧ (Dead g live s ∨ (Dead g watch s ∧ valid q ids = true) ∨
       (q.only = false ∧ q.blocked = [] ∧ ids.contains q.menu = true))) := by
    induction play with
    | start e entry r names =>
      exact .inl ⟨_,base _ (List.mem_map.mpr ⟨e,by simpa using entry,rfl⟩),
        rfl,rfl,RouteExclusion.initial q.keys r,fun _ _ _ _ => rfl,rfl⟩
    | @step s t xs ids a _ inside run stay ih =>
      have dead := fun (d : Dead g live s) (sep : separate q ids = true) => by
        have e : log q s a xs ids = ids := frozen vm
          (fun z hz => Array.mem_append_left _ (sub z hz)) d inside
        exact And.intro (e.symm ▸ sep : separate q (log q s a xs ids) = true) (dead_step layoutOK vm d inside run)
      have done := fun (d : Dead g watch s) (sep : separate q ids = true) (v : valid q ids = true) => by
        have e : log q s a xs ids = ids := frozen vw sub d inside
        exact And.intro (e.symm ▸ sep : separate q (log q s a xs ids) = true)
          (And.intro (dead_step layoutOK vw d inside run) (e.symm ▸ v : valid q (log q s a xs ids) = true))
      rcases ih with ⟨x,hx,m⟩ | ⟨sep,h|⟨h,v⟩|⟨o,b,u⟩⟩
      · obtain ⟨sep,old|early'|off|⟨safe',more⟩⟩ := cl x hx
        · simp at old
        · rw [m.2.2.2.2] at sep
          simp [early,m.2.2.2.2] at early'
          rcases early' with ⟨d,v⟩|⟨⟨o,b⟩,u⟩
          · have h := done (inactive m d) sep v
            exact .inr ⟨h.1,.inr (.inl h.2)⟩
          exact .inr ⟨by simp [separate,b],.inr (.inr ⟨o,b,preserved (List.contains_iff_mem.mpr u)⟩)⟩
        · rw [m.2.2.2.2] at sep
          have h := dead (inactive m off) sep
          exact .inr ⟨h.1,.inl h.2⟩
        obtain ⟨y,mem,model⟩ := move layoutOK sh m safe' inside run stay
        exact .inl ⟨y,mem.elim (fun e => e.symm ▸ hx) (more y),model⟩
      · exact .inr ⟨(dead h sep).1,.inl (dead h sep).2⟩
      · exact .inr ⟨(done h sep v).1,.inr (.inl (done h sep v).2)⟩
      · exact .inr ⟨by simp [separate,b],.inr (.inr ⟨o,b,preserved u⟩)⟩
  have impossible : Dead g live s → ∀ o ∈ q.targets, ∀ a, o.matches s a = true → valid q ids = true := by
    intro d o mem a h
    simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq] at h
    exact (onGoal vm (by simp [goals,ws]; exact .inr ⟨o,mem,rfl⟩) d h.1.1.1.1).elim
  rcases inv with ⟨x,hx,m⟩|⟨sep,d|⟨_,v⟩|⟨o,_,u⟩⟩
  · obtain ⟨sep,h⟩ := cl x hx
    rw [m.2.2.2.2] at sep
    refine ⟨sep,?_⟩
    rcases h with old|e|off|⟨ok,_⟩
    · simp at old
    · simp [early,m.2.2.2.2] at e
      rcases e with ⟨_,v⟩|⟨⟨o,_⟩,u⟩
      · exact fun _ _ _ _ => v
      simp [valid,o,u]
    · exact impossible (inactive m off)
    intro o mem a h
    have b := (Bool.and_eq_true_iff.mp ok).2
    rw [List.any_eq_true.mpr ⟨o,mem,hit m h⟩,m.2.2.2.2] at b
    exact b
  · exact ⟨sep,impossible d⟩
  · exact ⟨sep,fun _ _ _ _ => v⟩
  · exact ⟨sep,by simp [valid,o,List.contains_iff_mem.mp u]⟩

theorem save_sound (layoutOK : layout p g = true) (ok : check p g q = true) (all : covers p q = true)
    (play : Play p q s xs ids) (pos : s.cursor = some c) (save : schoolTransfer p c true = true) :
    valid q ids = true := by
  cases f : p.fetch c <;> simp [schoolTransfer,f] at save
  have h := GlobalInvariants.checkProgramAt_sound all
    (by intros; simp) f
  simp [save.1,save.2.1,save.2.2] at h
  apply (check_sound layoutOK ok play).2 _ h .advance
  simp [Observation.matches,pos,save.1]
  cases c; simp_all

namespace Rejoin

/-- A plain continuation card must match every non-interrupt action at
its vertex. Its scope and guard are checked on the projected registers. -/
def atJoin (g : Graph) (js : List CardSite) (x : Point) :=
  (g.nodes[x.pc]?).any fun n => js.any fun j =>
    j.prior.isNone && j.excludedChoices.isEmpty && j.site.action.isNone &&
    known n.pos x j.site && j.site.matches (view n.pos x) .advance

/-- Unlike prefix reachability, a back edge is not a proof of progress.
Insert a point only after checking every child, including every answer.
An empty expansion is safe only because the simulation covers every
non-title successor and the separate liveness check excludes deadlock. -/
private def finish (g : Graph) (q : Spec) (js : List CardSite) :
    Nat → List (Point × Bool) → Table → Table → Option Table
  | 0,_,_,_ => none
  | _+1,[],_,done => some done
  | n+1,(x,back)::xs,path,done =>
    if done.contains x then finish g q js n xs path done
    else if !safe g q x then none
    else if atJoin g js x || (expand g q x).all done.contains then
      finish g q js n xs (path.erase x) (done.insert x)
    else if back || path.contains x then none
    else finish g q js n (((expand g q x).map (·,false)) ++ (x,true)::xs) (path.insert x) done

private inductive Good (g : Graph) (q : Spec) (js : List CardSite) : Point → Prop where
  | step {x} : safe g q x → (atJoin g js x = false → ∀ y ∈ expand g q x, Good g q js y) →
      Good g q js x

variable {js : List CardSite}

private theorem finished {fuel todo path seen done}
    (res : finish g q js fuel todo path seen = some done) (inv : ∀ x ∈ seen, Good g q js x) :
    ∀ x ∈ done, Good g q js x := by
  induction fuel generalizing todo path seen
  · contradiction
  cases todo with
  | nil => cases res; exact inv
  | cons pair xs =>
    rename_i n ih
    obtain ⟨x,back⟩ := pair
    rw [finish] at res
    split at res
    · exact ih res inv
    split at res <;> try contradiction
    rename_i ok
    split at res
    · rename_i h
      apply ih res
      intro y mem
      rcases Std.HashSet.mem_insert.mp mem with eq|old
      · cases eq_of_beq eq
        exact .step (by simpa using ok) (fun off z m =>
          inv z (Std.HashSet.mem_iff_contains.mpr (List.all_eq_true.mp (by simpa [off] using h) z m)))
      exact inv y old
    split at res <;> first | contradiction | exact ih res inv

/-- A hit starts a suffix obligation. Also follow a copy with an empty
log so the proof covers subsequent hits, even after an earlier join. -/
private def collect (g : Graph) (q : Spec) (live : Array Bool) : Nat → List Point → Table → Table
  | 0,_,seen | _+1,[],seen => seen
  | n+1,x::xs,seen =>
    if seen.contains x || (x.seen.isEmpty && !active g live x) then collect g q live n xs seen
    else collect g q live n (if x.seen.isEmpty then expand g q x ++ xs else {x with seen := []}::xs) (seen.insert x)

private def accepts (g : Graph) (live : Array Bool) (pre post : Table) (x : Point) :=
  (!active g live x || pre.contains {x with seen := []}) &&
    (x.seen.isEmpty || post.contains x)

def check (p : Program) (g : Graph) (q : Spec) (js : List CardSite) : Bool :=
  let ws := watched g q
  let live := predecessors g ws
  let start := roots g p q
  let pre := collect g q live 3000000 start {}
  let todo := pre.toList.filterMap fun x => if x.seen.isEmpty then none else some (x,false)
  (finish g q js 400000 todo {} {}).any fun post =>
    q.watch.all (shape p) && mask g ws live &&
    start.all (accepts g live pre post) && pre.toList.all fun x =>
      !x.seen.isEmpty || (safe g q x && (expand g q x).all (accepts g live pre post))

/-- Every continuing choice of action either observes a rejoin or has
a strictly smaller proof tree. Title returns are absorbing. This rules
out infinite plays, without any fairness assumption about retries. -/
inductive Forced (p : Program) (js : List CardSite) : State → MenuVisits → Prop where
  | step {s xs} : (∀ a t, transition p s a = some t → t.cursor.isSome = true →
      (js.any fun j => j.matches s a {current := xs}) = false →
      Forced p js t (visits s xs a)) → Forced p js s xs

private theorem sound (vm : layout p g) (rank : AutoDag.check p AutoDag.certificate)
    (sh : q.watch.all (shape p)) (good : Good g q js x) (m : Models g q x s xs ids)
    (inside : s.cursor.isSome) : Forced p js s xs := by
  induction good generalizing s xs ids with
  | @step x ok _ ih =>
    suffices ∀ n, AutoDag.rank AutoDag.certificate s = n → Forced p js s xs from this _ rfl
    intro n
    induction n using Nat.strongRecOn generalizing s xs ids with
    | ind n lt =>
      intro eq
      apply Forced.step
      intro a t run stay miss
      obtain ⟨y,⟨rfl,rfl⟩|⟨child,nd,get,pos⟩,model⟩ := detailed vm sh m ok inside run stay
      · exact lt _ (eq ▸ AutoDag.decreases rank run) model stay rfl
      apply ih _ y child model stay
      apply Bool.eq_false_iff.mpr
      intro hit
      simp [atJoin,get] at hit
      obtain ⟨j,mem,⟨⟨⟨prior,ex⟩,act⟩,known'⟩,yes⟩ := hit
      have ne : a ≠ .interrupt := by
        rintro rfl
        simp [AutoDag.interrupt_exit run,title] at stay
      rw [exactObs (a := .advance) pos m.2.2.1 known'] at yes
      have actual : j.matches s a {current := xs} = true := by
        have empty : j.excludedChoices = #[] := by simpa [Array.isEmpty] using ex
        rw [CardSite.matches,empty,prior]
        simpa [allowsHistory,Observation.matches,act,ne] using yes
      exact Bool.false_ne_true (miss.symm.trans (List.any_eq_true.mpr ⟨j,mem,actual⟩))

private theorem logged {z : CardSite} (mem : z ∈ q.watch) (hit : z.matches s a {current := xs}) :
    log q s a xs ids ≠ [] := by
  unfold log
  suffices ∀ zs : List CardSite, ids ≠ [] ∨ z ∈ zs →
      zs.foldl (fun acc y => if y.matches s a {current := xs} then y.id :: acc else acc) ids ≠ [] from
    this _ (.inr mem)
  intro zs
  induction zs generalizing ids with
  | nil => simp
  | cons y ys ih =>
    intro h
    rw [List.foldl_cons]
    apply ih
    split
    · simp
    · simp_all
      rcases h with a|rfl|b <;> simp_all

/-- Quantify over all entry prefixes ending in the bypass, including
repeated occurrences. The monitor watches its physical sites.
No tape, sampling bound or player strategy appears in the conclusion. -/
theorem check_sound (vm : layout p g) (rank : AutoDag.check p AutoDag.certificate)
    (ok : check p g q js) (play : Play p q s xs ids) (inside : s.cursor.isSome)
    {z : CardSite} (mem : z ∈ q.watch) (hit : z.matches s a {current := xs})
    (run : transition p s a = some t) (stay : t.cursor.isSome) :
    Forced p js t (visits s xs a) := by
  let live := predecessors g (watched g q)
  let start := roots g p q
  let pre := collect g q live 3000000 start {}
  let todo := pre.toList.filterMap fun x => if x.seen.isEmpty then none else some (x,false)
  simp only [check,Option.any] at ok
  split at ok <;> try contradiction
  rename_i post res
  change finish g q js 400000 todo {} {} = some post at res
  simp only [Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  obtain ⟨⟨⟨sh,maskOK⟩,base⟩,closure⟩ := ok
  have shapeOK := List.all_eq_true.mpr sh
  have before {u ys seen} (path : Play p q u ys seen) :
      Dead g live u ∨ ∃ x ∈ pre, Models g q x u ys [] := by
    induction path with
    | start e entry r names =>
      let x : Point := {pc := g.vertex ⟨e.scene,0⟩,vs := q.keys.map fun i => (⟨.f,i⟩,0)}
      have m : Models g q x {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} [] [] :=
        ⟨rfl,rfl,RouteExclusion.initial q.keys r,fun _ _ _ _ => rfl,rfl⟩
      have b := base x (List.mem_map.mpr ⟨e,by simpa using entry,rfl⟩)
      simp [accepts,m.2.2.2.2,← Std.HashSet.mem_iff_contains] at b
      exact b.elim (fun off => .inl (inactive m off)) (fun h => .inr ⟨x,h,m⟩)
    | @step u v ys ids b path on step more ih =>
      rcases ih with d|⟨x,hx,m⟩
      · exact .inl (dead_step vm maskOK d on step)
      have h := closure x hx
      simp [m.2.2.2.2] at h
      obtain ⟨y,edge,model⟩ := move vm shapeOK m h.1 on step more
      have reset : Models g q {y with seen := []} v (visits u ys b) [] :=
        ⟨model.1,model.2.1,model.2.2.1,model.2.2.2.1,rfl⟩
      rcases edge with rfl|child
      · exact .inr ⟨_,by rw [← m.2.2.2.2]; exact hx,reset⟩
      have next := (Bool.and_eq_true_iff.mp (h.2 y child)).1
      simp [← Std.HashSet.mem_iff_contains] at next
      exact next.elim (fun off => .inl (inactive model off)) (fun hy => .inr ⟨_,hy,reset⟩)
  have fired := logged (ids := []) mem hit
  rcases before play with d|⟨x,hx,m⟩
  · exact (fired (frozen maskOK (fun z hz => by simp [watched]; exact ⟨z,hz,rfl⟩) d inside)).elim
  have h := closure x hx
  simp [m.2.2.2.2] at h
  obtain ⟨y,eq|child,model⟩ := move vm shapeOK m h.1 inside run stay
  · exact (fired (model.2.2.2.2.symm.trans (eq ▸ m.2.2.2.2))).elim
  have b := (Bool.and_eq_true_iff.mp (h.2 y child)).2
  simp [model.2.2.2.2,fired,← Std.HashSet.mem_iff_contains] at b
  exact sound vm rank shapeOK (finished res (by simp) y b) model stay

/-- Supply only precision hints to the projection. The first menu can
escape through the alternate story and the second through the twins'
route. Check those continuations through to title as well. -/
def certify (p : Program) (g : Graph) (c : Catalog) (cs : Guide.SkipCauses)
    (menu bypass : String) (joins : Array String) :=
  let watch := (sitesFor c bypass).toList
  let js := joins.toList.flatMap fun id => (sitesFor c id).toList
  let priorKeys := (watch.flatMap fun z =>
    z.prior.toList.flatMap fun os => os.toList.flatMap keysFor).eraseDups
  let hints := (sitesFor c menu).toList.flatMap fun z =>
    extra z.site.cursor ++ match z.site.cursor with
      | ⟨7100,96⟩ => [610,9,11,819,128]
      | ⟨1004,107⟩ => [218]
      | ⟨425,204⟩ => [839]
      | _ => []
  let keys := (hints ++ priorKeys ++ (watch ++ js).flatMap fun z => keysFor z.site).eraseDups
  !watch.isEmpty && !js.isEmpty &&
    check p g {menu,priorKeys,causes := cs,watch,targets := [],keys} js

end Rejoin
end SkipBypass
end Clannad.Verify
