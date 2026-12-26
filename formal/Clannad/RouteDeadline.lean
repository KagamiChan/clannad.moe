import Clannad.Verify.EventNecessity

namespace Clannad.Verify.RouteDeadline
open EventNecessity Solver

inductive Policy where
  | library | later | early | last
  deriving DecidableEq, Repr

def Policy.goal : Policy → Cursor
  | .library => ⟨4800,104⟩
  | _ => ⟨5430,2670⟩

private def keys : Policy → List Nat
  | .library => [1089,400,404,405,410]
  | .later => [1089,1110,501,504]
  | .early => [1089,1110,3,405,9,501,504]
  | .last => [1089,1110,501,504]

/-- Two context picks and an outstanding missed opportunity. A later
opportunity only discharges earlier misses, never a subsequent miss. -/
structure Progress where
  first : Bool := false
  second : Bool := false
  missed : Bool := false
  deriving DecidableEq, Hashable, Inhabited

private def follow : Cursor := ⟨5418,140⟩
private def date : Slot := ⟨.f,1110⟩

def laterMenu (c : Cursor) : Policy → Bool
  | .library => c == ⟨416,190⟩
  | .later => c == ⟨419,123⟩
  | _ => false

def miss (q : Policy) (h : Progress) (c : Cursor) (day : Int) (i : Nat) : Bool :=
  let april18 := (c == ⟨418,204⟩ && i != 0) || (c == follow && day == 18 && i != 1)
  match q with
  | .library => (c == ⟨415,214⟩ || c == ⟨415,373⟩) && i != 0
  | .later => april18 -- This cut holds even without the declared context restriction.
  | .early => h.first && !h.second && april18
  | .last => !h.first && ((c == ⟨419,123⟩ && i != 2) || (c == follow && day == 19 && i != 1))

def observe (q : Policy) (h : Progress) (c : Cursor) (day : Int) (i : Nat) : Progress :=
  { first := h.first || (i == 0 &&
      ((q == .early && c == ⟨416,481⟩) || (q == .last && c == ⟨418,204⟩)))
    second := h.second || (q == .early && c == ⟨4418,493⟩ && i == 0)
    missed := miss q h c day i || (h.missed && !laterMenu c q) }

def history (q : Policy) : History → Progress
  | [] => {}
  | (s,i)::xs => observe q (history q xs) (s.cursor.getD default) (s.regs.read date) i

private abbrev Regs := List (Slot × Option Int)
private def get (r : Regs) (k : Slot) := (r.lookup k).join
private def put (r : Regs) (k : Slot) (v : Option Int) : Regs :=
  r.map fun (j,w) => (j,if j == k then v else w)

private structure Point where
  pc : Nat
  stack : List Nat := []
  regs : Regs
  progress : Progress := {}
  deriving DecidableEq, Hashable, Inhabited

private def boot (q : Policy) (g : Graph) (e : Entry) : Point :=
  {pc := g.vertex ⟨e.scene,0⟩, regs := (keys q).map fun k => (⟨.f,k⟩,some 0)}

private def pick (q : Policy) (f : Point) (pos : Cursor) (k : Slot) (i : Nat) : Point :=
  {f with regs := put f.regs k (some i)
          progress := observe q f.progress pos ((get f.regs date).getD 0) i}

private def successors (q : Policy) (f : Point) (pos : Cursor) (pc dst : Nat) (o : Op) :
    List Point :=
  let more := {f with pc}
  match o with
  | .set k e => [{more with regs := put f.regs k (eval (get f.regs) e)}]
  | .test e _ =>
    match eval (get f.regs) e with
    | none => [more,{f with pc := dst}]
    | some v => [if v == 0 then {f with pc := dst} else more]
  | .go _ | .jump .. => [{f with pc := dst}]
  | .call .. => [{f with pc := dst, stack := pc::f.stack}]
  | .ret => match f.stack with
    | [] => []
    | d::ds => [{f with pc := d,stack := ds}]
  | .returnmenu => []
  | .dialog k | .nameCheck k .. => [{more with regs := put f.regs k none}]
  | .menu k os => (List.range os.size).map (pick q more pos k)
  | .nar _ | .event _ | .syscom _ => [more]

private def normalize : Op → Op
  | .nar .. => .nar none
  | op => op

private def expand (g : Graph) (q : Policy) (f : Point) :=
  match g.nodes[f.pc]? with
  | some n => successors q f n.pos n.next n.dest (normalize n.ins.op)
  | none => []

private def active (live : Array Bool) (f : Point) :=
  live[f.pc]?.getD false || f.stack.any fun d => live[d]?.getD false

private def safe (g : Graph) (q : Policy) (f : Point) :=
  !(g.vertex q.goal == f.pc && f.progress.missed) &&
    (g.vertex follow != f.pc || q == .library ||
      (get f.regs date == some 18 && f.stack.head? == some (g.vertex ⟨418,207⟩)) ||
      (get f.regs date == some 19 && f.stack.head? == some (g.vertex ⟨419,131⟩)))

private abbrev Points := Std.HashSet Point

private def search (p : Program) (g : Graph) (q : Policy) (live : Array Bool) : Option Points := Id.run do
  let mut todo := p.entries.toList.map (boot q g)
  let mut seen : Points := {}
  while !todo.isEmpty do
    let f::rest := todo | break
    todo := rest
    unless active live f do continue
    let (old,updated) := seen.containsThenInsert f
    seen := updated
    if old then continue
    if seen.size > 250000 || !safe g q f then return none
    todo := expand g q f ++ todo
  return some seen

private def covered (live : Array Bool) (fs : Points) (f : Point) :=
  !active live f || fs.contains f

private def closed (p : Program) (g : Graph) (q : Policy) (live : Array Bool) (fs : Points) :=
  checkLive p g #[g.vertex q.goal] live && p.entries.all (fun e => covered live fs (boot q g e)) &&
    fs.toList.all fun f => safe g q f && (expand g q f).all (covered live fs)

def check (p : Program) (g : Graph) (q : Policy) :=
  let live := predecessors g #[g.vertex q.goal]
  (search p g q live).any (closed p g q live)

variable {p : Program} {g : Graph} {q : Policy} {live : Array Bool} {fs : Points}
  {s t : State} {c : Cursor} {a : Action} {xs : History} {f : Point}

private def Agree (r : Regs) (s : Store) := ∀ k v, get r k = some v → s.read k = v

private theorem lookup_put (r : Regs) (k j : Slot) (v : Option Int) :
    get (put r k v) j = if j = k then (r.lookup j).bind (fun _ => v) else get r j := by
  induction r with
  | nil => simp [get,put]
  | cons pair tail ih =>
    obtain ⟨x,y⟩ := pair
    by_cases h : j = x
    · subst x; simp [put,get,List.lookup_cons]
    · simpa [put,get,List.lookup_cons,h,beq_false_of_ne] using ih

private theorem write {r : Regs} {st : Store} {v : Option Int} {n : Int} (h : Agree r st)
    (k : Slot) (val : ∀ w, v = some w → n = w) : Agree (put r k v) (st.write k n) := by
  intro j w hw
  rw [lookup_put] at hw
  rw [Store.read_write]
  by_cases eq : j = k
  · subst j
    cases b : r.lookup k <;> simp [b] at hw
    simpa using val w hw
  · exact (if_neg eq).trans (h _ _ (by simpa [eq] using hw))

private def Models (g : Graph) (q : Policy) (f : Point) (xs : History) (s : State) :=
  f.pc = g.vertex (s.cursor.getD default) ∧ f.stack = s.stack.map g.vertex ∧
  Agree f.regs s.regs ∧ f.progress = history q xs

private def Inv (g : Graph) (q : Policy) (live : Array Bool) (fs : Points) (xs : History) (s : State) :=
  Dead g live s ∨ ∃ f ∈ fs, Models g q f xs s

private theorem admitPoint (ok : covered live fs f) (m : Models g q f xs s) :
    Inv g q live fs xs s := by
  simp [covered,active] at ok
  rcases ok with off | mem
  · left
    rw [m.1,m.2.1] at off
    exact ⟨fun d hd => by simpa [hd] using off.1,fun d hd => off.2 _ (List.mem_map_of_mem g.vertex hd)⟩
  · exact .inr ⟨f,mem,m⟩

private def next (c : Cursor) : Cursor := {c with pc := c.pc+1}

private def dest (g : Graph) (c : Cursor) : Op → Nat
  | .call id j | .jump id j => g.vertex ⟨id,j⟩
  | .go j | .test _ j => g.vertex ⟨c.scene,j⟩
  | _ => g.nodes.size

private def record (s : State) (xs : History) : Action → History
  | .choose i => (s,i)::xs
  | _ => xs

private theorem observed (m : Models g q f xs s) (pos : s.cursor = some c)
    (valid : safe g q f) (i : Nat) :
    observe q f.progress c ((get f.regs date).getD 0) i = history q ((s,i)::xs) := by
  simp only [history,pos,Option.getD_some,m.2.2.2]
  by_cases same : c = follow
  · subst c
    have pc : f.pc = g.vertex follow := by simp [m.1,pos]
    cases h : get f.regs date with
    | some v => simp [m.2.2.1 _ _ h]
    | none => cases q <;> first | rfl | simp [safe,pc,h] at valid
  · simp [observe,miss,same,beq_false_of_ne]

private def Closed (g : Graph) (q : Policy) (live : Array Bool) (fs : Points) (f : Point)
    (c : Cursor) (o : Op) :=
  ∀ z ∈ successors q f c (g.vertex (next c)) (dest g c o) (normalize o), covered live fs z = true

private theorem branch_mem {e : Expr} {d : Nat} (m : Models g q f xs s) :
    {f with pc := if e.eval s.regs != 0 then g.vertex (next c) else d} ∈
      successors q f c (g.vertex (next c)) d (.test e 0) := by
  cases h : eval (get f.regs) e with
  | none => by_cases b : e.eval s.regs = 0 <;> simp [successors,h,b]
  | some v =>
    have eq := eval_sound m.2.2.1 h
    by_cases b : v = 0 <;> simp [successors,h,eq,b]

private theorem concrete {o : Op} (m : Models g q f xs s) (pos : s.cursor = some c)
    (run : execute p s c o a = some t) (valid : safe g q f)
    (closedAt : Closed g q live fs f c o) (stay : t.cursor.isSome = true) :
    Inv g q live fs (record s xs a) t := by
  obtain ⟨stack,agree,progress⟩ := m.2
  revert closedAt stay
  apply execute_cases (motive := fun op act v => Closed g q live fs f c op →
    v.cursor.isSome = true → Inv g q live fs (record s xs act) v) run
  all_goals intros; rename_i cl st
  all_goals try contradiction
  all_goals try exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,agree,progress⟩
  case set k e =>
    exact admitPoint (cl _ (List.mem_singleton_self _))
      ⟨rfl,stack,write agree k (fun _ => eval_sound agree),progress⟩
  case test e j =>
    have h := cl _ (branch_mem (c := c) (d := g.vertex ⟨c.scene,j⟩) (e := e) m)
    split <;> rename_i b <;> simp only [b,if_true,if_false] at h
    all_goals exact admitPoint h ⟨rfl,stack,agree,progress⟩
  case call =>
    exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,by simp [stack,next],agree,progress⟩
  case ret =>
    split at st <;> try contradiction
    rename_i d ds eq
    rw [eq,List.map_cons] at stack
    simp only [Closed,normalize,successors,stack] at cl
    exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,rfl,agree,progress⟩
  case menuChoose k os i lt =>
    exact admitPoint (cl _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩))
      ⟨rfl,stack,write agree k (by simp),observed m pos valid i⟩
  all_goals exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,write agree _ (by simp),progress⟩

private theorem move (ok : checkLive p g #[g.vertex q.goal] live)
    (inSet : f ∈ fs) (m : Models g q f xs s) (valid : safe g q f)
    (cl : ∀ z ∈ expand g q f, covered live fs z = true)
    (inside : s.cursor.isSome = true) (step : transition p s a = some t)
    (stay : t.cursor.isSome = true) : Inv g q live fs (record s xs a) t := by
  cases pos : s.cursor <;> simp [pos] at inside
  rename_i c
  cases fetch : p.fetch c <;> simp [transition,pos,fetch] at step
  rename_i i
  have pc : f.pc = g.vertex c := by simpa [pos] using m.1
  have line := GlobalInvariants.checkProgramAt_sound (Bool.and_eq_true_iff.mp ok).2
    (fun _ _ _ _ all lo hi _ _ => List.all_eq_true.mp all _ (by simp; omega)) fetch
  have link := (Bool.and_eq_true_iff.mp line).2
  change (((i.op matches .nar .. | .event ..) && g.vertex c == g.vertex (next c)) ||
    g.nodes[g.vertex c]?.any fun n => n.pos == c && normalize n.ins.op == normalize i.op &&
      n.next == g.vertex (next c) && n.dest == dest g c i.op) = true at link
  rcases Bool.or_eq_true_iff.mp link with quiet | node
  · have same : Inv g q live fs xs {s with cursor := some (next c)} :=
      .inr ⟨f,inSet,pc.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp quiet).2),m.2⟩
    cases op : i.op <;> simp [op] at quiet
    all_goals cases a <;> simp [op,execute] at step <;> try (cases step; exact same)
    simp [guard] at step
    split at step <;> cases step
    contradiction
  · apply concrete m pos step valid _ stay
    cases get : g.nodes[g.vertex c]? <;> simp [get] at node
    obtain ⟨⟨⟨loc,op⟩,nx⟩,dst⟩ := node
    simpa only [expand,pc,get,loc,op,nx,dst,Closed] using cl

private theorem init {e : Entry} (entry : e ∈ p.entries) (r : Store) (names : NameMode)
    (base : p.entries.all fun e => covered live fs (boot q g e)) :
    Inv g q live fs [] {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} := by
  apply admitPoint (Array.all_eq_true_iff_forall_mem.mp base e entry)
  refine ⟨rfl,rfl,?_,rfl⟩
  intro k v hit
  simp only [boot,get] at hit
  generalize keys q = l at hit
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : k = (⟨.f,x⟩ : Slot)
    · subst k
      simp [List.lookup_cons] at hit
      simp [Store.read,Store.lookupFilter r (·.bank == .g),← hit]
    · exact ih (by simpa [List.lookup_cons,same,beq_false_of_ne] using hit)

private theorem prepend {u : State} (suffix : Run p t xs u)
    (inside : s.cursor.isSome) (step : transition p s a = some t) (stay : t.cursor.isSome) :
    ∃ ys, Run p s ys u := by
  induction suffix with
  | nil => exact ⟨_,.snoc .nil inside step stay⟩
  | snoc _ i st j ih =>
    obtain ⟨_,prior⟩ := ih
    exact ⟨_,.snoc prior i st j⟩

/-- At any prefix of a target-reaching execution, the live set cannot
discard the current frame and every possible return address. -/
private theorem invariant {u v : State} {ys : History}
    (ok : closed p g q live fs) (run : Run p u xs s) (start : Inv g q live fs [] u)
    (suffix : Run p s ys v) (pos : v.cursor = some q.goal) :
    ∃ f ∈ fs, Models g q f xs s := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  induction run generalizing ys with
  | nil =>
    exact start.resolve_left fun h => checkLive_sound ok.1.1 h suffix pos (by simp)
  | @snoc zs a b act _ inside step stay ih =>
    obtain ⟨_,tailRun⟩ := prepend suffix inside step stay
    obtain ⟨z,mem,m⟩ := ih tailRun
    have valid := ok.2 z mem
    have after := (move ok.1.1 mem m valid.1 valid.2 inside step stay).resolve_left
      (fun h => checkLive_sound ok.1.1 h suffix pos (by simp))
    cases act <;> exact after

/-- Starting from any single entry with arbitrary persistent values and
names, a route award cannot be reached with a pending missed deadline.
For a later chance the only discharge is an actual later menu input. -/
theorem check_sound (ok : check p g q) {e : Entry} (entry : e ∈ p.entries)
    (r : Store) (names : NameMode)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs s)
    (pos : s.cursor = some q.goal) : (history q xs).missed = false := by
  unfold check at ok
  cases found : search p g q (predecessors g #[g.vertex q.goal]) <;> simp only [found,Option.any_none,Option.any_some] at ok
  · contradiction
  obtain ⟨z,mem,m⟩ := invariant ok run (init entry r names (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp ok).1).2) .nil pos
  simp only [closed,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
  have valid := (ok.2 z mem).1
  simpa [safe,m.1,pos,m.2.2.2] using (Bool.and_eq_true_iff.mp valid).1

/-- Histories are newest first. Every missed answer in the target prefix
must have a strictly later visit to the designated menu. For both last
chances the conclusion is impossible since no cursor qualifies. -/
theorem cut_sound (ok : check p g q) {e : Entry} (entry : e ∈ p.entries)
    (r : Store) (names : NameMode) {before after : History} {u : State} {i : Nat}
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)}
      (after ++ (u,i)::before) s)
    (pos : s.cursor = some q.goal)
    (lost : miss q (history q before) (u.cursor.getD default) (u.regs.read date) i) :
    ∃ a ∈ after, laterMenu (a.1.cursor.getD default) q = true := by
  have clear := check_sound ok entry r names run pos
  clear run
  induction after with
  | nil => simp [history,observe,lost] at clear
  | cons a rest ih =>
    by_cases h : laterMenu (a.1.cursor.getD default) q = true
    · exact ⟨a,by simp,h⟩
    obtain ⟨b,mem,hit⟩ := ih (by simp [history,observe,h] at clear; exact clear.2)
    exact ⟨b,List.mem_cons_of_mem _ mem,hit⟩

-- Compare complete scoped observations. A matching alias must not mask
-- another physical occurrence or an extra history restriction.
private def binds (cat : Catalog) (id : String) (expected : List Observation) :=
  let sites := sitesFor cat id
  sites.size == expected.length && expected.all fun o => sites.contains {id,site := o}

private def refAt (p : Program) (cat : Catalog) (r : Guide.Ref) (o : Observation) :=
  cat.sectionsByNode[r.nodeId]? == some r.sectionId && binds cat r.nodeId [o] &&
    (menuShape p o.cursor).any fun (_,os) => o.action.all fun a =>
      match a with
      | .choose i => i < os.size
      | _ => false

private def earlyGuard (p : Program) (cat : Catalog) : Guide.ConditionFormula → Bool
  | .all #[.picked a,.not (.picked b)] =>
    refAt p cat a {cursor := ⟨416,481⟩,action := some (.choose 0)} &&
    refAt p cat b {cursor := ⟨4418,493⟩,action := some (.choose 0)}
  | _ => false

private def menu (p : Program) (cat : Catalog) (ch : Guide.Section) (owner keep : String)
    (sites : List Observation) (arity index : Nat) :=
  let children := (ch.edges.filter (·.fromId == owner)).map (·.to)
  let option := fun id i => binds cat id (sites.map fun o => {o with action := some (.choose i)})
  binds cat owner sites && sites.all (fun o => (menuShape p o.cursor).any (·.2.size == arity)) &&
    children.size == arity && children.contains keep && option keep index &&
    (List.range arity).all (fun i => children.any fun id => option id i)

private def followUp (p : Program) (cat : Catalog) (ch : Guide.Section) (id : String) (day : Int) :=
  let o : Observation := {cursor := follow,scope := some (.bin .eq (.read date) (.lit day),true)}
  ch.edges.any fun e => e.to == id && menu p cat ch e.fromId id [o] 2 1

/-- Resolve the four declared contracts by physical VM bindings, including
the two distinct day scopes on the shared follow-up prompt. -/
def policy (p : Program) (cat : Catalog) (ch : Guide.Section) (owner : String)
    (dl : Guide.RouteDeadline) : Option Policy := do
  let #[target] := routeTargets dl.route | none
  let q ← match dl.kind,dl.followUpId,dl.laterMenu,dl.«when» with
    | "hasLaterChance",none,some r,none => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨415,214⟩},{cursor := ⟨415,373⟩}] 2 0)
      guard (refAt p cat r {cursor := ⟨416,190⟩})
      pure Policy.library
    | "hasLaterChance",some id,some r,some (.not guardExpr) => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨418,204⟩}] 2 0)
      guard (earlyGuard p cat guardExpr && followUp p cat ch id 18 && refAt p cat r {cursor := ⟨419,123⟩})
      pure Policy.later
    | "lastChance",some id,none,some (.not (.picked r)) => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨419,123⟩}] 3 2)
      guard (followUp p cat ch id 19 && refAt p cat r {cursor := ⟨418,204⟩,action := some (.choose 0)})
      pure Policy.last
    | "lastChance",some id,none,some guardExpr => do
      guard (menu p cat ch owner dl.choiceId [{cursor := ⟨418,204⟩}] 2 0)
      guard (earlyGuard p cat guardExpr && followUp p cat ch id 18)
      pure Policy.early
    | _,_,_,_ => none
  let effect := if q == .library then Op.returnmenu else .set ⟨.g,6⟩ (.lit 1)
  guard (binds cat target [{cursor := q.goal}] && (p.fetch q.goal).map Instr.op == some effect)
  return q

end Clannad.Verify.RouteDeadline
