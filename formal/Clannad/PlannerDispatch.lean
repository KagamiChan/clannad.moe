import Clannad.SchoolArchive
import Clannad.Verify.Formula

namespace Clannad.Verify.Planner.Dispatch

/-- A question has one last answer, or no visit. The two banks remain
distinct even when the same menu occurs in both runs. -/
structure Field where
  key : String
  school : Bool
  values : List String
  deriving DecidableEq, Inhabited

def Field.read (d : Field) (s : Frame) :=
  (if d.school then s.school else s.current)[d.key]?

def Field.put (d : Field) (v : Option String) (s : Frame) : Frame :=
  let set := fun (h : History) => match v with
    | none => h.erase d.key
    | some x => h.insert d.key x
  if d.school then {s with school := set s.school} else {s with current := set s.current}

def rows : List Field → List Frame
  | [] => [{}]
  | d::ds => (rows ds).flatMap fun s => (none :: d.values.map some).map fun v => d.put v s

def project (s : Frame) : List Field → Frame
  | [] => {}
  | d::ds => d.put (d.read s) (project s ds)

def Valid (ds : List Field) (s : Frame) := ∀ d ∈ ds, (d.read s).all d.values.contains = true

private theorem read_put (a d : Field) (s : Frame) (v : Option String) :
    a.read (d.put v s) = if a.key = d.key ∧ a.school = d.school then v else a.read s := by
  cases hd : d.school <;> cases ha : a.school <;> cases v <;>
    simp [Field.put,Field.read,hd,ha,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_erase] <;> simp [eq_comm]

private theorem cover {s : Frame} {ds : List Field} (h : Valid ds s) :
    project s ds ∈ rows ds ∧ ∀ d ∈ ds, d.read s = d.read (project s ds) := by
  induction ds with
  | nil => simp [project,rows]
  | cons d ds ih =>
    obtain ⟨mem,eq⟩ := ih fun a ha => h a (.tail _ ha)
    constructor
    · refine List.mem_flatMap.mpr ⟨_,mem,List.mem_map.mpr ⟨d.read s,?_,rfl⟩⟩
      have hd := h d (.head _)
      cases v : d.read s <;> simp_all
    · intro a ha
      rw [project,read_put]
      split
      · rename_i same; simp [Field.read,same.1,same.2]
      · exact eq a ((List.mem_cons.mp ha).resolve_left (by rintro rfl; simp_all))

private def supported (ds : List Field) (a : Gate) :=
  a.kind == "history" && ds.any fun d => a.key == some d.key && (a.school == some true) == d.school

private def gates (ds : List Field) (xs : Option (Array Gate)) := (xs.getD #[]).all (supported ds)

variable {ds : List Field} {nodes : Nodes} {src : String} {s : Frame}

private theorem gates_eq {xs : Option (Array Gate)} (ok : gates ds xs) (h : Valid ds s)
    (events : EventFlags) :
    (xs.getD #[]).all (permits s · events) = (xs.getD #[]).all (permits (project s ds) · {}) := by
  have eq (a : Gate) (m : a ∈ xs.getD #[]) : permits s a events = permits (project s ds) a {} := by
    obtain ⟨kind,fields⟩ := Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp ok a m)
    obtain ⟨d,mem,key⟩ := List.any_eq_true.mp fields
    obtain ⟨key,bank⟩ := Bool.and_eq_true_iff.mp key
    have same := (cover h).2 d mem
    unfold Field.read at same
    simp only [permits,Id.run,eq_of_beq kind,eq_of_beq key,eq_of_beq bank,Option.getD_some,same]
  apply Bool.eq_iff_iff.mpr
  simp only [Array.all_eq_true_iff_forall_mem]
  exact ⟨fun a i m => (eq i m) ▸ a i m,fun a i m => (eq i m).symm ▸ a i m⟩

private def localEdge (nodes : Nodes) (ds : List Field) (e : Edge) :=
  gates ds e.gates && nodes[e.to]?.any (fun n => gates ds n.gates)

private theorem edges_eq {es : List Edge} (ok : es.all (localEdge nodes ds)) (h : Valid ds s)
    (events : EventFlags) :
    es.filterMap (destination nodes s events) =
      es.filterMap (destination nodes (project s ds) {}) := by
  induction es with
  | nil => simp only [List.filterMap_nil]
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨a,b⟩ := ok
    obtain ⟨edge,child⟩ := Bool.and_eq_true_iff.mp a
    cases get : nodes[e.to]? with
    | none => simp [get] at child
    | some t =>
      simp only [get, Option.any_some] at child
      simp only [List.filterMap_cons,ih b,destination,get,gates_eq edge h events,
        Option.bind_eq_bind,Option.some_bind,gates_eq child h events]

/-- Includes destination gates, unresolved edges and duplicate destinations
exactly as in the replay checker. No assumptions on unrelated histories. -/
def table (nodes : Nodes) (src : String) (ds : List Field) (test : Frame → List String → Bool) :=
  nodes[src]?.any (fun n => n.edges.toList.all (localEdge nodes ds)) &&
  (rows ds).all fun r => test r (enabled nodes r src)

theorem table_sound {test : Frame → List String → Bool} (ok : table nodes src ds test)
    (h : Valid ds s) (events : EventFlags) : test (project s ds) (enabled nodes s src events) := by
  obtain ⟨edges,all⟩ := Bool.and_eq_true_iff.mp ok
  have check := List.all_eq_true.mp all _ (cover h).1
  unfold enabled at *
  cases get : nodes[src]? with
  | none => simp [get] at edges
  | some n =>
    simp only [get,Option.any_some] at edges check ⊢
    rw [edges_eq edges h events]
    exact check

abbrev Picks := Std.HashMap String (String × String)

/-- Every card in one observation layer sees the same incoming frame.
Only subsequent layers can read the writes, in their original order. -/
def observe (nodes : Nodes) (ps : Picks) (s : Frame) (id : String) : Frame :=
  let h := match ps[id]? with
    | some (key,value) => s.current.insert key value
    | none => s.current
  {s with current := if nodes[id]?.any (·.seen == some true) then h.insert id id else h}

def replay (nodes : Nodes) (ps : Picks) (s : Frame) : ReplayEvent → Frame
  | .enter regs => {regs,school := s.school}
  | .transfer true => {s with school := s.current}
  | .cards _ ids _ => ids.foldl (observe nodes ps) s
  | .global i v => {s with regs := s.regs.write ⟨.g,i⟩ v}
  | _ => s

/-- Close the domain under every possible answer (including aliases)
and seen marker, independently of the candidate's edge truth table. -/
def writes (nodes : Nodes) (ps : Picks) (ds : List Field) :=
  ds.all fun d =>
    (!nodes[d.key]?.any (·.seen == some true) || d.values.contains d.key) &&
    ps.keys.all fun id => ps[id]?.all fun (k,v) => k != d.key || d.values.contains v

private def Within (ds : List Field) (h : History) :=
  ∀ d ∈ ds, h[d.key]?.all d.values.contains = true

private theorem observe_closed {ps : Picks} (ok : writes nodes ps ds)
    (h : Within ds s.current) (id : String) : Within ds (observe nodes ps s id).current := by
  intro d mem
  obtain ⟨seen,pick⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok d mem)
  have step : (match ps[id]? with
      | some (k,v) => s.current.insert k v
      | none => s.current)[d.key]?.all d.values.contains = true := by
    cases e : ps[id]? with
    | none => exact h d mem
    | some x =>
      have w := List.all_eq_true.mp pick id (Std.HashMap.mem_keys.mpr (by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,e]))
      rw [e] at w
      simp only [Std.HashMap.getElem?_insert]
      split
      · rename_i eq
        simp_all [beq_iff_eq]
      · exact h d mem
  simp only [observe]
  split
  · rename_i mark
    rw [Std.HashMap.getElem?_insert]
    split
    · rename_i eq
      subst_vars
      simp_all [beq_iff_eq]
    · exact step
  · exact step

theorem replay_valid {ps : Picks} (ok : writes nodes ps ds) (rows : List ReplayEvent) :
    Valid ds (rows.foldl (replay nodes ps) {}) := by
  have empty : Within ds {} := by simp [Within]
  suffices ∀ t : Frame, Within ds t.current → Within ds t.school →
      Valid ds (rows.foldl (replay nodes ps) t) from this {} empty empty
  induction rows with
  | nil =>
    intro t hc hs d hd
    simp only [List.foldl_nil,Field.read]
    split
    · exact hs d hd
    · exact hc d hd
  | cons row rows ih =>
    intro t hc hs
    apply ih
    · cases row with
      | enter => exact empty
      | transfer save => cases save <;> exact hc
      | cards ch ids i =>
        simp only [replay,← Array.foldl_toList]
        generalize ids.toList = l
        clear hs
        induction l generalizing t with
        | nil => exact hc
        | cons id l step => exact step _ (observe_closed ok hc id)
      | _ => exact hc
    · cases row with
      | transfer save => cases save <;> first | exact hs | exact hc
      | cards ch ids i =>
        simp only [replay,← Array.foldl_toList]
        generalize ids.toList = l
        clear hc
        induction l generalizing t with
        | nil => exact hs
        | cons id l step => exact step (observe nodes ps t id) hs
      | _ => exact hs
/-- A gain is enabled on the first visit. A spend additionally requires
the School Life clear and a positive balance (see SaveMeta.wish_sound). -/
def light (xs : List Gate) (i : Nat) :=
  let clear := fun (a : Gate) (j : Nat) (b : Bool) =>
    a.kind == "clear" && a.flag == some j && a.matches == some b
  match xs with
  | [a] => i != 32 && clear a i false
  | [a,b,d] => i == 32 && clear a 2 true && clear b i false &&
      d.kind == "progress" && d.matches == some true && d.requirement.any fun (r : Requirement) =>
        r.kind == "orbs" && r.minimum == some 1 && r.maximum.isNone && r.exact.isNone
  | _ => false

theorem light_sound {xs : List Gate} {i : Nat} (ok : light xs i)
    (r : Frame) (events : EventFlags) :
    xs.all (permits r · events) = (r.g i == 0 &&
      (i != 32 || (r.g 2 != 0 && decide (1 ≤ r.g 0)))) := by
  unfold light at ok
  split at ok
  · simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at ok
    obtain ⟨ne,⟨kind,flag⟩,m⟩ := ok
    simp [permits,Id.run,bne,kind,flag,m,ne]
  · rename_i a b d
    cases h : d.requirement with
    | none => simp [h] at ok
    | some z =>
      simp only [h,Option.any_some,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
      obtain ⟨⟨⟨⟨⟨rfl,⟨⟨ka,fa⟩,ma⟩⟩,⟨⟨kb,fb⟩,mb⟩⟩,kd⟩,md⟩,⟨⟨kz,mn⟩,mx⟩,ex⟩ := ok
      simp [permits,Id.run,bne,ka,fa,ma,kb,fb,mb,kd,md,h,kz,mn,mx,ex,Bool.and_left_comm]
  · contradiction

/-- The physical option and canonical planner value are checked separately:
two scoped aliases may name the same question and answer. -/
def pick (p : Program) (nodes : Nodes) (id : String) (binding : String × String)
    (os : Array Observation) :=
  nodes[id]?.bind (·.pick) == some binding && !os.isEmpty &&
  os.all fun o => match (p.fetch o.cursor).map Instr.op,o.action with
    | some (.menu _ xs), some (.choose i) => decide (i < xs.size)
    | _,_ => false

theorem pick_sound {p : Program} {id : String} {binding : String × String}
    {os : Array Observation} {o : Observation} {i : Nat} {v : State}
    (ok : pick p nodes id binding os) (mem : o ∈ os) (act : o.action = some (.choose i))
    (pos : v.cursor = some o.cursor) :
    nodes[id]?.bind (·.pick) = some binding ∧ ∃ k, transition p v (.choose i) =
      some {v with cursor := some {o.cursor with pc := o.cursor.pc+1},regs := v.regs.write k i} := by
  simp only [pick,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true_iff_forall_mem] at ok
  refine ⟨ok.1.1,?_⟩
  have h := ok.2 o mem
  rw [act] at h
  split at h <;> try contradiction
  rename_i k opts j eq a
  cases a
  obtain ⟨ins,f,op⟩ := Option.map_eq_some.mp eq
  exact ⟨k,by simp [transition,pos,f,op,execute,guard,of_decide_eq_true h]⟩

structure Atom where
  field : Field
  value : String
  id : String
  picked : Bool
  deriving DecidableEq, Inhabited

def addAtom (r : Frame) (h : FormulaEvents) (a : Atom) :=
    if a.field.read r != some a.value then h else
    let add := fun (z : FormulaEventSet) =>
      {z with observed := z.observed.insert a.id,
              picked := if a.picked then z.picked.insert a.id else z.picked}
    if a.field.school then {h with loaded := add h.loaded} else {h with current := add h.current}

def decode (as : List Atom) (r : Frame) : FormulaEvents :=
  as.foldl (addAtom r) {}

def fields (as : List Atom) := (as.map (·.field)).eraseDups

private theorem inFields {as : List Atom} {a : Atom} (m : a ∈ as) : a.field ∈ fields as := by
  have aux (xs ys : List Field) (h : a.field ∈ xs ∨ a.field ∈ ys) :
      a.field ∈ List.eraseDups.loop xs ys := by
    induction xs generalizing ys with
    | nil => simpa [List.eraseDups.loop] using h
    | cons x xs ih =>
      rw [List.eraseDups.loop]
      simp only [List.mem_cons] at h
      split
      · rename_i eq
        have mem := List.elem_iff.mp eq
        apply ih
        rcases h with (rfl|l)|r
        · exact .inr mem
        · exact .inl l
        · exact .inr r
      · apply ih
        simp only [List.mem_cons]
        exact or_left_comm.mp (or_assoc.mp h)
  exact aux _ [] (.inl (List.mem_map.mpr ⟨a,m,rfl⟩))

private theorem decode_project {as : List Atom} (h : Valid (fields as) s) :
    decode as (project s (fields as)) = decode as s := by
  have aux (l : List Atom) (z : FormulaEvents) (m : ∀ a ∈ l, a ∈ as) :
      l.foldl (addAtom (project s (fields as))) z = l.foldl (addAtom s) z := by
    induction l generalizing z with
    | nil => rfl
    | cons a l ih =>
      rw [List.foldl_cons,List.foldl_cons,ih _ (fun x hx => m x (.tail _ hx))]
      have eq := (cover h).2 _ (inFields (m a (.head _)))
      simp only [addAtom,← eq]
  exact aux as {} (fun _ m => m)

structure Rule where
  field : Field
  value : String
  absent : Bool
  excluded : Bool := false
  deriving Inhabited

def Rule.holds (r : Frame) (q : Rule) :=
  match q.field.read r with
  | none => q.absent
  | some x => (x == q.value) != q.excluded

def rules (ps : Picks) (values : Std.HashMap String (List String)) (c : Catalog) (n : Guide.Node) :
    Option (List Rule) := do
  let make := fun (id : String) (school absent excluded : Bool) => do
    let (key,value) ← ps[id]?
    return Rule.mk ⟨key,school,← values[key]?⟩ value absent excluded
  let ex ← ((n.unlessChoice.map (·.refs)).getD #[]).toList.mapM fun r =>
    make r.nodeId false true true
  if let some ref := n.choiceRef then
    return (← make ref.nodeId (usesSchoolSave c n) (n.includesSkipped == some true) false)::ex
  guard (!ex.isEmpty)
  return ex

def domain (rs : List Rule) := rs.map (·.field)

def checkNode (xs : Option (Array Gate)) (rs : List Rule) :=
  gates (domain rs) xs && (rows (domain rs)).all fun r =>
    (xs.getD #[]).all (permits r · {}) == rs.all (Rule.holds r)

theorem node_sound {xs : Option (Array Gate)} {rs : List Rule} (ok : checkNode xs rs)
    (h : Valid (domain rs) s) (events : EventFlags) :
    (xs.getD #[]).all (permits s · events) = rs.all (Rule.holds s) := by
  obtain ⟨loc,t⟩ := Bool.and_eq_true_iff.mp ok
  rw [gates_eq loc h events,eq_of_beq (List.all_eq_true.mp t _ (cover h).1)]
  have eq (q : Rule) (m : q ∈ rs) : Rule.holds (project s (domain rs)) q = Rule.holds s q := by
    unfold Rule.holds
    rw [← (cover h).2 q.field (by simp [domain]; exact ⟨q,m,rfl⟩)]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun a i m => (eq i m) ▸ a i m,fun a i m => (eq i m).symm ▸ a i m⟩

abbrev Values := Std.HashMap String (List String)

def values (ps : Picks) : Values :=
  ps.fold (fun m _ (key,value) => m.insert key (value :: m[key]?.getD []).eraseDups) {}

def atoms (ps : Picks) (vs : Values) (c : Catalog) (n : Guide.Node) (f : Guide.ConditionFormula) :
    Option (List Atom) :=
  (formulaRefs f).eraseDups.mapM fun (ref,picked) => do
    let school := usesSchoolSave c {n with choiceRef := some ref}
    if picked then
      let (key,value) ← ps[ref.nodeId]?
      return ⟨⟨key,school,← vs[key]?⟩,value,ref.nodeId,true⟩
    return ⟨⟨ref.nodeId,school,[ref.nodeId]⟩,ref.nodeId,ref.nodeId,false⟩

/-- Cross-check variants on the same question. When a physical variant is
available, its carded choices must be enabled. Nested menus may expose
the union. Incomparable variants also require exact exclusion. -/
def variants (ps : Picks) (vs : Values) (nodes : Nodes) (c : Catalog)
    (n : Guide.Node) (ms : Array Guide.Menu) : Option Bool := do
  guard (ms.size > 1)
  let tests ← ms.toList.mapM fun m => do
    let f ← m.availability
    guard (FormulaTruth.localOnly f)
    let as ← atoms ps vs c n f
    let ids ← m.choices.toList.mapM (·.nodeId)
    guard (ids.all nodes.contains)
    return (f,as,ids)
  let exactSet := tests.any fun (_,_,xs) => tests.any fun (_,_,ys) =>
    !xs.all ys.contains && !ys.all xs.contains
  let ds := fields (tests.flatMap fun t => t.2.1)
  return writes nodes ps ds && table nodes n.id ds fun r out =>
    tests.all fun (f,as,ids) => !evalFormula (decode as r) f ||
      (ids.all out.contains && (!exactSet || out.all ids.contains))

/- For a two-hit skill, success is witnessed by any pair. Failure is
witnessed by missing every attempt except possibly one. Distribute the
conjunction only on the success side. The failure side is a union. -/
namespace Mastery

abbrev F := Guide.ConditionFormula
abbrev DNF := List (List F)

def holds (v : F → Bool) (xs : DNF) := xs.any (·.all v)

def pairs : List F → DNF
  | [] => []
  | x::xs => (xs.map fun y => [x,y]) ++ pairs xs

def misses : List F → DNF
  | [] => [[]]
  | [_] => [[]]
  | x::y::xs => (y::xs) :: (misses (y::xs)).map (x :: ·)

private theorem anyFalse {α : Type} (l : List α) : l.any (fun _ => false) = false := by simp

private theorem pair_eq (v : F → Bool) (xs : List F) :
    holds v (pairs xs) = decide (2 ≤ xs.countP v) := by
  induction xs with
  | nil => simp [holds,pairs]
  | cons x xs ih =>
    have one : xs.any v = decide (0 < xs.countP v) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq,List.any_eq_true,List.countP_pos_iff]
    simp only [pairs,holds,List.any_append,List.any_map,Function.comp_def,List.all_cons,
      List.all_nil,Bool.and_true] at *
    rw [List.countP_cons]
    cases h : v x <;> simp only [Bool.false_and,Bool.true_and,anyFalse,ih,one] <;>
      apply Bool.eq_iff_iff.mpr <;> simp only [Bool.or_eq_true,decide_eq_true_eq,if_true,
        Bool.false_eq_true,if_false,false_or,or_false] <;> omega

private theorem miss_eq (v : F → Bool) (xs : List F) :
    holds (fun x => !v x) (misses xs) = !decide (2 ≤ xs.countP v) := by
  have zero (ys : List F) : ys.all (fun x => !v x) = decide (ys.countP v = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true',List.countP_eq_zero,Bool.not_eq_true]
  induction xs using misses.induct with
  | case1 => simp [holds,misses]
  | case2 x => cases h : v x <;> simp [holds,misses,List.countP_cons,h]
  | case3 x y xs ih =>
    simp only [misses,holds,List.any_cons,List.any_map,Function.comp_def] at *
    rw [zero,List.countP_cons v x]
    cases h : v x <;> simp only [Bool.not_true,Bool.not_false,List.all_cons,Bool.false_and,
      Bool.true_and,h,anyFalse,ih] <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.or_eq_true,decide_eq_true_eq,if_true,Bool.false_eq_true,if_false,false_or,or_false,
        Bool.not_eq_true',decide_eq_false_iff_not] <;> omega

def group (b : Bool) : F → DNF
  | .atLeast 2 xs => if b then pairs xs.toList else misses xs.toList
  | f => [[f]]

def terms (b : Bool) : List F → DNF
  | [] => if b then [[]] else []
  | f::fs =>
    let rest := terms b fs
    if b then (group true f).flatMap fun xs => rest.map (xs ++ ·)
    else group false f ++ rest

def expand (b : Bool) : F → DNF
  | .all fs => terms b fs.toList
  | f => group b f

private theorem threshold (e : FormulaEvents) (xs : Array F) :
    evalFormula e (.atLeast 2 xs) = decide (2 ≤ xs.toList.countP (evalFormula e)) := by
  let step := fun (n : Nat) (f : F) => if evalFormula e f then n+1 else n
  have aux (l : List F) (k : Nat) : l.foldl step k = k + l.countP (evalFormula e) := by
    induction l generalizing k with
    | nil => simp
    | cons x l ih =>
      rw [List.foldl_cons,ih,List.countP_cons]
      unfold step
      split <;> omega
  rw [evalFormula,Array.foldl_attach xs step,← Array.foldl_toList,aux,Nat.zero_add]

private theorem group_eq (e : FormulaEvents) (b : Bool) (f : F) :
    holds (fun x => evalFormula e x == b) (group b f) = (evalFormula e f == b) := by
  unfold group
  split
  · cases b <;> simp [threshold,pair_eq,miss_eq]
  · simp [holds]

private theorem terms_eq (e : FormulaEvents) (b : Bool) (fs : List F) :
    holds (fun x => evalFormula e x == b) (terms b fs) = (fs.all (evalFormula e) == b) := by
  induction fs with
  | nil => cases b <;> simp [terms,holds]
  | cons f fs ih =>
    have h := group_eq e b f
    cases b <;> simp only [holds,terms,List.any_append,List.any_flatMap,List.any_map,
      Function.comp_def,List.all_append,List.all_cons,if_true,if_false,Bool.false_eq_true] at *
    · rw [h,ih]; simp
    · have prod (l r : DNF) (v : List F → Bool) :
          (l.any fun a => r.any fun x => v a && v x) = (l.any v && r.any v) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true,Bool.and_eq_true]
        exact ⟨fun ⟨a,m,x,n,i,j⟩ => ⟨⟨a,m,i⟩,x,n,j⟩,fun ⟨⟨a,m,i⟩,x,n,j⟩ => ⟨a,m,x,n,i,j⟩⟩
      rw [prod _ _ (fun a => a.all fun x => evalFormula e x == true),h,ih]
      simp

private theorem expand_eq (e : FormulaEvents) (b : Bool) (f : F) :
    holds (fun x => evalFormula e x == b) (expand b f) = (evalFormula e f == b) := by
  unfold expand
  split
  · rw [terms_eq,evalFormula]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [Array.all_eq_true_iff_forall_mem,List.all_eq_true,Array.mem_toList,Array.mem_attach, true_implies]
    exact ⟨fun h i => h _ i.property,fun h x hx => h ⟨x,hx⟩⟩
  · exact group_eq _ _ _

def resolve (as : List Atom) : F → Option Atom
  | .picked r => match as.filter (fun a => a.id == r.nodeId && a.picked) with
    | [a] => some a
    | _ => none
  | _ => none

variable {as : List Atom} {a : Atom} {f : F} {s : Frame}

private theorem read_atom (h : resolve as f = some a) (s : Frame) :
    a ∈ as ∧ evalFormula (decode as s) f = (a.field.read s == some a.value) := by
  unfold resolve at h
  split at h <;> try contradiction
  rename_i r
  split at h <;> try contradiction
  rename_i x eq
  cases h
  refine ⟨(List.mem_filter.mp (show a ∈ as.filter (fun a => a.id == r.nodeId && a.picked)
    from eq.symm ▸ List.mem_singleton_self _)).1,?_⟩
  let seen := fun (z : FormulaEvents) =>
    z.current.picked.contains r.nodeId || z.loaded.picked.contains r.nodeId
  let hit := fun (a : Atom) => a.field.read s == some a.value
  have aux (l : List Atom) (z : FormulaEvents) :
      seen (l.foldl (addAtom s) z) =
      (seen z || (l.filter (fun a => a.id == r.nodeId && a.picked)).any hit) := by
    induction l generalizing z with
    | nil => simp
    | cons t l ih =>
      rw [List.foldl_cons,ih,List.filter_cons]
      have upd : seen (addAtom s z t) = (seen z || (t.id == r.nodeId && t.picked && hit t)) := by
        unfold addAtom
        split
        · rename_i ne; simp [hit,bne] at ne; simp [hit,ne]
        · rename_i he; simp [bne] at he
          cases hs : t.field.school <;> cases hp : t.picked <;>
            simp [seen,hit,he,hs,hp,Std.HashSet.contains_insert,Bool.or_assoc,Bool.or_left_comm,Bool.or_comm]
      rw [upd]
      split <;> simp_all only [Bool.false_and,Bool.or_false,Bool.true_and,List.any_cons,Bool.or_assoc]
  rw [evalFormula]
  change seen (as.foldl (addAtom s) {}) = _
  rw [aux,eq]
  simp [seen,hit]

/-- Two distinct answers to one question cannot coexist in a frame. -/
def conflict (as : List Atom) (xs : List F) :=
  xs.any fun f => xs.any fun g => match resolve as f,resolve as g with
    | some a,some b => a.field == b.field && a.value != b.value
    | _,_ => false

private theorem compatible {xs : List F} (ok : xs.all (evalFormula (decode as s))) :
    conflict as xs = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨f,hf,more⟩ := List.any_eq_true.mp bad
  obtain ⟨g,hg,clash⟩ := List.any_eq_true.mp more
  split at clash <;> try contradiction
  rename_i a b l r
  have x := List.all_eq_true.mp ok f hf
  have y := List.all_eq_true.mp ok g hg
  rw [(read_atom l s).2] at x
  rw [(read_atom r s).2] at y
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at x y clash
  rw [clash.1,y] at x
  exact clash.2 (Option.some.inj x.symm)

/-- Check the whole unary truth table, including an absent answer.
    In particular, a different answer can be a legitimate miss. -/
def literal (as : List Atom) (b : Bool) (f : F) (g : Gate) :=
  (resolve as f).any fun a => g.kind == "history" && g.key == some a.field.key &&
    (g.school == some true) == a.field.school &&
    (none :: a.field.values.map some).all fun v =>
      g.accepts.any (·.contains v) == ((v == some a.value) == b)

private theorem literal_eq {b : Bool} {g : Gate} (ok : literal as b f g)
    (h : Valid (fields as) s) (events : EventFlags) :
    permits s g events = (evalFormula (decode as s) f == b) := by
  unfold literal at ok
  cases eq : resolve as f with
  | none => simp [eq] at ok
  | some a =>
    obtain ⟨mem,ev⟩ := read_atom eq s
    simp only [eq,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨kind,key⟩,school⟩,test⟩ := ok
    have m : a.field.read s ∈ none :: a.field.values.map some := by
      have good := h _ (inFields mem)
      cases v : a.field.read s <;> simp_all
    rw [ev]
    simpa only [permits,Id.run,kind,key,school,Option.getD_some,Field.read] using
      eq_of_beq (List.all_eq_true.mp test _ m)

def represents (nodes : Nodes) (as : List Atom) (id : String) (b : Bool) (xs : List F) (e : Edge) :=
  e.to == id && e.unresolved != some true &&
  nodes[e.to]?.any (fun n => (n.gates.getD #[]).isEmpty) &&
  xs.all (fun f => (e.gates.getD #[]).toList.any (literal as b f)) &&
  (e.gates.getD #[]).all fun g => xs.any fun f => literal as b f g

variable {nodes : Nodes} {id : String} {b : Bool} {xs : List F} {e : Edge}

private theorem represents_eq (ok : represents nodes as id b xs e)
    (h : Valid (fields as) s) (events : EventFlags) :
    destination nodes s events e =
      if xs.all (fun f => evalFormula (decode as s) f == b) then some id else none := by
  simp only [represents,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨toId,res⟩,child⟩,l⟩,r⟩ := ok
  have eq : (e.gates.getD #[]).all (permits s · events) =
      xs.all (fun f => evalFormula (decode as s) f == b) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro a
      apply List.all_eq_true.mpr
      intro f m
      obtain ⟨g,mg,lit⟩ := List.any_eq_true.mp (List.all_eq_true.mp l f m)
      rw [← literal_eq lit h events]
      exact Array.all_eq_true_iff_forall_mem.mp a g (Array.mem_toList.mp mg)
    · intro a
      apply Array.all_eq_true_iff_forall_mem.mpr
      intro g mg
      obtain ⟨f,m,lit⟩ := List.any_eq_true.mp (Array.all_eq_true_iff_forall_mem.mp r g mg)
      rw [literal_eq lit h events]
      exact List.all_eq_true.mp a f m
  cases get : nodes[e.to]? with
  | none => simp [get] at child
  | some t =>
    simp [get] at child
    simp only [destination,get,eq,child,bne,res,guard]
    cases hv : xs.all (fun f => evalFormula (decode as s) f == b) <;> simp [toId,child,res] <;> rfl

def cubes (as : List Atom) (b : Bool) (f : F) :=
  (expand b f).filter fun xs => !(b && conflict as xs)

private theorem cubes_eq (as : List Atom) (s : Frame) (f : F) (b : Bool) :
    holds (fun x => evalFormula (decode as s) x == b) (cubes as b f) =
      (evalFormula (decode as s) f == b) := by
  rw [← expand_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [holds,cubes,List.any_eq_true,List.mem_filter]
  refine ⟨fun ⟨x,hx,v⟩ => ⟨x,hx.1,v⟩,fun ⟨x,hx,v⟩ => ⟨x,⟨hx,?_⟩,v⟩⟩
  cases b
  · simp
  · simp at v
    have yes : x.all (evalFormula (decode as s)) := List.all_eq_true.mpr v
    simp [compatible yes]

private theorem singleton {l : List String} {x : String} (mem : x ∈ l)
    (only : ∀ y ∈ l, y = x) : l.eraseDups = [x] := by
  have loop (ys : List String) (h : ∀ y ∈ ys, y = x) :
      List.eraseDups.loop ys [x] = [x] := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [h y (.head _), List.eraseDups.loop]
      simpa using ih (fun z m => h z (.tail _ m))
  cases l with
  | nil => contradiction
  | cons y ys =>
    rw [only y (.head _)]
    exact loop ys (fun z m => only z (.tail _ m))

/-- Both inclusions matter. Every feasible cube needs a compiled edge
and every compiled edge must implement a cube with the correct polarity. -/
def check (nodes : Nodes) (src : String) (as : List Atom) (f : F) (yes no : String) :=
  nodes[src]?.any fun n =>
    let win := cubes as true f
    let lose := cubes as false f
    let paths := fun (b : Bool) => if b then win else lose
    let matchesEdge := fun b => represents nodes as (if b then yes else no) b
    [true,false].all (fun b => (paths b).all fun xs => n.edges.toList.any (matchesEdge b xs)) &&
    n.edges.toList.all fun edge => [true,false].any fun b => (paths b).any fun xs => matchesEdge b xs edge

/-- All legal assignments, including unsuccessful attempts and arbitrary
unrelated observations. No reachability or witness premise is required. -/
theorem check_sound {src yes no : String} (ok : check nodes src as f yes no)
    (valid : Valid (fields as) s) (events : EventFlags) :
    enabled nodes s src events =
      [if evalFormula (decode as s) f then yes else no] := by
  unfold check at ok
  unfold enabled
  cases get : nodes[src]? with
  | none => simp [get] at ok
  | some n =>
    simp only [get,Option.any_some,Bool.and_eq_true] at ok
    have paths (v : Bool) : (if v then cubes as true f else cubes as false f) = cubes as v f := by
      cases v <;> rfl
    simp only [paths] at ok
    let b := evalFormula (decode as s) f
    apply singleton
    · have winner := cubes_eq as s f b
      rw [show evalFormula (decode as s) f = b from rfl,beq_self_eq_true] at winner
      obtain ⟨xs,m,hits⟩ := List.any_eq_true.mp winner
      have mb : b ∈ [true,false] := by cases b <;> simp
      obtain ⟨edge,me,rep⟩ := List.any_eq_true.mp (List.all_eq_true.mp
        (List.all_eq_true.mp ok.1 b mb) xs m)
      exact List.mem_filterMap.mpr ⟨edge,me,by rw [represents_eq rep valid events,if_pos hits]⟩
    · intro y hy
      obtain ⟨edge,me,dst⟩ := List.mem_filterMap.mp hy
      obtain ⟨v,_,w⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok.2 edge me)
      obtain ⟨xs,m,rep⟩ := List.any_eq_true.mp w
      rw [represents_eq rep valid events] at dst
      split at dst <;> try contradiction
      rename_i hits
      have eq := cubes_eq as s f v
      rw [show holds _ _ = true from List.any_eq_true.mpr ⟨xs,m,hits⟩] at eq
      rw [eq_of_beq eq.symm]
      exact (Option.some.inj dst).symm

/-- A retry can replace an earlier skill answer. In that case require
one and the same decisive set of attempts, with the same polarity, in
both logs. A coincidentally equal enabled destination is insufficient. -/
def decisive (f : F) (a d : FormulaEvents) :=
  [false,true].any fun b => (expand b f).any fun xs =>
    xs.all fun x => evalFormula a x == b && evalFormula d x == b

theorem decisive_sound {a d : FormulaEvents} (ok : decisive f a d) :
    evalFormula a f = evalFormula d f := by
  obtain ⟨b,_,m⟩ := List.any_eq_true.mp ok
  obtain ⟨xs,h,good⟩ := List.any_eq_true.mp m
  have force (e : FormulaEvents) (w : ∀ x ∈ xs, evalFormula e x == b) :
      evalFormula e f = b := by
    apply eq_of_beq
    rw [← expand_eq]
    exact List.any_eq_true.mpr ⟨xs,h,List.all_eq_true.mpr w⟩
  exact (force a fun x i => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good x i)).1).trans
    (force d fun x i => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp good x i)).2).symm

end Mastery

def dispatch (nodes : Nodes) (n : Guide.Node) (f : Guide.ConditionFormula)
    (as : List Atom) (yes no : String) :=
  FormulaTruth.localOnly f &&
    if (fields as).foldl (fun size d => size * (d.values.length+1)) 1 > 50000 then
      Mastery.check nodes n.id as f yes no
    else table nodes n.id (fields as) fun r out =>
      out == [if evalFormula (decode as r) f then yes else no]

/-- Compose the independent VM prefix theorem with the compiled table.
The frame must represent the referenced observations at this stage.
The archive method, unlike a local prefix, requires a saved session. -/
theorem dispatch_sound {p : Program} {c : Catalog} {n : Guide.Node} {f : Guide.ConditionFormula}
    {as : List Atom} {yes no : String} {v : State} {m : Choices} {es : FormulaEvents}
    {b : Bool} {z : CardSite} (ok : dispatch nodes n f as yes no)
    (truth : FormulaTruth.certify p c n f)
    (run : FormulaTruth.Prefix p (FormulaTruth.references c f) v m es (FormulaTruth.method c n))
    (arm : z ∈ formulaGuards c n b) (hit : z.site.matches v .advance)
    (valid : Valid (fields as) s) (events : EventFlags)
    (agree : let a := FormulaTruth.collect (FormulaTruth.earlier (FormulaTruth.references c f)
        z.site.order) v .advance m es
      let d := decode as s
      ∀ r ∈ formulaRefs f, FormulaTruth.Same r.1.nodeId a.current d.current ∧
        FormulaTruth.Same r.1.nodeId a.loaded d.loaded) :
    enabled nodes s n.id events = [if b then yes else no] := by
  obtain ⟨loc,t⟩ := Bool.and_eq_true_iff.mp ok
  have eq := FormulaTruth.certify_sound truth run arm hit
  rw [FormulaTruth.local_eval f _ (decode as s) _ loc] at eq
  · split at t
    · exact (Mastery.check_sound t valid events).trans (by rw [eq])
    · apply (eq_of_beq (table_sound t valid events)).trans
      rw [decode_project valid,eq]
  · exact agree

/-- An occurrence is represented by a surviving writer in the correct bank.
A repeated choice may overwrite a previous answer, so test both inclusion
directions against the independent strict-prefix log at the arm. -/
private def represents (as : List Atom) (s : Frame) (id : String) (school picked : Bool) :=
  as.any fun a => a.field.read s == some a.value && a.id == id &&
    a.field.school == school && (!picked || a.picked)

def faithful (as : List Atom) (s : Frame) (f : Guide.ConditionFormula) (log : FormulaEvents) :=
  (formulaRefs f).all fun (r,_) =>
    let bank := fun (b : Bool) (h : FormulaEventSet) =>
      h.observed.contains r.nodeId == represents as s r.nodeId b false &&
      h.picked.contains r.nodeId == represents as s r.nodeId b true
    bank false log.current && bank true log.loaded

private def retained (as : List Atom) (s : Frame) (a : Atom) (hit : Bool) :=
  if a.field.read s == some a.value then hit else !hit || as.any fun b =>
    a.field.key == b.field.key && b.field.read s == some b.value

private def replacements (as : List Atom) (s : Frame) (log : FormulaEvents) :=
  as.all fun a =>
    let hit := log.current.picked.contains a.id
    a.picked && !a.field.school && !log.loaded.observed.contains a.id &&
      log.current.observed.contains a.id == hit && retained as s a hit

/-- The mastery panel can be revisited. The cumulative log must justify
every retained answer, and each lost answer must have another witnessed
answer to that very question. No waiver for a missing key or bank leak. -/
def compatibleLog (as : List Atom) (s : Frame) (f : Guide.ConditionFormula) (log : FormulaEvents) :=
  faithful as s f log ||
    (replacements as s log && Mastery.decisive f log (decode as s))

private theorem writers (as : List Atom) (s : Frame) (id : String) (school picked : Bool) :
    let read := fun (h : FormulaEvents) =>
      let z := if school then h.loaded else h.current
      (if picked then z.picked else z.observed).contains id
    read (decode as s) = represents as s id school picked := by
  intro read
  suffices ∀ h, read (as.foldl (addAtom s) h) = (read h || represents as s id school picked) by
    simpa [read,decode] using this ({} : FormulaEvents)
  induction as with
  | nil => simp [represents]
  | cons a as ih =>
    intro h
    rw [List.foldl_cons,ih]
    have step : read (addAtom s h a) = (read h || represents [a] s id school picked) := by
      by_cases eq : a.field.read s = some a.value
      · cases school <;> cases picked <;> cases b : a.field.school <;> cases k : a.picked <;>
          simp [read,addAtom,eq,b,k,represents,Std.HashSet.contains_insert,Bool.or_comm,eq_comm]
      · simp [addAtom,represents,eq]
    rw [step]
    simp [represents,Bool.or_assoc]

/-- The input rows end at the source snapshot. The independent VM arm
may follow at a different cursor or a later stage of the same step. -/
theorem replay_dispatch_sound {p : Program} {c : Catalog} {n : Guide.Node}
    {f : Guide.ConditionFormula} {as : List Atom} {yes no : String} {ps : Picks}
    {v : State} {m : Choices} {es : FormulaEvents} {b : Bool} {z : CardSite}
    (ok : dispatch nodes n f as yes no) (closed : writes nodes ps (fields as))
    (truth : FormulaTruth.certify p c n f)
    (run : FormulaTruth.Prefix p (FormulaTruth.references c f) v m es (FormulaTruth.method c n))
    (arm : z ∈ formulaGuards c n b) (hit : z.site.matches v .advance)
    (rows : List ReplayEvent) (events : EventFlags)
    (checked : compatibleLog as (rows.foldl (replay nodes ps) {}) f
      (FormulaTruth.collect (FormulaTruth.earlier (FormulaTruth.references c f)
        z.site.order) v .advance m es)) :
    enabled nodes (rows.foldl (replay nodes ps) {}) n.id events = [if b then yes else no] := by
  have valid := replay_valid closed rows
  rcases Bool.or_eq_true_iff.mp checked with strict|retry
  case inr =>
    have same := Mastery.decisive_sound (Bool.and_eq_true_iff.mp retry).2
    obtain ⟨loc,t⟩ := Bool.and_eq_true_iff.mp ok
    have eq := FormulaTruth.certify_sound truth run arm hit
    rw [FormulaTruth.local_eval f _ (FormulaTruth.collect (FormulaTruth.earlier
      (FormulaTruth.references c f) z.site.order) v .advance m es)
      (by intro r mem; exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩) loc,same] at eq
    split at t
    · exact (Mastery.check_sound t valid events).trans (by rw [eq])
    · apply (eq_of_beq (table_sound t valid events)).trans
      rw [decode_project valid,eq]
  apply dispatch_sound ok truth run arm hit valid events
  dsimp only
  intro r mem
  have h := List.all_eq_true.mp strict r mem
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  simp only [FormulaTruth.Same,h.1.1,h.1.2,h.2.1,h.2.2]
  exact ⟨⟨(writers _ _ _ false false).symm,(writers _ _ _ false true).symm⟩,
    ⟨(writers _ _ _ true false).symm,(writers _ _ _ true true).symm⟩⟩

/-- Read just one observation bit. Tracking the two kinds separately
prevents an ordinary visit from being promoted to a player choice. -/
private def bit (id : String) (pick : Bool) (h : FormulaEventSet) :=
  (if pick then h.picked else h.observed).contains id

private def fires (id : String) (pick : Bool) (xs : List CardSite) (v : State)
    (a : Action) (m : Choices) :=
  xs.any fun z => z.matches v a m && z.id == id &&
    (!pick || (z.site.action matches some (.choose _)))

private theorem collect_bit (id : String) (pick : Bool) (xs : List CardSite)
    (v : State) (a : Action) (m : Choices) (h : FormulaEvents) :
    bit id pick (FormulaTruth.collect xs v a m h).current =
      (bit id pick h.current || fires id pick xs v a m) ∧
    (FormulaTruth.collect xs v a m h).saved = h.saved ∧
    (FormulaTruth.collect xs v a m h).loaded = h.loaded := by
  induction xs generalizing h with
  | nil => simp [FormulaTruth.collect,fires]
  | cons z xs ih =>
    change bit id pick (FormulaTruth.collect xs v a m
      (if z.matches v a m then h.record z else h)).current = _ ∧ _
    have step : bit id pick (h.record z).current =
        (bit id pick h.current || (z.id == id && (!pick || (z.site.action matches some (.choose _))))) := by
      cases pick <;> cases e : z.site.action with
      | none => simp [bit,FormulaEvents.record,e,Std.HashSet.contains_insert,Bool.or_comm]
      | some act => cases act <;> simp [bit,FormulaEvents.record,e,Std.HashSet.contains_insert,Bool.or_comm]
    cases hit : z.matches v a m <;>
      simp only [FormulaTruth.collect,List.foldl_cons,hit,if_true,Bool.false_eq_true,if_false] at ih ⊢
    · simpa [fires,hit] using ih h
    · have t := ih (h.record z)
      rw [step,Bool.or_assoc] at t
      simpa [fires,hit,FormulaEvents.record] using t

/-- The current visit, committed visit and restored visit for one atom.
The planner retains the committed map across entry, but the formula
cannot read it until the restore instruction executes. -/
structure Visits where
  now : Bool
  saved : Bool
  loaded : Bool
  deriving DecidableEq

private def bits (id : String) (k : Bool) (e : FormulaEvents) : Visits :=
  ⟨bit id k e.current, bit id k e.saved, bit id k e.loaded⟩

private def image (as : List Atom) (s : Frame) (loaded : Bool) (id : String) (k : Bool) : Visits :=
  let read := fun (h : History) => as.any fun a =>
    a.id == id && (!k || a.picked) && h[a.field.key]? == some a.value
  ⟨read s.current, read s.school, loaded && read s.school⟩

private def updateVisits (p : Program) (v : State) (a : Action) (hit : Bool) (r : Visits) :=
  let r := if a matches .enter _ then {r with now := false, loaded := false} else r
  let r := {r with now := r.now || hit}
  match a,v.cursor with
  | .advance,some pos =>
    let r := if schoolTransfer p pos true then {r with saved := r.now} else r
    if schoolTransfer p pos false then {r with loaded := r.saved} else r
  | _,_ => r

private theorem update_bits (p : Program) (xs : List CardSite) (v : State) (a : Action)
    (m : Choices) (e : FormulaEvents) (id : String) (k : Bool) :
    bits id k (FormulaTruth.record p xs v a m e) =
      updateVisits p v a (fires id k xs v a m) (bits id k e) := by
  have h := collect_bit id k xs v a m (if a matches .enter _ then e.onEnter else e)
  unfold FormulaTruth.record FormulaTruth.update updateVisits
  cases a <;> simp only [Bool.false_eq_true,if_false,if_true] at h ⊢
  case advance =>
    cases v.cursor with
    | none => simp [bits,h.1,h.2.1,h.2.2]
    | some pos =>
      cases a : schoolTransfer p pos true <;> cases b : schoolTransfer p pos false <;>
        simp [bits,FormulaEvents.transfer,a,b,h.1,h.2.1,h.2.2]
  all_goals simp [bits,h.1,h.2.1,h.2.2] <;> simp [FormulaEvents.onEnter,bit]

/-- Local writer obligations. Each VM step emits a block of actual
planner rows. A hit must install a writer, a miss must preserve the bit.
This law depends only on the incoming frame and the current instruction,
never on the accumulated formula log. A destructive retry need not meet
this stronger law and can instead use a common decisive clause. -/
inductive Aligned (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (nodes : Nodes) (ps : Picks) (as : List Atom) :
    State → Choices → FormulaEvents → List ReplayEvent → Bool → Prop where
  | start (v : State) (m : Choices) : Aligned p c f nodes ps as v m {} [] false
  | step {v t m e rows loaded a} (prev : Aligned p c f nodes ps as v m e rows loaded)
      (legal : transition p v a = some t) (block : List ReplayEvent) (restored : Bool)
      (localWrite : ∀ r ∈ formulaRefs f, ∀ k,
        let id := r.1.nodeId
        image as (block.foldl (replay nodes ps) (rows.foldl (replay nodes ps) {})) restored id k =
          updateVisits p v a (fires id k (FormulaTruth.references c f) v a m)
            (image as (rows.foldl (replay nodes ps) {}) loaded id k)) :
      Aligned p c f nodes ps as t (recordChoice p m v a)
        (FormulaTruth.record p (FormulaTruth.references c f) v a m e) (rows ++ block) restored

theorem Aligned.faithful {p : Program} {c : Catalog} {f : Guide.ConditionFormula}
    {as : List Atom} {ps : Picks} {v : State} {m : Choices} {e : FormulaEvents}
    {rows : List ReplayEvent} {loaded : Bool}
    (path : Aligned p c f nodes ps as v m e rows loaded) (order : Nat)
    (snapshot : Frame)
    (stage : ∀ r ∈ formulaRefs f, ∀ k,
      let id := r.1.nodeId
      let old := image as (rows.foldl (replay nodes ps) {}) loaded id k
      represents as snapshot id false k = (old.now ||
        fires id k (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m) ∧
      represents as snapshot id true k = old.loaded) :
    faithful as snapshot f (FormulaTruth.collect
      (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m e) := by
  apply List.all_eq_true.mpr
  intro r mem
  have inv (k : Bool) : bits r.1.nodeId k e =
      image as (rows.foldl (replay nodes ps) {}) loaded r.1.nodeId k := by
    clear stage
    induction path with
    | start => simp [bits,bit,image,List.any_eq_false]
    | step _ _ _ _ w ih =>
      rw [update_bits,ih,List.foldl_append]
      exact (w r mem k).symm
  have eq (k : Bool) :=
    collect_bit r.1.nodeId k (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m e
  have matchBit (k : Bool) := stage r mem k
  simp only [← inv] at matchBit
  have both (k : Bool) :
      let h := FormulaTruth.collect (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m e
      bit r.1.nodeId k h.current = represents as snapshot r.1.nodeId false k ∧
      bit r.1.nodeId k h.loaded = represents as snapshot r.1.nodeId true k := by
    exact ⟨(eq k).1.trans (matchBit k).1.symm,by rw [(eq k).2.2]; exact (matchBit k).2.symm⟩
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨⟨(both false).1,(both true).1⟩,⟨(both false).2,(both true).2⟩⟩

/-- Project emitted layers independently of the VM site predicates. A pick
requires an answer binding, even when the card was also marked seen. -/
private def emitted (ps : Picks) (block : List ReplayEvent) (id : String) (pick : Bool) :=
  (!pick || ps.contains id) && block.any fun
    | .cards _ ids _ => ids.contains id
    | _ => false

private def checkHits (ps : Picks) (block : List ReplayEvent) (xs : List CardSite)
    (v : State) (a : Action) (m : Choices) (id : String) (k : Bool) :=
  emitted ps block id k == fires id k xs v a m

/-- Interruption never finishes a partial restore. A subsequent title
entry forgets the loaded view but preserves the committed school map. -/
def loadMarker (loaded : Bool) : ReplayEvent → Bool
  | .enter _ => false
  | .transfer false => true
  | _ => loaded

/-- The two checks have different inputs. Check the layer contents against
the VM, then check the planner write against those layers, including misses.
The restored bank is unavailable from entry until an actual load marker. -/
def checkBlock (p : Program) (nodes : Nodes) (ps : Picks) (as : List Atom)
    (c : Catalog) (f : Guide.ConditionFormula) (v : State) (a : Action) (m : Choices)
    (s : Frame) (loaded : Bool) (block : List ReplayEvent) :=
  (formulaRefs f).all fun r => [false,true].all fun k =>
    let id := r.1.nodeId
    checkHits ps block (FormulaTruth.references c f) v a m id k &&
    image as (block.foldl (replay nodes ps) s) (block.foldl loadMarker loaded) id k ==
      updateVisits p v a (emitted ps block id k) (image as s loaded id k)

/-- Only layers preceding the arm are visible. In particular a simultaneous
writer cannot justify an earlier source snapshot. -/
def checkStage (ps : Picks) (as : List Atom) (c : Catalog) (f : Guide.ConditionFormula)
    (v : State) (m : Choices) (s : Frame) (loaded : Bool) (before : List ReplayEvent)
    (order : Nat) (snapshot : Frame) :=
  (formulaRefs f).all fun r => [false,true].all fun k =>
    let id := r.1.nodeId
    let old := image as s loaded id k
    checkHits ps before (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m id k &&
    represents as snapshot id false k == (old.now || emitted ps before id k) &&
    represents as snapshot id true k == old.loaded

variable {p : Program} {c : Catalog} {f : Guide.ConditionFormula} {as : List Atom}
  {ps : Picks} {v : State} {m : Choices} {e : FormulaEvents} {rows : List ReplayEvent}
  {loaded : Bool} {q : SkipBypass.Spec} {l : SchoolArchive.Log}

private def nextHit (a : Action) (old hit : Bool) :=
  (if a matches .enter _ then false else old) || hit

/-- Unlike the exact image, the old cumulative bit may be unknown after
a replacement. Check both possible values locally, without reading a VM
log. No observation-only writer can stand in for a menu answer. -/
def checkRetry (nodes : Nodes) (ps : Picks) (as : List Atom) (xs : List CardSite)
    (v : State) (a : Action) (m : Choices) (s : Frame) (block : List ReplayEvent) :=
  let after := block.foldl (replay nodes ps) s
  as.all fun x =>
    let hit := emitted ps block x.id true
    (!hit || x.field.read after == some x.value) &&
    hit == fires x.id false xs v a m && hit == fires x.id true xs v a m &&
    [false,true].all fun old => !retained as s x old ||
      retained as after x (nextHit a old hit)

/-- A fresh execution and its emitted rows. A destructive retry has a
different invariant: every lost pick still has a witnessed replacement
at the same key. Decisiveness is tested only at the consuming arm. -/
inductive Checked (p : Program) (c : Catalog) (f : Guide.ConditionFormula)
    (nodes : Nodes) (ps : Picks) (as : List Atom) (q : SkipBypass.Spec) (retry : Bool) :
    State → Choices → FormulaEvents → SchoolArchive.Log → List ReplayEvent → Bool → Prop where
  | start (names : NameMode) : Checked p c f nodes ps as q retry {names} {} {} {} [] false
  | step {v t m e l rows loaded a} (prev : Checked p c f nodes ps as q retry v m e l rows loaded)
      (legal : transition p v a = some t) (block : List ReplayEvent)
      (ok : if retry then
          checkRetry nodes ps as (FormulaTruth.references c f) v a m (rows.foldl (replay nodes ps) {}) block
        else checkBlock p nodes ps as c f v a m (rows.foldl (replay nodes ps) {}) loaded block) :
      Checked p c f nodes ps as q retry t (recordChoice p m v a)
        (FormulaTruth.record p (FormulaTruth.references c f) v a m e)
        (SchoolArchive.observe p q v a m l) (rows ++ block) (block.foldl loadMarker loaded)

theorem Checked.aligned (path : Checked p c f nodes ps as q false v m e l rows loaded) :
    Aligned p c f nodes ps as v m e rows loaded := by
  induction path with
  | start => exact .start _ _
  | step _ legal block ok ih =>
    refine .step ih legal block (block.foldl loadMarker _) ?_
    simp only [Bool.false_eq_true,if_false,checkBlock,List.all_eq_true,Bool.and_eq_true,checkHits,beq_iff_eq] at ok
    exact fun r hr k =>
      let h := ok r hr k (by cases k <;> decide)
      h.2.trans (congrArg (fun hit => updateVisits _ _ _ hit _) h.1)

theorem Checked.session {retry : Bool} (path : Checked p c f nodes ps as q retry v m e l rows loaded) :
    SchoolArchive.Session p (FormulaTruth.references c f) q v m e l := by
  induction path with
  | start => exact .fresh _
  | step _ legal _ _ ih => exact .step ih legal

theorem Checked.strict (path : Checked p c f nodes ps as q false v m e l rows loaded)
    {before : List ReplayEvent} {order : Nat} {snapshot : Frame}
    (ok : checkStage ps as c f v m (rows.foldl (replay nodes ps) {}) loaded before order snapshot) :
    compatibleLog as snapshot f (FormulaTruth.collect
      (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m e) := by
  refine Bool.or_eq_true_iff.mpr (.inl (path.aligned.faithful order snapshot ?_))
  simp only [checkStage,List.all_eq_true,Bool.and_eq_true,checkHits,beq_iff_eq] at ok
  exact fun r hr k =>
    let h := ok r hr k (by cases k <;> decide)
    ⟨h.1.2.trans (congrArg (fun hit => _ || hit) h.1.1),h.2⟩

private theorem current_bit (p : Program) (xs : List CardSite) (v : State) (a : Action)
    (m : Choices) (e : FormulaEvents) (id : String) (k : Bool) :
    bit id k (FormulaTruth.record p xs v a m e).current =
      nextHit a (bit id k e.current) (fires id k xs v a m) := by
  have h := congrArg Visits.now (update_bits p xs v a m e id k)
  cases a <;> cases pos : v.cursor <;> simpa [bits,nextHit,updateVisits,pos,apply_ite Visits.now] using h

private theorem Checked.retention (path : Checked p c f nodes ps as q true v m e l rows loaded)
    (x : Atom) (hx : x ∈ as) :
    bit x.id false e.current = bit x.id true e.current ∧
    retained as (rows.foldl (replay nodes ps) {}) x (bit x.id true e.current) := by
  induction path with
  | start => simp [retained,Field.read,bit]
  | step _ _ _ ok ih =>
    simp only [if_true,checkRetry,List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rw [current_bit,current_bit,ih.1,← (ok x hx).1.1.2,← (ok x hx).1.2,List.foldl_append]
    exact ⟨rfl,(Bool.or_eq_true_iff.mp ((ok x hx).2 _ (by simp))).resolve_left (by simp [ih.2])⟩

theorem Checked.retry (path : Checked p c f nodes ps as q true v m e l rows loaded)
    {pos : Cursor} (pc : v.cursor = some pos) (off : FormulaTruth.away (FormulaTruth.references c f) pos)
    (scope : as.all fun x => x.picked && !x.field.school && !e.loaded.observed.contains x.id)
    (order : Nat) (decisive : Mastery.decisive f e (decode as (rows.foldl (replay nodes ps) {}))) :
    compatibleLog as (rows.foldl (replay nodes ps) {}) f (FormulaTruth.collect
      (FormulaTruth.earlier (FormulaTruth.references c f) order) v .advance m e) := by
  rw [FormulaTruth.earlier_away off pc]
  refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨?_,decisive⟩))
  exact List.all_eq_true.mpr fun x hx => Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp scope x hx,beq_iff_eq.mpr (path.retention x hx).1⟩,
      (path.retention x hx).2⟩

theorem Checked.prefix {retry : Bool} (path : Checked p c f nodes ps as q retry v m e l rows loaded)
    {school : Guide.SchoolSave} {start pos : Cursor} {gate : Expr}
    (archive : SchoolArchive.check p school start gate) (pc : v.cursor = some pos)
    (n : Guide.Node) : FormulaTruth.Prefix p (FormulaTruth.references c f) v m e (FormulaTruth.method c n) := by
  obtain ⟨_,_,data⟩ := (SchoolArchive.session_sound archive path.session).1
  rw [pc] at data
  cases FormulaTruth.method c n <;> first | exact data.1.formula | exact FormulaArchive.of_session path.session

/-- A single VM execution supplies both the archive prefix and the arm log.
The source may precede the arm, so replay the source prefix separately. -/
theorem Checked.dispatch_sound {retry : Bool} (path : Checked p c f nodes ps as q retry v m e l rows loaded)
    {school : Guide.SchoolSave} {start pos : Cursor} {gate : Expr}
    (archive : SchoolArchive.check p school start gate) (pc : v.cursor = some pos)
    {n : Guide.Node} {yes no : String} {b : Bool} {z : CardSite}
    (ok : dispatch nodes n f as yes no) (closed : writes nodes ps (fields as))
    (truth : FormulaTruth.certify p c n f)
    (arm : z ∈ formulaGuards c n b) (hit : z.site.matches v .advance)
    (before : List ReplayEvent) (events : EventFlags)
    (stage : if retry then FormulaTruth.away (FormulaTruth.references c f) pos ∧
        (as.all fun x => x.picked && !x.field.school && !e.loaded.observed.contains x.id) ∧
        Mastery.decisive f e (decode as (rows.foldl (replay nodes ps) {})) ∧ before = []
      else checkStage ps as c f v m (rows.foldl (replay nodes ps) {}) loaded before z.site.order
        ((rows ++ before).foldl (replay nodes ps) {})) :
    enabled nodes ((rows ++ before).foldl (replay nodes ps) {}) n.id events = [if b then yes else no] := by
  apply replay_dispatch_sound ok closed truth (path.prefix archive pc n) arm hit
  cases retry with
  | false => exact path.strict (before := before) stage
  | true =>
    simp only [if_true] at stage
    simpa only [stage.2.2.2,List.append_nil] using path.retry pc stage.1 stage.2.1 z.site.order stage.2.2.1

/-- Read the repeated test via the earlier observed card. Its identity
comes from the scoped catalog, never from the candidate history key. -/
private def earlierTest (c : Catalog) (n : Guide.Node) : Option Guide.Ref := do
  let sec ← c.sectionsByNode[n.id]?
  let ch ← c.chapters[sec]?
  let site ← ch.nodes.find? fun x => (sitesFor c x.id).any fun z =>
    z.site.cursor == ⟨421,7⟩ && z.site.branch == some (.bin .eq (.read ⟨.f,9⟩) (.lit 1),true)
  return ⟨sec,site.id⟩

/-- A displayed question can project a conjunct or cite an earlier guard.
Resolve the declared source in the supplied VM, then compare its actual
test term with the catalog observation used to interpret the arms. -/
def guards (p : Program) (c : Catalog) (n : Guide.Node) : Bool :=
  (c.conditionTests[n.id]?.getD #[]).all fun (site,expected) =>
    (n.scriptPoints.getD #[]).any fun pt =>
      let valid : R Bool := do
        let atCard ← atLine p (← sceneId pt.scene) pt.line
        unless atCard == site.cursor && pt.stage.getD 0 == site.stage do return false
        let g := pt.predicate.getD {scene := pt.scene, line := pt.line, taken := true}
        let pos ← atLine p (← sceneId g.scene) g.line
        let some (.test raw dst) := (p.fetch pos).map Instr.op | return false
        unless guardAt p pos raw pos.pc && (p.fetch {pos with pc := dst}).isSome do return false
        let (term,b) ← sourceGuard p g
        let e := if b then term else .bin .eq term (.lit 0)
        return match pt.conjunct with
          | none => e == expected
          | some k => (conjuncts e)[k]? == some expected
      valid.toOption == some true

def answer (s : Frame) (r : Guide.SchoolRecord) :=
  let a := r.answers.find? fun a =>
    (a.flags.any fun i => s.g i != 0) &&
    ((a.require.getD #[]).all fun i => s.g i != 0) &&
    ((a.absent.getD #[]).all fun i => s.g i == 0)
  (a.map (·.value)).orElse fun _ => r.fallback

/-- A saved observation has no alternative answer. Bind its decoder
to the register restored for the actual projected VM guard. -/
def archived (r : Guide.SchoolRecord) (term : Expr) :=
  SchoolArchive.pairs.any fun (i,j) =>
    term == .bin .eq (.read ⟨.f,i⟩) (.lit 1) &&
    r == {question := r.question,answers := #[{flags := #[j],value := r.question}],fallback := none}

theorem archived_sound {r : Guide.SchoolRecord} {term : Expr} (ok : archived r term)
    {p : Program} {school : Guide.SchoolSave} {start : Cursor} {gate : Expr} {t : State}
    (checked : SchoolArchive.check p school start gate) (idle : t.cursor = none)
    (enter : gate.eval t.regs ≠ 0)
    (bits : ∀ j ∈ r.answers.toList.flatMap (·.flags.toList),
      t.regs.read ⟨.g,j⟩ = 0 ∨ t.regs.read ⟨.g,j⟩ = 1) :
    ∃ v u, transition p t (.enter 1) = some v ∧ SchoolArchive.Run p v [] u ∧
      u.cursor = some ⟨6800,14⟩ ∧
      answer {regs := t.regs} r = (if term.eval u.regs != 0 then some r.question else none) := by
  obtain ⟨v,u,step,run,pos,restored⟩ := SchoolArchive.restore_sound checked idle enter
  refine ⟨v,u,step,run,pos,?_⟩
  obtain ⟨⟨i,j⟩,mem,h⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  have eq : u.regs.read ⟨.f,i⟩ = t.regs.read ⟨.g,j⟩ := restored (i,j) mem
  rw [h.1,h.2]
  rcases bits j (by rw [h.2]; simp) with val|val <;>
    simp [answer,Frame.g,Expr.eval,eq,truth,val,Option.orElse]

def bitRecord (r : Guide.SchoolRecord) :=
  (r.answers.toList.flatMap (·.flags.toList)).all fun j => [58,63].contains j

/-- For the two observed aliases the program itself supplies the binary
premise, even after repeated saves. No imported state is assumed fresh. -/
theorem archived_session_sound {r : Guide.SchoolRecord} {term : Expr}
    (ok : archived r term) (allowed : bitRecord r)
    {p : Program} {school : Guide.SchoolSave} {start : Cursor} {gate : Expr} {t : State}
    {cards q m es l} (run : SchoolArchive.Session p cards q t m es l)
    (checked : SchoolArchive.check p school start gate) (idle : t.cursor = none)
    (enter : gate.eval t.regs ≠ 0) :
    ∃ v u, transition p t (.enter 1) = some v ∧ SchoolArchive.Run p v [] u ∧
      u.cursor = some ⟨6800,14⟩ ∧
      answer {regs := t.regs} r = (if term.eval u.regs != 0 then some r.question else none) :=
  archived_sound ok checked idle enter fun j hj =>
    (SchoolArchive.importBits_iff _).mp (SchoolArchive.session_bits checked run) j
      (List.contains_iff_mem.mp (List.all_eq_true.mp allowed j hj))

/-- The main formula audit independently certifies the VM side. For
observed aliases with no corresponding formula row, check it here. -/
def formula (p : Program) (school : Guide.SchoolSave) (ps : Picks) (vs : Values) (nodes : Nodes) (c : Catalog)
    (n : Guide.Node) : Option Bool := do
  guard (FormulaTruth.required c n)
  let first ← (sitesFor c n.id)[0]?
  let alias := first.site.cursor == ⟨421,80⟩
  let f ← if alias then (earlierTest c n).map Guide.ConditionFormula.observed
    else n.conditionFormula.orElse fun _ => n.conditionRef.map Guide.ConditionFormula.observed
  guard (FormulaTruth.localOnly f)
  let yes ← (formulaGuards c n true)[0]?
  let no ← (formulaGuards c n false)[0]?
  let as ← atoms ps vs c n f
  let vm := guards p c n && Id.run do
    if n.conditionFormula.isSome && !alias then return true
    if let [a] := as then
      if a.field.school && !a.picked then
        let #[r] := school.records.filter (·.question == a.id) | return false
        let some #[(_,term)] := c.conditionTests[n.id]? | return false
        return archived r term && bitRecord r && FlagBits.audit SchoolArchive.bitSlot p
    return FormulaTruth.certify p c n f
  return vm && writes nodes ps (fields as) && as.all (fun a => a.picked || nodes[a.id]?.any (·.seen == some true)) &&
    dispatch nodes n f as yes.id no.id

/-- With a missing default child binding, no visit to the referenced
question selects that arm. Other choices may be ruled out by the scope. -/
def branches (ps : Picks) (vs : Values) (nodes : Nodes) (c : Catalog)
    (n : Guide.Node) (arms : Array String) : Option Bool := do
  let children ← arms.toList.mapM fun id => c.nodes[id]?
  guard (children.any (·.choiceRef.isSome))
  -- If one option opens the question, it enables the answer arms
  -- and its complement enables the default. Check even partial resumes
  -- where the opening choice and the recorded visit disagree.
  let via : Option Rule := do
    let ref ← n.conditionRef
    let ch ← c.chapters[ref.sectionId]?
    let #[edge] := (ch.edges.filter fun e => e.to == ref.nodeId) | none
    let (key,v) ← ps[edge.fromId]?
    guard (children.any (·.choiceRef.isNone) && !children.any (·.unlessChoice.isSome))
    return ⟨⟨key,false,← vs[key]?⟩,v,false,false⟩
  let tests ← children.mapM fun child => do
    if let some rs := rules ps vs c child then return (child.id,via.toList ++ rs)
    if let some op := via then return (child.id,[{op with absent := true, excluded := true}])
    let ref ← n.conditionRef
    let vals ← vs[ref.nodeId]?
    let d := Field.mk ref.nodeId false vals
    return (child.id,vals.map fun v => Rule.mk d v true true)
  let ds := (tests.flatMap fun t => domain t.2).eraseDups
  return writes nodes ps ds && table nodes n.id ds fun r out =>
    out == tests.filterMap fun (id,rs) => if rs.all (Rule.holds r) then some id else none

/-- Single G tests projected out of a conjunction or a later predicate
are checked on their actual child term. The counter G20 has width nine. -/
def progress (p : Program) (nodes : Nodes) (c : Catalog) (n : Guide.Node)
    (arms : Array String) : Option Bool := do
  let #[a,b] := arms | none
  let #[x] ← c.goals[a]? | none
  let #[y] ← c.goals[b]? | none
  let some (.bin op (.read ⟨.g,i⟩) (.lit k),pol) := x.branch | none
  guard (bounded i && y.branch == some (.bin op (.read ⟨.g,i⟩) (.lit k),!pol))
  let (yes,no) := if pol then (a,b) else (b,a)
  return guards p c n && checkProgressFork nodes n.id yes no i op k

/-- Earlier attempts in the same physical skill column, including scoped
aliases. The panel audit independently checks the columns against the VM. -/
def skillTests (c : Catalog) : Std.HashMap String Guide.ConditionFormula := Id.run do
  let mut out := {}
  for (_,n) in c.nodes do
    let some (.skills id _ _) := n.targetRule | continue
    let some (.all clauses) := c.nodes[id]?.bind (·.conditionFormula) | continue
    for clause in clauses do
      let .atLeast k items := clause | continue
      for i in [:items.size] do
        let .picked r := items[i]! | continue
        if i ≥ k then out := out.insert r.nodeId (.atLeast k (items.extract 0 i))
  return out

/-- A retry is taken exactly at the mastery threshold or on completing
the named subset. A search return has the opposite polarity. -/
def retry (ps : Picks) (vs : Values) (nodes : Nodes) (c : Catalog)
    (skills : Std.HashMap String Guide.ConditionFormula) (n : Guide.Node) : Option Bool := do
  let j ← n.jumps.find? fun j => j.kind == .retry || j.kind == .menuReturn
  let back := j.target.nodeId
  let rooms := fun (ids : Array String) => Guide.ConditionFormula.all
    (ids.map fun id => .observed ⟨j.target.sectionId,id⟩)
  let search := j.kind == .menuReturn
  let f ← if search then rooms <$> (c.nodes[back]?.bind (·.searchRooms))
    else if let some ids := n.retryAfter then some (rooms ids)
    else do
      let (_,v) ← ps[n.id]?
      skills[v]?
  let ch ← c.chapters[← c.sectionsByNode[n.id]?]?
  let [dst] := ((ch.edges.filter fun e => e.fromId == n.id && e.to != back).toList.map (·.to)).eraseDups
    | none
  guard (nodes.contains dst && nodes.contains back)
  let as ← atoms ps vs c n f
  let (yes,no) := if search then (dst,back) else (back,dst)
  return writes nodes ps (fields as) && as.all (fun a => a.picked || nodes[a.id]?.any (·.seen == some true)) &&
    dispatch nodes n f as yes no

end Clannad.Verify.Planner.Dispatch
