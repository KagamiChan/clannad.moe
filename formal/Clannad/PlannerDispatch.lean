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

def decode (as : List Atom) (r : Frame) : FormulaEvents :=
  as.foldl (fun h a =>
    if a.field.read r != some a.value then h else
    let add := fun (z : FormulaEventSet) =>
      {z with observed := z.observed.insert a.id,
              picked := if a.picked then z.picked.insert a.id else z.picked}
    if a.field.school then {h with loaded := add h.loaded} else {h with current := add h.current}) {}

def fields (as : List Atom) := (as.map (·.field)).eraseDups

def dispatch (nodes : Nodes) (n : Guide.Node) (f : Guide.ConditionFormula)
    (as : List Atom) (yes no : String) :=
  FormulaTruth.localOnly f && table nodes n.id (fields as) fun r out =>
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
      let d := decode as (project s (fields as))
      ∀ r ∈ formulaRefs f, FormulaTruth.Same r.1.nodeId a.current d.current ∧
        FormulaTruth.Same r.1.nodeId a.loaded d.loaded) :
    enabled nodes s n.id events = [if b then yes else no] := by
  obtain ⟨loc,t⟩ := Bool.and_eq_true_iff.mp ok
  have eq := FormulaTruth.certify_sound truth run arm hit
  rw [FormulaTruth.local_eval f _ (decode as (project s (fields as))) _ loc] at eq
  · exact (eq_of_beq (table_sound t valid events)).trans (by rw [eq])
  · exact agree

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
  return table nodes n.id ds fun r out =>
    tests.all fun (f,as,ids) => !evalFormula (decode as r) f ||
      (ids.all out.contains && (!exactSet || out.all ids.contains))

/-- Products of mastery thresholds have millions of histories. Derive
compatible sets of minimal successes from the independent formula. Check
every subhistory of each such set, including all its missing-answer faces.
This covers these subdomains only, not arbitrary failed attempts. -/
def faces (nodes : Nodes) (n : Guide.Node) (f : Guide.ConditionFormula)
    (as : List Atom) (yes no : String) : Option Bool := do
  let .all clauses := f | none
  let mut products : List (List Atom) := [[]]
  for clause in clauses do
    let group ← (formulaRefs clause).mapM fun (r,_) => as.find? (·.id == r.nodeId)
    let choices ← match clause with
      | .atLeast 2 _ => some (group.enum.flatMap fun (i,a) => (group.drop (i+1)).map fun b => [a,b])
      | .picked _ => some [group]
      | _ => none
    products := products.flatMap fun xs => choices.filterMap fun ys =>
      let zs := xs ++ ys
      if (fields zs).length == zs.length then some zs else none
  guard (!products.isEmpty && products.all fun xs => xs.length == (fields as).length)
  return products.all fun xs =>
    let narrow := as.map fun a =>
      let v := (xs.find? (·.field == a.field)).getD a
      {a with field := {a.field with values := [v.value]}}
    dispatch nodes n f narrow yes no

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

/-- The main formula audit independently certifies the VM side. For
observed aliases with no corresponding formula row, check it here. -/
def formula (p : Program) (ps : Picks) (vs : Values) (nodes : Nodes) (c : Catalog)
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
  let large := (fields as).foldl (fun size d => size * (d.values.length+1)) 1 > 50000
  let vm := guards p c n && ((n.conditionFormula.isSome && !alias) ||
    as.all (·.field.school) || FormulaTruth.certify p c n f)
  let reduced ← if large then faces nodes n f as yes.id no.id else some true
  return vm && as.all (fun a => a.picked || nodes[a.id]?.any (·.seen == some true)) &&
    (if large then reduced else dispatch nodes n f as yes.id no.id)

/-- With a missing default child binding, no visit to the referenced
question selects that arm. Other choices may be ruled out by the scope. -/
def branches (ps : Picks) (vs : Values) (nodes : Nodes) (c : Catalog)
    (n : Guide.Node) (arms : Array String) : Option Bool := do
  let children ← arms.toList.mapM fun id => c.nodes[id]?
  guard (children.any (·.choiceRef.isSome))
  let tests ← children.mapM fun child => do
    if let some rs := rules ps vs c child then return (child.id,rs)
    let ref ← n.conditionRef
    let vals ← vs[ref.nodeId]?
    let d := Field.mk ref.nodeId false vals
    return (child.id,vals.map fun v => Rule.mk d v true true)
  -- If a unique preceding option opens this question, restrict the
  -- product to histories where the two visits agree.
  let via : Option (Field × Field × String) := do
    let ref ← n.conditionRef
    let ch ← c.chapters[ref.sectionId]?
    let #[edge] := (ch.edges.filter fun e => e.to == ref.nodeId) | none
    let (key,v) ← ps[edge.fromId]?
    guard (children.any (·.choiceRef.isNone) && !children.any (·.unlessChoice.isSome))
    let q := Field.mk ref.nodeId false (← vs[ref.nodeId]?)
    let d := Field.mk key false (← vs[key]?)
    return (q,d,v)
  let ds := ((via.toList.map fun t => t.2.1) ++ tests.flatMap fun t => domain t.2).eraseDups
  return table nodes n.id ds fun r out =>
    via.any (fun (q,d,v) => (q.read r).isSome != (d.read r == some v)) ||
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
  return as.all (fun a => a.picked || nodes[a.id]?.any (·.seen == some true)) &&
    dispatch nodes n f as yes no

end Clannad.Verify.Planner.Dispatch
