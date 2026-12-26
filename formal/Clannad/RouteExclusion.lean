import Clannad.Verify.EventNecessity

namespace Clannad.Verify.RouteExclusion
open EventNecessity Solver

/-- A monitor switches on when a specified physical answer is taken.
Ignoring its scope only strengthens the exclusion. -/
structure Query where
  picks : List (Cursor × Nat)
  targets : List Observation
  keys : List Nat

/-- Retain exact return cursors. A missing binding means unknown, not
zero. Only the initial volatile projection and proved writes add facts. -/
structure Point where
  pc : Cursor
  stack : List Cursor := []
  known : Store := []
  active : Bool := false
  deriving DecidableEq, Hashable, Inhabited

private def put (vs : Store) (r : Slot) (v : Option Int) :=
  let rest := vs.filter (·.1 != r)
  match v with
  | none => rest
  | some i => (r,i)::rest

private def next (c : Cursor) : Cursor := {c with pc := c.pc+1}

private def pick (q : Query) (f : Point) (k : Slot) (i : Nat) : Point :=
  let hit := q.picks.contains (f.pc,i)
  {f with
    pc := next f.pc
    active := f.active || hit
    known := put f.known k (if hit then some i else none)}

private def edges (q : Query) (f : Point) (o : Op) : List Point :=
  let more := {f with pc := next f.pc}
  match o with
  | .set k e =>
    let v := if k.bank == .f && q.keys.contains k.index then eval f.known.lookup e else none
    [{more with known := put f.known k v}]
  | .test e j =>
    let alt := {f with pc := {f.pc with pc := j}}
    match eval f.known.lookup e with
    | none => [more,alt]
    | some v => [if v == 0 then alt else more]
  | .go j => [{f with pc := {f.pc with pc := j}}]
  | .jump sc j => [{f with pc := ⟨sc,j⟩}]
  | .call sc j => [{f with pc := ⟨sc,j⟩,stack := next f.pc :: f.stack}]
  | .ret => match f.stack with
    | [] => []
    | d::ds => [{f with pc := d,stack := ds}]
  | .returnmenu => []
  | .dialog k | .nameCheck k .. => [{more with known := put f.known k none}]
  | .menu k os => (List.range os.size).map (pick q f k)
  | .nar _ | .event _ | .syscom _ => [more]

private def expand (p : Program) (q : Query) (f : Point) :=
  match p.fetch f.pc with
  | some i => edges q f i.op
  | none => []

private def possible (f : Point) (x : Expr × Bool) :=
  (eval f.known.lookup x.1).all fun v => (v != 0) == x.2

private def safe (q : Query) (f : Point) :=
  !f.active || !q.targets.any fun o => o.cursor == f.pc &&
    o.scope.all (possible f) && o.branch.all (possible f)

private def root (q : Query) (e : Entry) : Point :=
  {pc := ⟨e.scene,0⟩, known := q.keys.map fun i => (⟨.f,i⟩,0)}

abbrev Table := Std.HashSet Point

/-- Before activation prune against the source, afterwards against all
targets. A suspended return address can keep an entire call live. -/
private def goals (g : Graph) (q : Query) (active : Bool) :=
  if active then q.targets.toArray.map fun o => g.vertex o.cursor
  else q.picks.toArray.map fun x => g.vertex x.1

abbrev Masks := Bool → Array Bool

private def hot (g : Graph) (ls : Masks) (f : Point) :=
  let live := fun c => (ls f.active)[g.vertex c]?.getD false
  live f.pc || f.stack.any live

/-- As in EventNecessity, bound only untrusted table construction. Budget
exhaustion rejects the claim. The proof checks every successor afresh. -/
private def candidate (p : Program) (g : Graph) (q : Query) (ls : Masks) : Option Table := Id.run do
  let mut todo := p.entries.toList.map (root q)
  let mut seen : Table := {}
  while !todo.isEmpty do
    let f::rest := todo | break
    todo := rest
    unless hot g ls f do continue
    let (old,updated) := seen.containsThenInsert f
    seen := updated
    if old then continue
    if seen.size > 1000000 || !safe q f then return none
    todo := expand p q f ++ todo
  return some seen

private def covered (g : Graph) (ls : Masks) (fs : Table) (f : Point) :=
  !hot g ls f || fs.contains f

def check (p : Program) (g : Graph) (q : Query) (ls : Masks) (fs : Table) :=
  [false,true].all (fun b => checkLive p g (goals g q b) (ls b)) &&
  p.entries.toList.all (fun e => covered g ls fs (root q e)) &&
  fs.toList.all fun f => safe q f && (expand p q f).all (covered g ls fs)

/-- Precision hints indexed by source scene. No register value or control
edge is assumed. Omitting a dependency can only prevent certification. -/
private def slice (c : Cursor) : List Nat :=
  match c.scene with
  | 4420 => [410,11,9,213,214,215]
  | 2424 => [216,217,218]
  | 3424 => [307]
  | 424 => [838]
  | 6426 => [19,20,29,136,146]
  | 6424 => [136,146]
  | 6430 => [836,837]
  | 420 | 7100 => [610]
  | 6421 => [9,320]
  | _ => []

private def picks (c : Catalog) (src : String) :=
  (sitesFor c src).toList.filterMap fun z => match z.site.action with
    | some (.choose i) => some (z.site.cursor,i)
    | _ => none

private def targetsFor (c : Catalog) (ids : Array String) :=
  ids.toList.flatMap fun id => (sitesFor c id).toList.map (·.site)

private def valid (p : Program) (c : Catalog) (src : String) (ids : Array String) :=
  let sources := sitesFor c src
  !sources.isEmpty && sources.all (fun z =>
    match z.site.action, (p.fetch z.site.cursor).map Instr.op with
    | some (.choose i), some (.menu _ os) => i < os.size
    | _, _ => false) &&
  !ids.isEmpty && ids.all fun id =>
    let ts := sitesFor c id
    !ts.isEmpty && ts.all fun t => (p.fetch t.site.cursor).isSome &&
      sources.all (fun z => z.site.cursor != t.site.cursor)

private def query (c : Catalog) (src : String) (ids : Array String) : Query :=
  let ps := picks c src
  ⟨ps,targetsFor c ids,slice (ps.headD default).1⟩

def certify (p : Program) (g : Graph) (c : Catalog) (src : String) (ids : Array String) :=
  valid p c src ids &&
    let q := query c src ids
    let pre := predecessors g (goals g q false)
    let post := predecessors g (goals g q true)
    let ls := fun b : Bool => if b then post else pre
    (candidate p g q ls).any (check p g q ls)

variable {p : Program} {q : Query} {s t : State} {f : Point} {fs : Table} {a : Action}

private def Agree (vs r : Store) := ∀ k v, vs.lookup k = some v → r.read k = v

private theorem put_sound {vs r : Store} {k : Slot} {v : Option Int} {x : Int}
    (h : Agree vs r) (known : ∀ i, v = some i → x = i) :
    Agree (put vs k v) (r.write k x) := by
  intro j w hw
  have filt := Store.lookupFilter vs (· != k) j
  by_cases eq : j = k
  · subst j
    cases v <;> simp [put,filt] at hw
    simp [Store.read_write,known _ rfl,hw]
  · cases v <;> simp [put,List.lookup_cons,filt,beq_false_of_ne eq,eq] at hw
    all_goals simpa [Store.read_write,eq] using h j w hw

private theorem initial (e : Entry) (r : Store) :
    Agree (root q e).known (r.filter (·.1.bank == .g)) := by
  intro k v h
  have aux : ∀ xs : List Nat, ((xs.map fun i => ((⟨.f,i⟩ : Slot),(0 : Int))).lookup k) = some v →
      k.bank = .f ∧ v = 0 := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      simp only [List.map_cons,List.lookup_cons]
      split
      · rename_i eq
        simp at eq
        simp [eq,eq_comm]
      · exact ih
  have hv := aux q.keys h
  simp [Store.read,Store.lookupFilter r (·.bank == .g) k,hv.1,hv.2]


variable {g : Graph} {ls : Masks} {xs : History} {b : Bool} {c : Cursor}

def Fired (q : Query) (xs : History) :=
  ∃ s i, (s,i) ∈ xs ∧ ∃ d, s.cursor = some d ∧ (d,i) ∈ q.picks

private def update (xs : History) (s : State) : Action → History
  | .choose i => (s,i)::xs
  | _ => xs

private def Models (q : Query) (f : Point) (xs : History) (s : State) :=
  s.cursor = some f.pc ∧ s.stack = f.stack ∧ Agree f.known s.regs ∧
  (Fired q xs → f.active = true)

private def Cold (p : Program) (g : Graph) (ls : Masks) (b : Bool) (s : State) :=
  ∃ u ys, Dead g (ls b) u ∧ Run p u ys s

private def Inv (p : Program) (g : Graph) (q : Query) (ls : Masks) (fs : Table)
    (xs : History) (s : State) :=
  (∃ b, Cold p g ls b s ∧ (Fired q xs → b = true)) ∨
  ∃ f ∈ fs, Models q f xs s

private theorem admitPoint (ok : covered g ls fs f = true) (h : Models q f xs s) :
    Inv p g q ls fs xs s := by
  simp [covered,hot] at ok
  rcases ok with cold | mem
  · refine .inl ⟨f.active,⟨s,[],⟨?_,?_⟩,.nil⟩,h.2.2.2⟩
    · intro d pos
      rw [h.1] at pos
      cases pos; exact cold.1
    · intro d mem
      rw [h.2.1] at mem
      exact cold.2 d mem
  · exact .inr ⟨f,mem,h⟩

private theorem answer (m : Models q f xs s) {i : Nat} {k : Slot} :
    Models q (pick q f k i) ((s,i)::xs)
      {s with cursor := some (next f.pc), regs := s.regs.write k i} := by
  refine ⟨rfl,m.2.1,put_sound m.2.2.1 ?_,?_⟩
  · split <;> simp
  · rintro ⟨r,j,mem,d,pos,hit⟩
    rcases List.mem_cons.mp mem with eq | old
    · cases eq
      rw [m.1] at pos
      cases pos
      simp [pick,hit]
    · simp [pick,m.2.2.2 ⟨r,j,old,d,pos,hit⟩]

private theorem branch {e : Expr} {j : Nat} (m : Models q f xs s) :
    {f with pc := if e.eval s.regs != 0 then next f.pc else {f.pc with pc := j}} ∈
      edges q f (.test e j) := by
  cases h : eval f.known.lookup e with
  | none => by_cases b : e.eval s.regs = 0 <;> simp [edges,h,b]
  | some v =>
    have eq := eval_sound m.2.2.1 h
    by_cases b : v = 0 <;> simp [edges,h,eq,b]


private theorem concrete {o : Op} (m : Models q f xs s)
    (run : execute p s f.pc o a = some t) (stay : t.cursor.isSome = true)
    (closed : ∀ z ∈ edges q f o, covered g ls fs z = true) :
    Inv p g q ls fs (update xs s a) t := by
  obtain ⟨stack,agree,seen⟩ := m.2
  revert stay closed
  apply execute_cases (motive := fun op act v => v.cursor.isSome = true →
    (∀ z ∈ edges q f op, covered g ls fs z = true) →
    Inv p g q ls fs (update xs s act) v) run
  all_goals intros; rename_i st cl
  all_goals try contradiction
  all_goals try exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,agree,seen⟩
  case set k e =>
    refine admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,put_sound agree ?_,seen⟩
    split
    · exact fun _ h => eval_sound agree h
    · simp
  case test e j =>
    have h := cl _ (branch (j := j) (e := e) m)
    split <;> rename_i b <;> simp only [b,if_true,if_false] at h
    · exact admitPoint h ⟨rfl,stack,agree,seen⟩
    · exact admitPoint h ⟨rfl,stack,agree,seen⟩
  case call =>
    exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,by simp [stack,next],agree,seen⟩
  case ret =>
    split at st <;> try contradiction
    rename_i d ds eq
    rw [eq] at stack
    simp only [edges,← stack] at cl
    exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,rfl,agree,seen⟩
  case menuChoose k os i lt =>
    exact admitPoint (cl _ (List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩)) (answer m)
  all_goals exact admitPoint (cl _ (List.mem_singleton_self _)) ⟨rfl,stack,put_sound (v := none) agree (by simp),seen⟩




private theorem outside (ok : check p g q ls fs = true)
    (cold : Cold p g ls b s) (pos : s.cursor = some c) : g.vertex c ∉ goals g q b := by
  obtain ⟨u,ys,dead,run⟩ := cold
  simp only [check,Bool.and_eq_true] at ok
  exact checkLive_sound (List.all_eq_true.mp ok.1.1 b (by cases b <;> simp)) dead run pos

private theorem advance (ok : check p g q ls fs = true) (inv : Inv p g q ls fs xs s)
    (start : s.cursor.isSome = true) (step : transition p s a = some t)
    (stay : t.cursor.isSome = true) : Inv p g q ls fs (update xs s a) t := by
  rcases inv with ⟨b,cold,seen⟩ | ⟨f,mem,m⟩
  · refine .inl ⟨b,?_,?_⟩
    · obtain ⟨u,ys,dead,run⟩ := cold
      exact ⟨u,_,dead,.snoc run start step stay⟩
    cases a <;> try exact seen
    rintro ⟨r,j,h,d,pos,hit⟩
    rcases List.mem_cons.mp h with eq | old
    · cases eq
      cases b
      · exact False.elim (outside ok cold pos (by
          simp only [goals,Bool.false_eq_true,↓reduceIte,Array.mem_map]
          exact ⟨(d,_),by simpa using hit,rfl⟩))
      · rfl
    · exact seen ⟨r,j,old,d,pos,hit⟩
  · cases fetch : p.fetch f.pc <;> simp [transition,m.1,fetch] at step
    simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
    apply concrete m step stay
    simpa only [expand,fetch] using (ok.2 f mem).2

private theorem invariant {e : Entry} {r : Store} {names : NameMode}
    (ok : check p g q ls fs = true) (entry : e ∈ p.entries)
    (run : Run p {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs t) :
    Inv p g q ls fs xs t := by
  induction run with
  | nil =>
    simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
    exact admitPoint (ok.1.2 e (by simpa using entry)) ⟨rfl,rfl,initial e r,by simp [Fired]⟩
  | snoc run start step stay ih =>
    have h := advance ok ih start step stay
    rename_i a
    cases a <;> exact h

private theorem possible_sound {x : Option (Expr × Bool)} (m : Models q f xs s)
    (h : x.all (fun (e,b) => (e.eval s.regs != 0) == b) = true) :
    x.all (possible f) = true := by
  cases x with
  | none => rfl
  | some x =>
    cases v : eval f.known.lookup x.1 with
    | none => simp [possible,v]
    | some n =>
      obtain ⟨e,b⟩ := x
      simp only at v
      simpa [possible,v,eval_sound m.2.2.1 v] using h

theorem check_sound {e : Entry} {r : Store} {names : NameMode} {o : Observation}
    (ok : check p g q ls fs = true) (entry : e ∈ p.entries)
    (run : Run p {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs t)
    (hit : Fired q xs) (target : o ∈ q.targets) : o.matches t a = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [Observation.matches,Bool.and_eq_true,beq_iff_eq] at bad
  obtain ⟨⟨⟨⟨pos,_⟩,_⟩,branchOk⟩,scopeOk⟩ := bad
  rcases invariant ok entry run with ⟨b,cold,seen⟩ | ⟨f,mem,m⟩
  · specialize seen hit
    subst b
    exact outside ok cold pos (by
      simp only [goals,↓reduceIte,Array.mem_map]
      exact ⟨o,by simpa using target,rfl⟩)
  · simp only [check,Bool.and_eq_true,List.all_eq_true,Std.HashSet.mem_toList] at ok
    have h := (ok.2 f mem).1
    have eq := Option.some.inj (pos.symm.trans m.1)
    simp [safe,m.2.2.2 hit] at h
    exact Bool.false_ne_true ((h o target eq (possible_sound m scopeOk)).symm.trans (possible_sound m branchOk))



/-- A physical choice matching a bound source in the same entry history.
The caller may supply any card memory. -/
def Chosen (c : Catalog) (src : String) (xs : History) :=
  ∃ s i, (s,i) ∈ xs ∧ ∃ z ∈ sitesFor c src, ∃ m, z.matches s (.choose i) m = true

private theorem fired_of_chosen {catalog : Catalog} {src : String} {ids : Array String}
    (validOk : valid p catalog src ids = true) (taken : Chosen catalog src xs) :
    Fired (query catalog src ids) xs := by
  obtain ⟨s,i,h,card,cs,m,matched⟩ := taken
  simp only [valid,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem] at validOk
  have menu := validOk.1.1.2 card cs
  simp only [CardSite.matches,Observation.matches,Bool.and_eq_true,beq_iff_eq] at matched
  refine ⟨s,i,h,card.site.cursor,matched.1.1.1.1.1.1,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨card,by simpa using cs,?_⟩
  split at menu <;> try contradiction
  rename_i _ _ act _
  have eq := matched.1.1.1.1.2
  simp [act] at eq
  simp [act,eq]

theorem certify_sound {catalog : Catalog} {src id : String} {ids : Array String}
    {e : Entry} {r : Store} {names : NameMode} {z : CardSite} (mem : Choices)
    (ok : certify p g catalog src ids = true) (entry : e ∈ p.entries)
    (run : Run p {names, cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs t)
    (taken : Chosen catalog src xs) (dst : id ∈ ids) (site : z ∈ sitesFor catalog id) :
    z.matches t a mem = false := by
  simp only [certify,Bool.and_eq_true] at ok
  obtain ⟨validOk,pass⟩ := ok
  have fired := fired_of_chosen validOk taken
  have target : z.site ∈ (query catalog src ids).targets :=
    List.mem_flatMap.mpr ⟨id,by simpa using dst,List.mem_map.mpr ⟨z,by simpa using site,rfl⟩⟩
  have extract : ∀ {x : Option Table} {b : Table → Bool}, x.any b = true → ∃ y, b y = true := by
    rintro (_ | y) b h
    · contradiction
    · exact ⟨y,h⟩
  obtain ⟨_,proof⟩ := extract pass
  simp [CardSite.matches,check_sound (a := a) proof entry run fired target]


/-- The corpus scanner tests the activation row itself as well as its
strict suffix. Source and target cannot share that transition. -/
theorem certify_disjoint {catalog : Catalog} {src id : String} {ids : Array String}
    {source target : CardSite} (ok : certify p g catalog src ids = true)
    (origin : source ∈ sitesFor catalog src) (dst : id ∈ ids)
    (site : target ∈ sitesFor catalog id) : source.site.cursor ≠ target.site.cursor := by
  have h := (Bool.and_eq_true_iff.mp ok).1
  simp only [valid,Bool.and_eq_true,Array.all_eq_true_iff_forall_mem,bne_iff_ne] at h
  exact ((h.2 id dst).2 target site).2 source origin

/-- One impossible step expresses exclusion. A visit is triggered by any
physical exit answer in this batch. Ignoring card scopes strengthens it. -/
private def exitQuery (cat : Catalog) (srcs : List String) (keys : List Nat) : EventNecessity.Query :=
  {steps := #[#[]], ifVisited := true, keys := 1089 :: keys, triggers := srcs.flatMap (picks cat)}

private def vertices (g : Graph) (cat : Catalog) (ids : Array String) :=
  (targetsFor cat ids).toArray.map fun o => g.vertex o.cursor

/-- One checked backwards cone per route. Partition its exits by projection
to avoid tracking the Cartesian product of unrelated flags. -/
def certifyExits (p : Program) (g : Graph) (cat : Catalog) (srcs : List String)
    (ids : Array String) (hint : Cursor → List Nat) :=
  let goals := vertices g cat ids
  let live := predecessors g goals
  let sliceFor := fun src => hint ((picks cat src).headD default).1
  srcs.all (fun src => valid p cat src ids) && checkLive p g goals live &&
    ((srcs.map sliceFor).foldr List.insert []).all fun keys =>
      let q := exitQuery cat (srcs.filter fun src => sliceFor src == keys) keys
      (EventNecessity.candidate p g goals q live).any (checkFrames p g goals q live)

private theorem impossible {n : Nat} (h : Ordered #[#[]] xs n) : n = 0 := by
  induction h with
  | nil => rfl
  | skip _ ih => exact ih
  | hit _ hit ih => simp [Picked,ih,atStep] at hit

/-- No target cursor can occur after a matched exit in a single run,
even before testing the target's own branch, action or history. -/
theorem certifyExits_sound {catalog : Catalog} {src id : String} {srcs : List String}
    {ids : Array String} {hint : Cursor → List Nat} {e : Entry} {r : Store}
    {names : NameMode} {z : CardSite}
    (ok : certifyExits p g catalog srcs ids hint = true) (entry : e ∈ p.entries)
    (run : Run p {names,cursor := some ⟨e.scene,0⟩,regs := r.filter (·.1.bank == .g)} xs t)
    (member : src ∈ srcs) (taken : Chosen catalog src xs) (dst : id ∈ ids)
    (site : z ∈ sitesFor catalog id) : t.cursor ≠ some z.site.cursor := by
  simp only [certifyExits,Bool.and_eq_true,List.all_eq_true] at ok
  let sliceFor := fun s => hint ((picks catalog s).headD default).1
  have covers (l : List (List Nat)) (x : List Nat) : x ∈ l → x ∈ l.foldr List.insert [] := by
    induction l with
    | nil => simp
    | cons a _ ih => simpa using Or.imp_right (a := x = a) ih
  have pass := ok.2 (sliceFor src) (covers _ _ (List.mem_map_of_mem sliceFor member))
  let group := srcs.filter fun s => sliceFor s == sliceFor src
  let spec := exitQuery catalog group (sliceFor src)
  let goals := vertices g catalog ids
  let live := predecessors g goals
  change (EventNecessity.candidate p g goals spec live).any (checkFrames p g goals spec live) = true at pass
  cases found : EventNecessity.candidate p g goals spec live <;> simp [found] at pass
  have nec := checkExclusion_sound (Bool.and_eq_true_iff.mpr ⟨ok.1.2,pass⟩ :
    checkExclusion p g goals spec live _ = true)
  obtain ⟨s,i,h,c,pos,hit⟩ := fired_of_chosen (ok.1.1 src member) taken
  have visit : Visited spec xs :=
    ⟨s,i,h,.inr (by rw [pos]; exact List.mem_flatMap.mpr ⟨src,by simp [group,member],hit⟩)⟩
  have target : z.site ∈ targetsFor catalog ids :=
    List.mem_flatMap.mpr ⟨id,by simpa using dst,List.mem_map.mpr ⟨z,by simpa using site,rfl⟩⟩
  have atGoal : g.vertex z.site.cursor ∈ goals :=
    Array.mem_map.mpr ⟨z.site,by simpa using target,rfl⟩
  intro reached
  exact Nat.one_ne_zero (impossible (nec e entry r names run reached atGoal
    (by simp [Avoids,Picked,spec,exitQuery]) (fun _ => visit)))

end Clannad.Verify.RouteExclusion
