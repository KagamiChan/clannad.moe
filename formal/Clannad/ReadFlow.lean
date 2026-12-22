import Clannad.Solver

namespace Clannad.ReadFlow
open Solver

/-- Substitute a single differing register and fold closed arithmetic. This also
recognizes tests such as F816 = 3 or F816 = 4 on each of the values 0, 1, 2. -/
def specialize (k : Slot) (v : Int) : Expr → Expr
  | .lit n => .lit n
  | .read r => if r == k then .lit v else .read r
  | .bin op x y =>
    match specialize k v x, specialize k v y with
    | .lit a,.lit b => .lit ((Expr.bin op (.lit a) (.lit b)).eval [])
    | a,b => .bin op a b

theorem specialize_eval {s : Store} {k : Slot} {v : Int} (h : s.read k = v) (e : Expr) : (specialize k v e).eval s = e.eval s := by
  induction e with
  | lit => rfl
  | read r =>
    by_cases same : r = k
    · simp only [specialize, same, beq_self_eq_true, ↓reduceIte, Expr.eval, h]
    · simp only [specialize, beq_eq_false_iff_ne.mpr same, Bool.false_eq_true, ↓reduceIte, Expr.eval]
  | bin op a b ha hb =>
    cases x : specialize k v a <;> cases y : specialize k v b <;>
      simp only [specialize, x, y, Expr.eval] at ha hb ⊢ <;> rw [← ha, ← hb]

inductive Flow (τ : Type) where
  | stop | hazard | ret
  | go (to : τ)
  | fork (a b : τ)
  | call (callee returnTo : τ)
  deriving Inhabited

abbrev Observers := Std.HashMap Cursor (Array Expr)

def flow (obs : Observers) (k : Slot) (x y : Int) (c : Cursor) (op : Op) : Flow Cursor := Id.run do
  let different := fun e => specialize k x e != specialize k y e
  if (obs[c]?.getD #[]).any different then return .hazard
  let next := Cursor.mk c.scene (c.pc+1)
  match op with
  | .set r e =>
    if different e then return .hazard
    return if r == k then .stop else .go next
  | .menu r _ | .nameCheck r .. | .dialog r =>
    return if r == k then .stop else .go next
  | .test e alt =>
    if different e then return .hazard
    match specialize k x e with
    | .lit v => return .go (if v != 0 then next else ⟨c.scene,alt⟩)
    | _ => return .fork next ⟨c.scene,alt⟩
  | .returnmenu => return .stop
  | .ret => return .ret
  | .go pc => return .go ⟨c.scene,pc⟩
  | .jump sc pc => return .go ⟨sc,pc⟩
  | .call sc pc => return .call ⟨sc,pc⟩ next
  | _ => return .go next

structure Summary where
  hazard : Bool := false
  returns : Bool := false
  deriving BEq, Inhabited

/-- The same effect over cursor targets or over graph vertex IDs. -/
def effect {τ : Type} (tab : τ → Summary) : Flow τ → Summary
  | .stop => {}
  | .hazard => ⟨true,false⟩
  | .ret => ⟨false,true⟩
  | .go a => tab a
  | .fork a b =>
    let sa := tab a
    let sb := tab b
    ⟨sa.hazard || sb.hazard,sa.returns || sb.returns⟩
  | .call a b =>
    let sa := tab a
    let sb := tab b
    ⟨sa.hazard || (sa.returns && sb.hazard),sa.returns && sb.returns⟩

def Flow.map {α β : Type} (f : α → β) : Flow α → Flow β
  | .stop => .stop
  | .hazard => .hazard
  | .ret => .ret
  | .go a => .go (f a)
  | .fork a b => .fork (f a) (f b)
  | .call a b => .call (f a) (f b)

/-- The two may-properties allow a callee to return without first overwriting k.
An overwrite stops the comparison of the incoming values. -/
def within (a b : Summary) := (a.hazard → b.hazard) ∧ (a.returns → b.returns)

def safeStack (tab : Cursor → Summary) : List Cursor → Prop
  | [] => True
  | c :: stack => (tab c).hazard = false ∧ ((tab c).returns → safeStack tab stack)

inductive Exposed (f : Cursor → Flow Cursor) : List Cursor → Prop where
  | hazard {c : Cursor} {stack : List Cursor} : f c = .hazard → Exposed f (c::stack)
  | ret {c : Cursor} {stack : List Cursor} : f c = .ret → Exposed f stack → Exposed f (c::stack)
  | go {c a : Cursor} {stack : List Cursor} : f c = .go a → Exposed f (a::stack) → Exposed f (c::stack)
  | left {c a b : Cursor} {stack : List Cursor} : f c = .fork a b → Exposed f (a::stack) → Exposed f (c::stack)
  | right {c a b : Cursor} {stack : List Cursor} : f c = .fork a b → Exposed f (b::stack) → Exposed f (c::stack)
  | call {c a b : Cursor} {stack : List Cursor} : f c = .call a b → Exposed f (a::b::stack) → Exposed f (c::stack)

theorem no_exposure {f tab} {stk : List Cursor} (closed : ∀ c, within (effect tab (f c)) (tab c))
    (initial : safeStack tab stk) : ¬ Exposed f stk := by
  have bound {c op} (atPC : f c = op) : within (effect tab op) (tab c) := atPC ▸ closed c
  intro path
  induction path with
  | hazard src =>
    have h := (bound src).1 rfl
    exact Bool.noConfusion (h.symm.trans initial.1)
  | ret src _ ih =>
    apply ih (initial.2 _)
    exact (bound src).2 rfl
  | @go c a stk src _ ih =>
    have h := bound src
    simp only [effect] at h
    apply ih ⟨?_,fun ret => initial.2 (h.2 ret)⟩
    cases bad : (tab a).hazard
    · rfl
    · exact Bool.noConfusion ((h.1 bad).symm.trans initial.1)
  | @left c a b stk src _ ih =>
    have h := bound src
    simp only [effect] at h
    apply ih ⟨?_,fun r => initial.2 (h.2 (by simp only [r, Bool.true_or]))⟩
    cases bad : (tab a).hazard
    · rfl
    · exact Bool.noConfusion ((h.1 (by simp only [bad, Bool.true_or])).symm.trans initial.1)
  | @right c a b stk src _ ih =>
    have h := bound src
    simp only [effect] at h
    apply ih ⟨?_,fun r => initial.2 (h.2 (by simp only [r, Bool.or_true]))⟩
    cases bad : (tab b).hazard
    · rfl
    · exact Bool.noConfusion ((h.1 (by simp only [bad, Bool.or_true])).symm.trans initial.1)
  | @call c a b stk src _ ih =>
    have h := bound src
    simp only [effect] at h
    apply ih
    constructor
    · cases bad : (tab a).hazard
      · rfl
      · exact Bool.noConfusion ((h.1 (by simp only [bad, Bool.true_or])).symm.trans initial.1)
    · intro r
      refine ⟨?_, fun t => initial.2 (h.2 (by simp only [r, t, Bool.and_self]))⟩
      cases bad : (tab b).hazard
      · rfl
      · exact Bool.noConfusion ((h.1 (by simp only [r, bad, Bool.and_self, Bool.or_true])).symm.trans initial.1)

def limit : Code → Nat
  | .flat xs => xs.size
  | .narration n .. => n
  | .branch split _ r => split + limit r

theorem below_limit {code : Code} {pc : Nat} {i : Instr} (hit : code.fetch pc = some i) : pc < limit code := by
  induction code generalizing pc with
  | flat xs =>
    exact (Array.getElem?_eq_some_iff.mp hit).1
  | narration n =>
    simp only [Code.fetch] at hit
    split at hit
    · assumption
    · contradiction
  | branch k l r _ ih =>
    simp only [Code.fetch] at hit
    split at hit
    · simp only [limit]; omega
    · have h := ih hit
      simp only [limit]; omega

/-- Visit the portion of a subtree selected by its ancestors. A branch split
can truncate its left child or leave a gap before the right child. -/
def allCode (point : Nat → Instr → Bool) (packed : Nat → Nat → Bool) :
    Code → Nat → Nat → Bool
  | .flat rows, base, cap =>
    (List.range (min rows.size cap)).all fun j => (rows[j]?).all (point (base+j))
  | .narration count .., base, cap => packed base (min count cap)
  | .branch split l r, base, cap =>
    allCode point packed l base (min split cap) &&
    allCode point packed r (base+split) (cap-split)

theorem allCode_iff {point packed}
    (block : ∀ base n lines serials, packed base n = true ↔
      ∀ j < n, point (base+j) ⟨(lines >>> (32*j)) % 2^32,
        .nar (some ((serials >>> (32*j)) % 2^32))⟩ = true)
    (code : Code) (base cap : Nat) :
    allCode point packed code base cap = true ↔
      ∀ j < cap, ∀ i, code.fetch j = some i → point (base+j) i = true := by
  induction code generalizing base cap with
  | flat rows =>
    simp only [allCode, List.all_eq_true, List.mem_range, Code.fetch]
    constructor
    · intro h j hj i hit
      have hr := (Array.getElem?_eq_some_iff.mp hit).1
      simpa only [hit, Option.all_some] using h j (Nat.lt_min.mpr ⟨hr,hj⟩)
    · intro h j hj
      cases hit : rows[j]? with
      | none => rfl
      | some i => exact h j (Nat.lt_min.mp hj).2 i hit
  | narration n lines serials =>
    rw [allCode, block _ _ lines serials]
    simp only [Code.fetch]
    constructor
    · intro h j hj i hit
      split at hit <;> cases hit
      exact h j (by omega)
    · intro h j hj
      have hn : j < n := by omega
      exact h j (by omega) _ (if_pos hn)
  | branch split l r hl hr =>
    simp only [allCode, Bool.and_eq_true, hl, hr, Code.fetch]
    constructor
    · rintro ⟨left,right⟩ j hj i hit
      split at hit
      · exact left j (by omega) i hit
      · simpa only [show base+split+(j-split) = base+j by omega] using
          right (j-split) (by omega) i hit
    · intro h
      constructor
      · intro j hj i hit
        exact h j (by omega) i (by simpa only [show j < split by omega, ↓reduceIte] using hit)
      · intro j hj i hit
        have eqn := h (split+j) (by omega) i (by
          simpa only [show ¬ split+j < split by omega, ↓reduceIte, show split+j-split = j by omega] using hit)
        simpa only [Nat.add_assoc] using eqn

def bounded (a b : Summary) := (!a.hazard || b.hazard) && (!a.returns || b.returns)

theorem bounded_sound {a b : Summary} (h : bounded a b = true) : within a b := by
  simp only [bounded, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  exact ⟨fun ha => h.1.resolve_left (ha ▸ Bool.noConfusion),
         fun hr => h.2.resolve_left (hr ▸ Bool.noConfusion)⟩

def programFlow (p : Program) (obs : Observers) (k : Slot) (x y : Int) (c : Cursor) : Flow Cursor :=
  ((p.fetch c).map (fun i => flow obs k x y c i.op)).getD .stop

def closedCheck (p : Program) (obs : Observers) (k : Slot) (x y : Int) (tab : Cursor → Summary) :=
  p.sceneList.all fun sc => (List.range (limit sc.stream)).all fun pc =>
    (sc.stream.fetch pc).all fun i =>
      let pos := Cursor.mk sc.id pc
      bounded (effect tab (flow obs k x y pos i.op)) (tab pos)

theorem closedCheck_sound {p obs k x y tab} (h : closedCheck p obs k x y tab = true) (c : Cursor) :
    within (effect tab (programFlow p obs k x y c)) (tab c) := by
  obtain ⟨id,pc⟩ := c
  unfold programFlow Program.fetch
  cases found : p.sceneList.find? (·.id == id) with
  | none =>
    simp only [Option.bind_eq_bind, Option.none_bind, Option.map_none', Option.getD_none, effect, within]
    exact ⟨Bool.noConfusion, Bool.noConfusion⟩
  | some sc =>
    have sid : sc.id = id := eq_of_beq (List.find?_some (p := fun x : Scene => x.id == id) found)
    cases ins : sc.stream.fetch pc with
    | none =>
      simp only [Option.bind_eq_bind, Option.some_bind, ins, Option.map_none', Option.getD_none, effect, within]
      exact ⟨Bool.noConfusion, Bool.noConfusion⟩
    | some i =>
      have hs := List.all_eq_true.mp h sc (List.mem_of_find?_eq_some found)
      have hc := List.all_eq_true.mp hs pc (List.mem_range.mpr (below_limit ins))
      simpa only [Option.bind_eq_bind, Option.some_bind, ins, Option.map_some', Option.getD_some] using
        bounded_sound (by simpa only [ins, Option.all_some, sid] using hc :
          bounded (effect tab (flow obs k x y ⟨id,pc⟩ i.op)) (tab ⟨id,pc⟩) = true)

/-- Quiet leaves store one summary and certify that no observer is present.
Detailed positions take their individual candidates from the graph. -/
inductive CodeSummary (obs : Observers) (scene : Nat) : Nat → Type where
  | detail {base : Nat} : CodeSummary obs scene base
  | quiet {base : Nat} (n : Nat) (row : Summary)
      (free : ∀ i < n, obs[Cursor.mk scene (base+i)]? = none) : CodeSummary obs scene base
  | branch {base : Nat} (split : Nat) (left : CodeSummary obs scene base)
      (right : CodeSummary obs scene (base+split)) : CodeSummary obs scene base

/-- A candidate applies to the entire requested interval only if one quiet
leaf contains it. This also handles repeated scene IDs with different trees. -/
def CodeSummary.cover {obs : Observers} {sc base : Nat} : CodeSummary obs sc base → Nat → Nat → Option Summary
  | .detail, _, _ => none
  | .quiet n row _, pc, len => if pc+len ≤ n then some row else none
  | .branch split l r, pc, len =>
    if pc < split then
      if pc+len ≤ split then l.cover pc len else none
    else r.cover (pc-split) len

private theorem CodeSummary.cover_spec {obs : Observers} {sc base : Nat} {tree : CodeSummary obs sc base}
    {pc len : Nat} {row : Summary} {j : Nat}
    (h : tree.cover pc len = some row) (hj : j < len) :
    tree.cover (pc+j) 1 = some row ∧ obs[Cursor.mk sc (base+(pc+j))]? = none := by
  induction tree generalizing pc with
  | detail => contradiction
  | quiet n s free =>
    simp only [cover] at h ⊢
    split at h <;> cases h
    exact ⟨if_pos (by omega),free _ (by omega)⟩
  | branch split l r hl hr =>
    simp only [cover] at h ⊢
    split at h
    · split at h <;> try contradiction
      simpa only [show pc+j < split by omega, show pc+j+1 ≤ split by omega, ↓reduceIte] using hl h
    · have ih := hr h
      simpa only [show ¬pc+j < split by omega, ↓reduceIte, show pc+j-split = pc-split+j by omega,
        Nat.add_assoc, show split+(pc-split+j) = pc+j by omega] using ih

/-- The sparse observer positions travel down only the appropriate branches.
The proof argument accounts for every hash-map hit inside the clipped window. -/
private def codeSummaries (obs : Observers) (sc : Nat) (src : Cursor → Summary) :
    (code : Code) → (base cap : Nat) → (sites : List Nat) →
    (∀ i < cap, obs[Cursor.mk sc (base+i)]? ≠ none → base+i ∈ sites) → CodeSummary obs sc base
  | .flat _, _, _, _, _ => .detail
  | .narration n .., base, cap, sites, covers =>
    let len := min n cap
    if h : sites.any (fun pc => base ≤ pc && pc < base+len) then .detail
    else .quiet len (src ⟨sc,base⟩) (by
      intro j hj
      apply Classical.byContradiction
      intro hit
      apply h
      apply List.any_eq_true.mpr
      exact ⟨base+j, covers j (by omega) hit,
        by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega⟩)
  | .branch split l r, base, cap, sites, covers =>
    .branch split
      (codeSummaries obs sc src l base (min split cap) (sites.filter (· < base+split)) (by
        intro i hi hit
        exact List.mem_filter.mpr ⟨covers i (by omega) hit, by simp only [decide_eq_true_eq]; omega⟩))
      (codeSummaries obs sc src r (base+split) (cap-split) (sites.filter (base+split ≤ ·)) (by
        intro i hi hit
        have mem := covers (split+i) (by omega) (by simpa only [Nat.add_assoc] using hit)
        exact List.mem_filter.mpr ⟨by simpa only [Nat.add_assoc] using mem, by simp only [decide_eq_true_eq]; omega⟩))

structure SummaryTable (obs : Observers) where
  source : Cursor → Summary
  scene : (id : Nat) → CodeSummary obs id 0

def summaryTable (p : Program) (obs : Observers) (src : Cursor → Summary) : SummaryTable obs :=
  let keys := obs.keys
  let trees := p.sceneList.foldr (init := (∅ : Std.DHashMap Nat (fun id => CodeSummary obs id 0)))
    fun sc acc =>
      let sites := (keys.filter (·.scene == sc.id)).map (·.pc)
      acc.insert sc.id (codeSummaries obs sc.id src sc.stream 0 (limit sc.stream) sites (by
        intro i _ hit
        have mem : Cursor.mk sc.id i ∈ obs := by
          apply Classical.byContradiction
          intro absent
          exact hit (by simpa only [Nat.zero_add] using Std.HashMap.getElem?_eq_none absent)
        exact List.mem_map.mpr ⟨⟨sc.id,i⟩, List.mem_filter.mpr
          ⟨Std.HashMap.mem_keys.mpr mem, beq_self_eq_true sc.id⟩, (Nat.zero_add i).symm⟩))
  ⟨src,fun id => (trees.get? id).getD .detail⟩

def tabOf {obs : Observers} (ctab : SummaryTable obs) (c : Cursor) : Summary :=
  match (ctab.scene c.scene).cover c.pc 1 with
  | some s => s
  | none => ctab.source c

theorem bounded_refl (s : Summary) : bounded s s = true := by
  simp only [bounded, Bool.not_or_self, Bool.and_self]

private theorem quiet_narration {obs : Observers} {ctab : SummaryTable obs}
    {sc base n : Nat} {row : Summary} {j : Nat} {k : Slot} {x y : Int} {serial : Option Nat}
    (h : (ctab.scene sc).cover base n = some row) (hj : j < n) :
    flow obs k x y ⟨sc,base+j⟩ (.nar serial) = .go ⟨sc,base+j+1⟩ ∧
    tabOf ctab ⟨sc,base+j⟩ = row := by
  obtain ⟨one,free⟩ := CodeSummary.cover_spec h hj
  simp only [Nat.zero_add] at free
  constructor
  · unfold flow
    dsimp only
    rw [free]
    rfl
  · simp only [tabOf, one]

private def checkAt {obs : Observers} (ctab : SummaryTable obs) (k : Slot) (x y : Int) (pos : Cursor) (op : Op) :=
  bounded (effect (tabOf ctab) (flow obs k x y pos op)) (tabOf ctab pos)

private def checkPacked {obs : Observers} (ctab : SummaryTable obs) (k : Slot) (x y : Int) (sc base : Nat) :
    Nat → Bool
  | 0 => true
  | len+1 =>
    match (ctab.scene sc).cover base (len+1) with
    | some row => bounded (tabOf ctab ⟨sc,base+len+1⟩) row
    | none => (List.range (len+1)).all fun j => checkAt ctab k x y ⟨sc,base+j⟩ (.nar none)

private theorem checkPacked_iff {obs : Observers} (ctab : SummaryTable obs) (k : Slot) (x y : Int)
    (sc base n _lines serials : Nat) :
    checkPacked ctab k x y sc base n = true ↔ ∀ j < n,
      checkAt ctab k x y ⟨sc,base+j⟩ (.nar (some ((serials >>> (32*j)) % 2^32))) = true := by
  cases n with
  | zero =>
    simp only [checkPacked, Nat.not_lt_zero, false_implies, implies_true]
  | succ len =>
    cases h : (ctab.scene sc).cover base (len+1) with
    | none =>
      simp only [checkPacked,h,List.all_eq_true,List.mem_range]
      rfl
    | some row =>
      simp only [checkPacked,h]
      have step (j : Nat) (hj : j < len+1) (serial : Option Nat) :
          checkAt ctab k x y ⟨sc,base+j⟩ (.nar serial) =
            bounded (tabOf ctab ⟨sc,base+j+1⟩) row := by
        obtain ⟨f,t⟩ := quiet_narration (k := k) (x := x) (y := y) (serial := serial) h hj
        simp only [checkAt,f,effect,t]
      constructor
      · intro exit j hj
        rw [step j hj]
        by_cases last : j = len
        · simpa only [last] using exit
        · have interior := (quiet_narration (k := k) (x := x) (y := y) (serial := none)
              h (show j+1 < len+1 by omega)).2
          rw [Nat.add_assoc,interior,bounded_refl]
      · intro all
        simpa only [step len (Nat.lt_succ_self len)] using all len (Nat.lt_succ_self len)

def closedCheckCode (p : Program) (obs : Observers) (k : Slot) (x y : Int)
    (ctab : SummaryTable obs) : Bool :=
  p.sceneList.all fun sc => allCode
    (fun pc i => checkAt ctab k x y ⟨sc.id,pc⟩ i.op) (checkPacked ctab k x y sc.id)
    sc.stream 0 (limit sc.stream)

theorem closedCheckCode_eq (p : Program) (obs : Observers) (k : Slot) (x y : Int)
    (ctab : SummaryTable obs) :
    closedCheckCode p obs k x y ctab = closedCheck p obs k x y (tabOf ctab) := by
  apply Bool.eq_iff_iff.mpr
  simp only [closedCheckCode,closedCheck,List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro sc
  apply forall_congr'
  intro _
  rw [allCode_iff (checkPacked_iff ctab k x y sc.id)]
  simp only [Nat.zero_add]
  apply forall_congr'
  intro pc
  cases h : sc.stream.fetch pc
  · simp only [Option.all_none, forall_const, reduceCtorEq, false_implies]
  · simp only [Option.all_some, Option.some.injEq, forall_eq', checkAt]

theorem closedCheckCode_sound {p obs k x y ctab} (h : closedCheckCode p obs k x y ctab = true) :
    ∀ c, within (effect (tabOf ctab) (programFlow p obs k x y c)) (tabOf ctab c) :=
  closedCheck_sound ((closedCheckCode_eq ..).symm.trans h)

def safeB (tab : Cursor → Summary) : List Cursor → Bool
  | [] => true
  | c :: stk => !(tab c).hazard && (!(tab c).returns || safeB tab stk)

theorem safeB_sound {tab : Cursor → Summary} {stk : List Cursor} (yes : safeB tab stk = true) : safeStack tab stk := by
  induction stk with
  | nil => trivial
  | cons c stk ih =>
    simp only [safeB,Bool.and_eq_true,Bool.not_eq_true'] at yes
    exact ⟨yes.1, fun r => ih (by simpa only [r, Bool.not_true, Bool.false_or] using yes.2)⟩

/-- Produce summaries on the compressed graph. Check closure again at the
original instruction positions, including the cues compressed out of the graph. -/
def summaries (g : Graph) (obs : Observers) (k : Slot) (x y : Int) : Array Summary := Id.run do
  let flows := g.nodes.map fun n => (flow obs k x y n.pos n.ins.op).map g.vertex
  let mut rows : Array Summary := Array.mkArray (g.nodes.size+1) {}
  let mut queue : Array Nat := (Array.range g.nodes.size).reverse
  let mut head := 0
  let mut queued := Array.mkArray g.nodes.size true
  while head < queue.size do
    let i := queue[head]!
    head := head+1
    queued := queued.set! i false
    let row := effect (fun v => rows[v]!) flows[i]!
    if row != rows[i]! then
      rows := rows.set! i row
      for p in g.pred[i]! do
        if !queued[p]! then
          queued := queued.set! p true
          queue := queue.push p
  return rows

def check (p : Program) (g : Graph) (obs : Observers) (k : Slot) (x y : Int) (stack : List Cursor) :=
  let rows := summaries g obs k x y
  let ctab := summaryTable p obs (fun c => rows[g.vertex c]!)
  k.bank != .g && safeB (tabOf ctab) stack && closedCheckCode p obs k x y ctab

theorem check_sound {p g obs k x y stack} (h : check p g obs k x y stack = true) :
    k.bank ≠ .g ∧ ¬ Exposed (programFlow p obs k x y) stack := by
  simp only [check,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨h.1.1,no_exposure (closedCheckCode_sound h.2) (safeB_sound h.1.2)⟩

end Clannad.ReadFlow
