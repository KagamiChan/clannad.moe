import Clannad.Replay

namespace Clannad

inductive BatchAction where
  | act (a : Action)
  | advances (n : Nat)
  | narration (n : Nat)
  deriving Repr, Inhabited

/-- Proof-free witness segment part shared between explorer data and certified shards. -/
inductive WitnessPart where
  | enter (i : Nat)
  | scene (steps : List BatchAction)
  deriving Repr, Inhabited

def BatchAction.actions : BatchAction → List Action
  | .act a => [a]
  | .advances n => List.replicate n .advance
  | .narration n => List.replicate n .advance

private def localAdvances (p : Program) (id : Nat) (code : Code) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s => do
    let c ← s.cursor
    guard (c.scene == id)
    let next ← execute p s c (← code.fetch c.pc).op .advance
    localAdvances p id code n next

private theorem localAdvances_sound {p : Program} {code : Code} {id : Nat}
    {n : Nat} {s t : State}
    (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc) (h : localAdvances p id code n s = some t) :
    replay p s (List.replicate n .advance) = some t := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    cases cur : s.cursor with
    | none => simp [localAdvances,cur] at h
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = id
      · subst sc
        cases ins : code.fetch pc with
        | none => simp [localAdvances,cur,ins,guard] at h
        | some i =>
          cases ex : execute p s ⟨id,pc⟩ i.op .advance with
          | none => simp [localAdvances,cur,ins,ex,guard] at h
          | some u =>
            simp only [localAdvances,cur,ins,ex,guard,beq_self_eq_true,↓reduceIte,
              Option.bind_eq_bind,Option.some_bind,Option.pure_def] at h
            simp only [List.replicate_succ,replay,transition,cur,loc,ins,ex,
              Option.bind_eq_bind,Option.some_bind]
            exact ih h
      · simp [localAdvances,cur,guard,eq] at h; contradiction

def localAction (p : Program) (id : Nat) (code : Code) (s : State) (b : BatchAction) : Option State :=
  match b with
  | .advances n => localAdvances p id code n s
  | .act a => do
    let c ← s.cursor
    guard (c.scene == id)
    execute p s c (← code.fetch c.pc).op a
  | .narration n => do
    let c ← s.cursor
    guard (c.scene == id)
    guard (n ≤ code.narrations c.pc)
    return s.afterNarrations c n

private theorem localAction_sound {p : Program} {code : Code} {id : Nat}
    {s : State} {b : BatchAction} {t : State}
    (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc) (h : localAction p id code s b = some t) :
    replay p s b.actions = some t := by
  cases b with
  | advances n => exact localAdvances_sound loc h
  | act a =>
    cases cur : s.cursor with
    | none => simp [localAction,cur] at h
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = id
      · subst sc
        cases ins : code.fetch pc with
        | none => simp [localAction,cur,ins,guard] at h
        | some i =>
          simp [localAction,cur,ins,guard] at h
          simp [BatchAction.actions,replay,transition,cur,loc,ins,h]
      · simp [localAction,cur,guard,eq] at h; contradiction
  | narration n =>
    cases cur : s.cursor with
    | none => simp [localAction,cur] at h
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = id
      · subst sc
        by_cases room : n ≤ code.narrations pc
        · simp [localAction,cur,guard,room] at h
          cases h
          exact narration_steps loc cur room
        · simp [localAction,cur,guard,room] at h; contradiction
      · simp [localAction,cur,guard,eq] at h; contradiction

def localReplay (p : Program) (id : Nat) (code : Code) (s : State) : List BatchAction → Option State
  | [] => some s
  | b::rest => (localAction p id code s b).bind (fun t => localReplay p id code t rest)

theorem localReplay_sound {p : Program} {code : Code} {id : Nat}
    {s : State} {bs : List BatchAction} {t : State} (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc)
    (h : localReplay p id code s bs = some t) : replay p s (bs.flatMap BatchAction.actions) = some t := by
  induction bs generalizing s with
  | nil => exact h
  | cons b rest ih =>
    cases step : localAction p id code s b with
    | none => simp [localReplay,step] at h
    | some u =>
      simp only [List.flatMap_cons,replay_append,localAction_sound loc step,Option.bind_some]
      exact ih (by simpa [localReplay,step] using h)

theorem batch_reachable {p : Program} {code : Code} {id : Nat}
    {s : State} {bs : List BatchAction} {t : State} (loc : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc)
    (h : localReplay p id code s bs = some t) : Reachable p s t :=
  checkWitness_sound p ⟨s,bs.flatMap BatchAction.actions,t⟩ (decide_eq_true (localReplay_sound loc h))

theorem Reachable.trans {p : Program} {s u t : State} (a : Reachable p s u) (b : Reachable p u t) : Reachable p s t := by
  induction a with
  | refl => exact b
  | cons step _ ih => exact .cons step (ih b)

structure SceneView (p : Program) where
  id : Nat
  code : Code
  lookup : ∀ pc, p.fetch ⟨id,pc⟩ = code.fetch pc

def SceneView.ofFind {p : Program} (id : Nat) (sc : Scene)
    (found : p.sceneList.find? (·.id == id) = some sc) : SceneView p :=
  ⟨id,sc.stream,fun pc => by simp [Program.fetch,found]⟩

def sortedSceneIds : List Scene → Bool
  | [] | [_] => true
  | a :: b :: rest => a.id < b.id && sortedSceneIds (b :: rest)

private theorem sortedSceneIds_head_lt {a : Scene} {rest : List Scene}
    (h : sortedSceneIds (a :: rest) = true) : ∀ b ∈ rest, a.id < b.id := by
  induction rest generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [sortedSceneIds, Bool.and_eq_true, decide_eq_true_eq] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 b hmem)

theorem find?_eq_of_mem_of_sorted {scenes : List Scene} {sc : Scene}
    (sorted : sortedSceneIds scenes = true) (hmem : sc ∈ scenes) :
    scenes.find? (·.id == sc.id) = some sc := by
  induction scenes with
  | nil => cases hmem
  | cons a rest ih =>
    rcases List.mem_cons.mp hmem with rfl | hrest
    · simp [List.find?]
    · have hlt : a.id < sc.id := sortedSceneIds_head_lt sorted sc hrest
      have hne : (a.id == sc.id) = false := beq_false_of_ne (Nat.ne_of_lt hlt)
      have htail : sortedSceneIds rest = true := by
        cases rest with
        | nil => rfl
        | cons b bs => simp only [sortedSceneIds, Bool.and_eq_true] at sorted; exact sorted.2
      simp [List.find?, hne, ih htail hrest]

theorem scene_eq_of_id_eq_of_sorted {scenes : List Scene} {sc1 sc2 : Scene}
    (sorted : sortedSceneIds scenes = true)
    (h1 : sc1 ∈ scenes) (h2 : sc2 ∈ scenes) (hid : sc1.id = sc2.id) :
    sc1 = sc2 := by
  have f1 := find?_eq_of_mem_of_sorted sorted h1
  have f2 := find?_eq_of_mem_of_sorted sorted h2
  rw [hid] at f1
  exact Option.some.inj (f1.symm.trans f2)

inductive Block (p : Program) where
  | single (a : Action)
  | scene (view : SceneView p) (bs : List BatchAction)

def Block.run (p : Program) (s : State) : Block p → Option State
  | .single a => transition p s a
  | .scene v bs => localReplay p v.id v.code s bs

def Block.actions {p : Program} : Block p → List Action
  | .single a => [a]
  | .scene _ bs => bs.flatMap BatchAction.actions

private theorem block_sound {p : Program} {b : Block p} {s t : State} (h : b.run p s = some t) :
    replay p s b.actions = some t := by
  cases b with
  | single a => change transition p s a = some t at h; simp [Block.actions,replay,h]
  | scene v bs => exact localReplay_sound v.lookup h

def scriptRun (p : Program) (s : State) : List (Block p) → Option State
  | [] => some s
  | b::tail => (b.run p s).bind (fun u => scriptRun p u tail)

theorem script_replay {p : Program} {bs : List (Block p)} {s t : State} (ok : scriptRun p s bs = some t) :
    replay p s (bs.flatMap Block.actions) = some t := by
  induction bs generalizing s with
  | nil => exact ok
  | cons b tail ih =>
    cases h : b.run p s with
    | none => simp [scriptRun,h] at ok
    | some u =>
      simp only [List.flatMap_cons,replay_append,block_sound h,Option.bind_some]
      exact ih (by simpa [scriptRun,h] using ok)

theorem script_reachable {p : Program} {bs : List (Block p)} {s t : State} (ok : scriptRun p s bs = some t) : Reachable p s t :=
  checkWitness_sound p ⟨s,bs.flatMap Block.actions,t⟩ (decide_eq_true (script_replay ok))

/- Compile a scene to a continuation for each possible starting PC. Only a
non-fallthrough transfer needs a fresh tree lookup. A plan supplies inputs
and scene hints, never opcodes or states. Stopping early is safe: each leg
must still reach its exact claimed exit after one successful title entry. -/
namespace LinearReplay
noncomputable section

-- Direct list recursion avoids reducing the generic lookup/filter machinery
-- at every register access. Equality here includes the exact list order.
private def eq (a b : Slot) := Nat.beq a.index b.index && a.bank == b.bank

private def read (s : Store) (r : Slot) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun p _ t => bif eq p.1 r then p.2 else t) s

private def write (s : Store) (r : Slot) (n : Int) : Store :=
  let t := List.rec (motive := fun _ => Store) [] (fun p _ t => bif eq p.1 r then t else p::t) s
  bif n == 0 then t else (r,n)::t

private def eval (s : Store) : Expr → Int
  | .lit n => n
  | .read r => read s r
  | .bin op a b =>
    let x := eval s a
    let y := eval s b
    match op with
    | .add => x+y
    | .sub => x-y
    | .mul => x*y
    | .eq => truth (x == y)
    | .ne => truth (x != y)
    | .lt => truth (x < y)
    | .le => truth (x ≤ y)
    | .gt => truth (x > y)
    | .ge => truth (x ≥ y)
    | .and => truth (x != 0 && y != 0)
    | .or => truth (x != 0 || y != 0)

private theorem eq_correct (a b : Slot) : eq a b = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  cases a; cases b
  simp [eq, Nat.beq_eq, and_comm]

private theorem read_correct (s : Store) (r : Slot) : read s r = s.read r := by
  induction s with
  | nil => rfl
  | cons p t ih =>
    unfold read Store.read at *
    obtain ⟨a,b⟩ := p
    simp only [List.lookup_cons, ih]
    by_cases h : a = r
    · simp [eq_correct, h]
    · simp [eq_correct, beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

private theorem write_correct (s : Store) (r : Slot) (n : Int) : write s r n = s.write r n := by
  have h : List.rec (motive := fun _ => Store) [] (fun p _ t => bif eq p.1 r then t else p::t) s =
      s.filter (·.1 != r) := by
    induction s with
    | nil => rfl
    | cons p t ih =>
      simp only [ih]
      cases e : p.1 == r <;> simp [eq_correct, List.filter, bne, e]
  unfold write Store.write
  rw [h]
  cases n == 0 <;> rfl

private theorem eval_correct (s : Store) (e : Expr) : eval s e = e.eval s := by
  induction e with
  | lit => rfl
  | read => exact read_correct ..
  | bin op a b ha hb => cases op <;> simp [eval, Expr.eval, ha, hb]

def step (program : Program) (s : State) (c : Cursor) (o : Op) (b : Nat) : Option State :=
  let next := {s with cursor := some {c with pc := c.pc+1}}
  let put := fun r n => some {next with regs := write s.regs r n}
  match o with
  | .set r e => put r (eval s.regs e)
  | .menu r opts => if b%16 < opts.size then put r (b%16) else none
  | .dialog r => put r (truth (b%16 == 1))
  | .test e target =>
    if eval s.regs e != 0 then some next else some {s with cursor := some {c with pc := target}}
  | _ => execute program s c o .advance

def action (o : Op) (b : Nat) : Action :=
  match o with
  | .menu .. => .choose (b%16)
  | .dialog .. => .answer (b%16 == 1)
  | _ => .advance

theorem step_eq (p : Program) (s : State) (c : Cursor) (o : Op) (b : Nat) :
    step p s c o b = execute p s c o (action o b) := by
  cases o <;> simp [step, action, execute, write_correct, eval_correct, guard] <;> split <;> simp_all <;> rfl

variable {α : Type} {p : Program}

theorem narration {s : State} {id base n : Nat} (cur : s.cursor = some ⟨id,base⟩)
    (loc : ∀ i, i < n → ∃ l v, p.fetch ⟨id,base+i⟩ = some ⟨l,.nar v⟩) :
    replay p s (List.replicate n .advance) = some {s with cursor := some ⟨id,base+n⟩} := by
  induction n with
  | zero => simp [replay, ← cur]
  | succ n ih =>
    obtain ⟨l,v,h⟩ := loc n (by omega)
    rw [List.replicate_succ', replay_append, ih (fun i hi => loc i (by omega))]
    simp [replay, transition, h, execute, Nat.add_assoc]

-- Compute layout validity and extent in one traversal. A failed child
-- cannot certify a parent even if the other child has the expected length.
private def span : Code → Option Nat :=
  Code.rec (motive := fun _ => Option Nat)
    (fun rows => some rows.size)
    (fun n _ _ => some n)
    (fun n _ _ l r => match l, r with
      | some a, some b => if a == n then some (n+b) else none
      | _, _ => none)

private theorem span_eq (code : Code) :
    span code = if code.isDense then some code.extent else none := by
  induction code with
  | flat | narration => rfl
  | branch n l r il ir =>
    change (match span l, span r with
      | some a, some b => if a == n then some (n+b) else none
      | _, _ => none) = _
    rw [il,ir]
    by_cases h : l.extent = n <;> cases el : l.isDense <;> cases er : r.isDense <;>
      simp [Code.isDense, Code.extent, h, el, er]

def dense (code : Code) := (span code).isSome

theorem dense_eq (code : Code) : dense code = code.isDense := by
  unfold dense
  rw [span_eq]
  cases code.isDense <;> rfl

/-- Interpret the same code tree over concrete states or framed snapshots.
The input stream supplies a base-16 digit for each menu or dialog. -/
structure Machine (α : Type) where
  cursor : α → Option Cursor
  move : α → Cursor → α
  exec : α → Cursor → Op → Nat → Option α

/-- The caller chooses the relation preserved by each completed visit.
Entry witnesses use zero-cost replay, while segments use frame lifting. -/
structure Valid (p : Program) (m : Machine α) (R : α → α → Prop) : Prop where
  idle : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  op : ∀ {x y c i b}, m.cursor x = some c → p.fetch c = some i →
    m.exec x c i.op b = some y → R x y
  move : ∀ x c, m.cursor (m.move x c) = some c
  skip : ∀ {x id base n}, m.cursor x = some ⟨id,base⟩ →
    (∀ i, i < n → ∃ l v, p.fetch ⟨id,base+i⟩ = some ⟨l,.nar v⟩) →
    R x (m.move x ⟨id,base+n⟩)

private abbrev K (α : Type) := α → Nat → α × Nat
variable (m : Machine α) (R : α → α → Prop)

private def Good (id pc : Nat) (k : K α) :=
  ∀ s b, m.cursor s = some ⟨id,pc⟩ → R s (k s b).1

variable {m R} (ok : Valid p m R)
include ok

private def op (m : Machine α) (id pc : Nat) (o : Op) (k : K α) (s : α) (b : Nat) : α × Nat :=
  match m.exec s ⟨id,pc⟩ o b with
  | none => (s,b)
  | some u =>
    let d := match o with | .menu .. | .dialog .. => b/16 | _ => b
    if m.cursor u == some ⟨id,pc+1⟩ then k u d else (u,d)

private theorem op_good {id pc : Nat} {i : Instr} {k : K α}
    (loc : p.fetch ⟨id,pc⟩ = some i) (hk : Good m R id (pc+1) k) :
    Good m R id pc (op m id pc i.op k) := by
  intro s b cur
  unfold op
  cases ex : m.exec s ⟨id,pc⟩ i.op b with
  | none => exact ok.idle s
  | some u =>
    have h := ok.op cur loc ex
    simp only
    split
    · rename_i e; exact ok.trans h (hk u _ (eq_of_beq e))
    · exact h

private def flat (m : Machine α) (id : Nat) (k : K α) : List Instr → Nat → Nat → K α :=
  List.rec (motive := fun _ => Nat → Nat → K α)
    (fun _ _ => k)
    (fun i _ tail pc idx =>
      bif Nat.beq idx 0 then op m id pc i.op (tail (Nat.succ pc) 0)
      else tail (Nat.succ pc) (Nat.sub idx 1))

private theorem flat_good (id : Nat) (k : K α) (rows : List Instr) (base j : Nat)
    (loc : ∀ i, i < rows.length → p.fetch ⟨id,base+i⟩ = rows[i]?)
    (hk : Good m R id (base + rows.length) k) (hj : j ≤ rows.length) :
    Good m R id (base+j) (flat m id k rows base j) := by
  induction rows generalizing base j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst j; exact hk
  | cons i rows ih =>
    have tail := ih (base+1)
    have loc' : ∀ n, n < rows.length → p.fetch ⟨id,base+1+n⟩ = rows[n]? := by
      intro n hn
      rw [show base+1+n = base+(n+1) by omega, loc _ (by simp [hn])]
      simp
    have hk' : Good m R id (base+1+rows.length) k := by
      simpa [Nat.add_assoc, Nat.add_comm 1] using hk
    cases j with
    | zero => exact op_good ok (i := i) (by simpa using loc 0 (by simp)) (tail 0 loc' hk' (by omega))
    | succ j =>
      rw [show base+j.succ = base+1+j by omega]
      exact tail j loc' hk' (by simpa using hj)

-- On falling off the left subtree, continue at offset zero of the right.
-- Density ensures that this is exactly the PC reached by the left subtree.
private def build (m : Machine α) (id : Nat) : Code → Nat → K α → Nat → K α :=
  Code.rec (motive := fun _ => Nat → K α → Nat → K α)
    (fun rows base k => flat m id k rows.toList base)
    (fun n _ _ base k _ s b => k (m.move s ⟨id,Nat.add base n⟩) b)
    (fun n _ _ l r base k pc =>
      bif Nat.ble n pc then r (Nat.add base n) k (Nat.sub pc n)
      else l base (r (Nat.add base n) k 0) pc)

private theorem build_good (id : Nat) (code : Code) (base : Nat) (k : K α) (j : Nat)
    (dense : code.isDense = true)
    (loc : ∀ i, i < code.extent → p.fetch ⟨id,base+i⟩ = code.fetch i)
    (hk : Good m R id (base+code.extent) k) (hj : j ≤ code.extent) :
    Good m R id (base+j) (build m id code base k j) := by
  induction code generalizing base k j with
  | flat rows =>
    exact flat_good ok id k rows.toList base j (by simpa [Code.fetch,Code.extent] using loc)
      (by simpa [Code.extent] using hk) (by simpa [Code.extent] using hj)
  | narration n lines serials =>
    intro s b cur
    simp only [Code.extent] at *
    have h := ok.skip (n := n-j) cur (by
      intro i hi
      rw [Nat.add_assoc,loc _ (by omega), Code.fetch, if_pos (by omega)]
      exact ⟨_,_,rfl⟩)
    rw [show base+j+(n-j) = base+n by omega] at h
    exact ok.trans h (hk _ b (ok.move ..))
  | branch n l r il ir =>
    simp only [Code.isDense,Bool.and_eq_true,beq_iff_eq] at dense
    simp only [Code.extent] at *
    have right (i : Nat) (hi : i ≤ r.extent) :
        Good m R id (base+n+i) (build m id r (base+n) k i) := by
      apply ir _ _ _ dense.2 _ (by simpa [Nat.add_assoc] using hk) hi
      intro a ha
      rw [Nat.add_assoc, loc _ (by omega), Code.fetch, if_neg (by omega), Nat.add_sub_cancel_left]
    change Good m R _ _ (bif Nat.ble n j then build m id r (base+n) k (j-n)
      else build m id l base (build m id r (base+n) k 0) j)
    by_cases h : n ≤ j
    · rw [Nat.ble_eq.mpr h, cond_true]
      simpa [Nat.add_assoc, Nat.add_sub_of_le h] using right (j-n) (by omega)
    · have e : Nat.ble n j = false := by simp [← Bool.not_eq_true, Nat.ble_eq, h]
      rw [e, cond_false]
      apply il _ _ _ dense.1.1 _ _ (by omega)
      · intro a ha
        rw [loc _ (by omega), Code.fetch, if_pos (by omega)]
      · rw [dense.1.2]; exact right 0 (by omega)

private def visit (m : Machine α) (v : SceneView p) (k : K α) (s : α) (b : Nat) : α × Nat :=
  match m.cursor s with
  | none => (s,b)
  | some c =>
    bif Nat.beq c.scene v.id && decide (c.pc < v.code.extent) then
      match build m v.id v.code 0 Prod.mk c.pc s b with
      | (u,d) => k u d
    else (s,b)

private def Safe (R : α → α → Prop) (k : K α) := ∀ s b, R s (k s b).1

private theorem visit_safe (v : SceneView p) (dense : v.code.isDense = true) {k : K α}
    (hk : Safe R k) : Safe R (visit m v k) := by
  intro s b
  unfold visit
  cases cur : m.cursor s with
  | none => exact ok.idle s
  | some c =>
    simp only
    cases h : Nat.beq c.scene v.id && decide (c.pc < v.code.extent) with
    | false => exact ok.idle s
    | true =>
      simp only [Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at h
      have g := build_good ok v.id v.code 0 Prod.mk c.pc dense
        (fun i _ => by simpa using v.lookup i) (fun t _ _ => ok.idle t) (by omega)
      have prefixRun := g s b (by simpa [← h.1] using cur)
      cases e : build m v.id v.code 0 Prod.mk c.pc s b with
      | mk t d =>
        rw [e] at prefixRun
        exact ok.trans prefixRun (hk t d)

-- Fuel limits transfers within a single visit. Exhaustion returns the
-- current state and contributes no actions to the existential witness.
private def sweep (m : Machine α) (v : SceneView p) : Nat → K α :=
  Nat.rec (motive := fun _ => K α) Prod.mk (fun _ ih => visit m v ih)

def run (m : Machine α) : List (SceneView p) → K α :=
  List.rec (motive := fun _ => K α) Prod.mk (fun v _ k s b =>
    match sweep m v 128 s b with
    | (u,d) => k u d)

theorem run_safe (vs : List (SceneView p)) (hd : (vs.all fun v => dense v.code) = true) :
    ∀ s b, R s (run m vs s b).1 := by
  induction vs with
  | nil => exact fun s _ => ok.idle s
  | cons v vs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hd
    have iter (fuel : Nat) : Safe R (sweep m v fuel) := by
      induction fuel with
      | zero => exact fun s _ => ok.idle s
      | succ _ h => exact visit_safe ok v ((dense_eq _).symm.trans hd.1) h
    intro s b
    have h := iter 128 s b
    exact ok.trans h (ih hd.2 _ (sweep m v 128 s b).2)

end
end LinearReplay

end Clannad
