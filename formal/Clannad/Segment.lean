import Clannad.BatchReplay
import Clannad.EndingFlow

namespace Clannad.Segment

def Accepts (input base : Store) := ∀ r v, input.lookup r = some v → base.read r = v
abbrev Writes := List Slot
def localSlot (r : Slot) := r.bank != .g
def covered (w : Writes) (r : Slot) := localSlot r || w.contains r

/-- Locals and explicitly updated globals come from the reference execution.
Every other global retains its value from this particular input. -/
def Frame (base : Store) (w : Writes) (ref actual : Store) :=
  ∀ r, actual.read r = if covered w r then ref.read r else base.read r

structure Snapshot where
  state : State
  writes : Writes := []
  deriving DecidableEq, Inhabited

def Represents (base : Store) (x : Snapshot) (s : State) :=
  s = { x.state with regs := s.regs } ∧ Frame base x.writes x.state.regs s.regs

def valid (input : Store) (x : Snapshot) (r : Slot) :=
  covered x.writes r || input.lookup r == some (x.state.regs.read r)

theorem eval_agrees {input base : Store} {x : Snapshot} {regs : Store} {e : Expr}
    (a : Accepts input base) (h : Frame base x.writes x.state.regs regs)
    (ok : Ending.readsOnly (valid input x) e = true) : e.eval regs = e.eval x.state.regs :=
  Ending.eval_eq_on_reads (fun r hr => by
    rw [h r]
    by_cases hc : covered x.writes r = true
    · simp only [hc, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      simp only [valid, hc, Bool.false_or, beq_iff_eq] at hr
      exact a r _ hr) ok

def mark (w : Writes) (r : Slot) :=
  if localSlot r || w.contains r then w else r :: w

theorem covered_mark {w : Writes} {d r : Slot} : covered (mark w d) r = (r == d || covered w r) := by
  by_cases eq : r = d
  · subst eq
    by_cases loc : localSlot r = true
    · simp only [mark, covered, loc, Bool.true_or, ↓reduceIte, beq_self_eq_true]
    · by_cases mem : w.contains r = true
      · simp only [mark, covered, loc, mem, Bool.false_or, ↓reduceIte, beq_self_eq_true, Bool.or_true]
      · simp only [mark, covered, loc, mem, Bool.false_or, Bool.or_false, Bool.false_eq_true,
          ↓reduceIte, List.contains_cons, beq_self_eq_true, Bool.true_or]
  · have hne : (r == d) = false := beq_eq_false_iff_ne.mpr eq
    simp only [hne, Bool.false_or, mark, covered]
    split
    · rfl
    · simp only [List.contains_cons, hne, Bool.false_or]

theorem frame_write {base : Store} {w : Writes} {ref regs : Store} {d : Slot} {v : Int}
    (h : Frame base w ref regs) :
    Frame base (mark w d) (ref.write d v) (regs.write d v) := fun r => by
  by_cases e : r = d
  · simp only [Store.read_write, covered_mark, e, beq_self_eq_true, Bool.true_or, ↓reduceIte]
  · simp only [Store.read_write, covered_mark, e, beq_eq_false_iff_ne.mpr e, Bool.false_or, ↓reduceIte, h r]

def persistent (s : Store) : Store := s.filter (·.1.bank == .g)

theorem persistent_read (s : Store) (r : Slot) :
    (persistent s).read r = if r.bank == .g then s.read r else 0 := by
  unfold persistent Store.read
  rw [Store.lookupFilter s (fun k => k.bank == .g)]
  split <;> rfl

theorem frame_persistent {base : Store} {w : Writes} {ref regs : Store}
    (h : Frame base w ref regs) :
    Frame base w (persistent ref) (persistent regs) := fun r => by
  rw [persistent_read, persistent_read]
  cases r with
  | mk b i =>
    cases b
    · rfl
    · exact h _
    · rfl
    · rfl

def promote (input : Store) (mode : Slot) : List Promotion → Snapshot → Option Snapshot
  | [], x => some x
  | rule :: tail, x => do
    guard (Ending.readsOnly (valid input x) rule.guard)
    let y := if rule.guard.eval x.state.regs != 0 then
      { state := { x.state with regs := x.state.regs.write mode rule.mode }, writes := mark x.writes mode }
      else x
    promote input mode tail y

theorem promote_sound {input base : Store} {x : Snapshot} {regs : Store} {mode : Slot}
    {rules : List Promotion} {y : Snapshot}
    (a : Accepts input base) (h : Frame base x.writes x.state.regs regs)
    (ok : promote input mode rules x = some y) :
    Frame base y.writes y.state.regs (rules.foldl (fun s rule =>
      if rule.guard.eval s != 0 then s.write mode rule.mode else s) regs) := by
  induction rules generalizing x regs with
  | nil => cases ok; exact h
  | cons rule tail ih =>
    simp only [promote, guard, Option.bind_eq_bind] at ok
    split at ok <;> try contradiction
    rename_i bound
    simp only [Option.pure_def, Option.bind] at ok
    simp only [List.foldl_cons, eval_agrees a h bound]
    split at ok <;> rename_i cond <;> simp only [cond, if_true, if_false] <;> first
      | exact ih (x := ⟨_,_⟩) (frame_write h) ok
      | exact ih h ok

def redraw (input : Store) (p : Program) (x : Snapshot) :=
  promote input p.mode p.promotions.toList ⟨{ names := x.state.names, regs := persistent x.state.regs }, x.writes⟩

theorem promote_control {input : Store} {mode : Slot} {rules : List Promotion} {x y : Snapshot}
    {r : Store} (ok : promote input mode rules x = some y) :
    { y.state with regs := r } = { x.state with regs := r } := by
  induction rules generalizing x with
  | nil => cases ok; rfl
  | cons rule tail ih =>
    simp only [promote, guard, Option.bind_eq_bind] at ok
    split at ok <;> try contradiction
    simp only [Option.pure_def, Option.bind] at ok
    split at ok <;> have step := ih ok <;> exact step

theorem redraw_sound {input base : Store} {x : Snapshot} {s : State} {p : Program} {y : Snapshot}
    (a : Accepts input base) (h : Represents base x s)
    (ok : redraw input p x = some y) : Represents base y (title p s) := by
  have ctrl := promote_control (r := (title p s).regs) ok
  have names := congrArg State.names h.1
  constructor
  · rw [ctrl]
    simp only [title, names]
  · simpa only [title, titleUpdate, Array.foldl_toList] using
      promote_sound (x := ⟨_,x.writes⟩) a (frame_persistent h.2) ok

def permitted (input : Store) (x : Snapshot) : Op → Bool
  | .set _ e | .test e _ => Ending.readsOnly (valid input x) e
  | _ => true

def afterWrites (w : Writes) (op : Op) :=
  match op.destination with
  | some d => mark w d
  | none => w

private theorem execute_lift {input base : Store} {x : Snapshot} {regs : Store} {op : Op}
    {p : Program} {c : Cursor} {action : Action} {t : State}
    (a : Accepts input base) (h : Frame base x.writes x.state.regs regs)
    (bound : permitted input x op = true) (ok : execute p x.state c op action = some t) :
    ∃ u, execute p { x.state with regs } c op action = some u ∧
      (if t.cursor.isNone then u = title p { x.state with regs }
       else Represents base ⟨t, afterWrites x.writes op⟩ u) := by
  refine execute_cases (motive := fun op action t =>
      permitted input x op = true →
      ∃ u, execute p { x.state with regs } c op action = some u ∧
        (if t.cursor.isNone then u = title p { x.state with regs }
         else Represents base ⟨t, afterWrites x.writes op⟩ u)) ok
    (set := fun r e hbound => by
      refine ⟨_, rfl, ?_⟩
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, afterWrites, Op.destination,
        eval_agrees a h hbound]
      exact ⟨rfl, frame_write h⟩)
    (test := fun e pc hbound => by
      refine ⟨_, rfl, ?_⟩
      simp only [eval_agrees a h hbound]
      split <;> exact ⟨rfl, h⟩)
    (go := fun _ _ => ⟨_, rfl, ⟨rfl, h⟩⟩)
    (jump := fun _ _ _ => ⟨_, rfl, ⟨rfl, h⟩⟩)
    (call := fun _ _ _ => ⟨_, rfl, ⟨rfl, h⟩⟩)
    (ret := fun _ => by
      cases hstk : x.state.stack with
      | nil =>
        refine ⟨title p { x.state with regs }, ?_, ?_⟩
        · simp only [execute, hstk, Option.pure_def]
        · simp only [title, Option.isNone_none, ↓reduceIte]
      | cons dest rest =>
        refine ⟨{ x.state with cursor := some dest, stack := rest, regs }, ?_, ⟨rfl, h⟩⟩
        simp only [execute, hstk, Option.pure_def])
    (returnmenu := fun _ => ⟨title p { x.state with regs }, rfl, rfl⟩)
    (narInterrupt := fun _ hsys _ => by
      refine ⟨title p { x.state with regs }, ?_, rfl⟩
      simp only [execute, hsys, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.some_bind])
    (menuInterrupt := fun _ _ hsys _ => by
      refine ⟨title p { x.state with regs }, ?_, rfl⟩
      simp only [execute, hsys, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.some_bind])
    (menuChoose := fun r _ i hlt _ => by
      refine ⟨{ x.state with cursor := some { c with pc := c.pc + 1 }, regs := regs.write r i },
        ?_, ⟨rfl, frame_write h⟩⟩
      simp only [execute, hlt, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind, Option.some_bind])
    (syscom := fun _ _ => ⟨_, rfl, ⟨rfl, h⟩⟩)
    (narAdvance := fun _ _ => ⟨_, rfl, ⟨rfl, h⟩⟩)
    (event := fun _ _ => ⟨_, rfl, ⟨rfl, h⟩⟩)
    (dialog := fun _ _ _ => ⟨_, rfl, ⟨rfl, frame_write h⟩⟩)
    (nameCheck := fun r i d b hnames _ => by
      rcases hnames with ⟨hn, rfl⟩ | ⟨index, bits, hn, hbits, rfl⟩
      · refine ⟨{ x.state with cursor := some { c with pc := c.pc + 1 }, regs := regs.write r (truth b) },
          ?_, ⟨rfl, frame_write h⟩⟩
        simp only [execute, hn, Option.pure_def]
      · refine ⟨{ x.state with cursor := some { c with pc := c.pc + 1 }, regs := regs.write r (truth (bits.testBit i)) },
          ?_, ⟨rfl, frame_write h⟩⟩
        simp only [execute, hn, hbits, Option.bind_eq_bind, Option.some_bind, Option.pure_def])
    bound

def instruction (input : Store) (p : Program) (x : Snapshot) (c : Cursor) (op : Op)
    (action : Action) : Option Snapshot := do
  guard (permitted input x op)
  let t ← execute p x.state c op action
  if t.cursor.isNone then redraw input p x else return ⟨t, afterWrites x.writes op⟩

theorem instruction_sound {input base : Store} {x : Snapshot} {s : State} {c : Cursor}
    {p : Program} {ins : Instr} {act : Action} {y : Snapshot}
    (a : Accepts input base) (h : Represents base x s)
    (cur : x.state.cursor = some c) (fetch : p.fetch c = some ins)
    (ok : instruction input p x c ins.op act = some y) :
    ∃ t, Step p s t ∧ Represents base y t := by
  cases permitted_eq : permitted input x ins.op <;>
    simp only [instruction, permitted_eq, guard, Option.bind_eq_bind, Option.pure_def, Option.bind] at ok
  · contradiction
  cases ex : execute p x.state c ins.op act with
  | none => simp only [ex] at ok; contradiction
  | some result =>
    obtain ⟨t, real, relation⟩ := execute_lift a h.2 permitted_eq ex
    refine ⟨t, .act act ?_, ?_⟩
    · rw [h.1]
      simpa only [transition, cur, fetch, Option.bind_eq_bind, Option.bind_some] using real
    · cases atTitle : result.cursor <;>
        simp only [ex, atTitle, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at ok relation
      · rw [relation]
        exact redraw_sound a ⟨rfl,h.2⟩ ok
      · cases ok; exact relation

def enter (input : Store) (p : Program) (x : Snapshot) (i : Nat) : Option Snapshot := do
  guard x.state.cursor.isNone
  let entry ← p.entries[i]?
  guard (Ending.readsOnly (valid input x) entry.guard)
  let t ← enterTitle p x.state (.enter i)
  return ⟨t,x.writes⟩

theorem enter_sound {input base : Store} {x : Snapshot} {s : State} {p : Program} {i : Nat} {y : Snapshot}
    (a : Accepts input base) (h : Represents base x s)
    (ok : enter input p x i = some y) : ∃ t, Step p s t ∧ Represents base y t := by
  cases cur : x.state.cursor <;> cases entry : p.entries[i]? <;>
    simp only [enter, cur, entry, Option.isNone_none, Option.isNone_some, Bool.false_eq_true,
      ↓reduceIte, guard, Option.bind_eq_bind, Option.pure_def, Option.bind, failure] at ok
  all_goals try contradiction
  rename_i e
  by_cases bound : Ending.readsOnly (valid input x) e.guard = true
  · simp only [bound, ↓reduceIte, enterTitle, entry, guard, Option.bind_eq_bind, Option.pure_def,
      Option.bind, failure] at ok
    by_cases enabled : e.guard.eval x.state.regs = 0
    · simp only [enabled, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at ok; contradiction
    · simp only [bne_iff_ne, ne_eq, enabled, not_false_eq_true, ↓reduceIte, Option.some.injEq] at ok
      subst y
      refine ⟨{ cursor := some ⟨e.scene,0⟩, names := x.state.names, regs := persistent s.regs },
        .act (.enter i) ?_, ⟨rfl,frame_persistent h.2⟩⟩
      rw [h.1]
      simp only [transition, cur, enterTitle, entry, guard, Option.bind_eq_bind, Option.some_bind,
        eval_agrees a h.2 bound, bne_iff_ne, ne_eq, enabled, not_false_eq_true, ↓reduceIte,
        Option.pure_def, persistent]
  · simp only [bound, ↓reduceIte] at ok; contradiction

def localAdvances {p : Program} (input : Store) (v : SceneView p) : Nat → Snapshot → Option Snapshot
  | 0, x => some x
  | n + 1, x => do
    let c ← x.state.cursor
    guard (c.scene == v.id)
    let next ← instruction input p x c (← v.code.fetch c.pc).op .advance
    localAdvances input v n next

def localStep {p : Program} (input : Store) (v : SceneView p) (x : Snapshot) (b : BatchAction) : Option Snapshot :=
  match b with
  | .advances n => localAdvances input v n x
  | .act action => do
    let c ← x.state.cursor
    guard (c.scene == v.id)
    instruction input p x c (← v.code.fetch c.pc).op action
  | .narration n => do
    let c ← x.state.cursor
    guard (c.scene == v.id)
    guard (n ≤ v.code.narrations c.pc)
    return {x with state := x.state.afterNarrations c n}

abbrev Lifts (p : Program) (base : Store) (x y : Snapshot) :=
  ∀ s, Represents base x s → ∃ t, Reachable p s t ∧ Represents base y t

theorem Lifts.trans {p : Program} {base : Store} {x y z : Snapshot}
    (l : Lifts p base x y) (r : Lifts p base y z) : Lifts p base x z :=
  fun s hs => let ⟨t,st,ht⟩ := l s hs
              let ⟨u,tu,hu⟩ := r t ht
              ⟨u,st.trans tu,hu⟩

private theorem localAdvances_sound {p : Program} {v : SceneView p} {input base : Store}
    {n : Nat} {x y : Snapshot} (a : Accepts input base)
    (ok : localAdvances input v n x = some y) : Lifts p base x y := by
  induction n generalizing x with
  | zero => cases ok; exact fun s hs => ⟨s,.refl _,hs⟩
  | succ n ih =>
    cases cur : x.state.cursor with
    | none => simp only [localAdvances, cur, Option.bind_eq_bind, Option.bind_none] at ok; contradiction
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = v.id
      · subst sc
        cases ins : v.code.fetch pc with
        | none =>
          simp only [localAdvances, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
            guard, ↓reduceIte, Option.pure_def, ins, Option.none_bind] at ok
          contradiction
        | some i =>
          cases step : instruction input p x ⟨v.id,pc⟩ i.op .advance with
          | none =>
            simp only [localAdvances, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
              guard, ↓reduceIte, Option.pure_def, ins, step, Option.none_bind] at ok
            contradiction
          | some z =>
            have rest : localAdvances input v n z = some y := by
              simpa only [localAdvances, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
                guard, ↓reduceIte, Option.pure_def, ins, step] using ok
            have first : Lifts p base x z := fun s hs => by
              obtain ⟨t,st,ht⟩ := instruction_sound a hs cur ((v.lookup pc).trans ins) step
              exact ⟨t,.cons st (.refl _),ht⟩
            exact first.trans (ih rest)
      · simp only [localAdvances, cur, Option.bind_eq_bind, Option.some_bind,
          beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, guard, ↓reduceIte, failure,
          Option.none_bind] at ok
        contradiction

theorem localStep_sound {p : Program} {v : SceneView p} {input base : Store} {x : Snapshot}
    {b : BatchAction} {y : Snapshot} (a : Accepts input base) (ok : localStep input v x b = some y) :
    Lifts p base x y := by
  cases b with
  | advances n => exact localAdvances_sound a ok
  | act action =>
    intro s h
    cases cur : x.state.cursor with
    | none => simp only [localStep, cur, Option.bind_eq_bind, Option.bind_none] at ok; contradiction
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = v.id
      · subst sc
        cases ins : v.code.fetch pc with
        | none =>
          simp only [localStep, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
            guard, ↓reduceIte, Option.pure_def, ins, Option.none_bind] at ok
          contradiction
        | some i =>
          obtain ⟨t,step,ht⟩ := instruction_sound a h cur ((v.lookup pc).trans ins)
            (by simpa only [localStep, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
              guard, ↓reduceIte, Option.pure_def, ins] using ok)
          exact ⟨t,.cons step (.refl _),ht⟩
      · simp only [localStep, cur, Option.bind_eq_bind, Option.some_bind, beq_eq_false_iff_ne.mpr eq,
          Bool.false_eq_true, guard, ↓reduceIte, failure, Option.none_bind] at ok
        contradiction
  | narration n =>
    intro s h
    cases cur : x.state.cursor with
    | none => simp only [localStep, cur, Option.bind_eq_bind, Option.bind_none] at ok; contradiction
    | some c =>
      obtain ⟨sc,pc⟩ := c
      by_cases eq : sc = v.id
      · subst sc
        by_cases room : n ≤ v.code.narrations pc
        · simp only [localStep, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
            guard, room, ↓reduceIte, Option.pure_def, Option.some.injEq] at ok
          subst y
          have cs : s.cursor = some ⟨v.id,pc⟩ := (congrArg State.cursor h.1).trans cur
          exact ⟨s.afterNarrations ⟨v.id,pc⟩ n,
            replay_sound (narration_steps v.lookup cs room), by
              exact ⟨congrArg (fun z => z.afterNarrations ⟨v.id,pc⟩ n) h.1,h.2⟩⟩
        · simp only [localStep, cur, Option.bind_eq_bind, Option.some_bind, beq_self_eq_true,
            guard, room, ↓reduceIte, Option.pure_def, failure, Option.none_bind] at ok
          contradiction
      · simp only [localStep, cur, Option.bind_eq_bind, Option.some_bind, beq_eq_false_iff_ne.mpr eq,
          Bool.false_eq_true, guard, ↓reduceIte, failure, Option.none_bind] at ok
        contradiction

def walk {α : Type} (step : α → Snapshot → Option Snapshot) : List α → Snapshot → Option Snapshot
  | [], x => some x
  | b :: tail, x => (step b x).bind (walk step tail)

theorem walk_sound {α : Type} {step : α → Snapshot → Option Snapshot} {p : Program} {base : Store}
    {bs : List α} {x y : Snapshot}
    (sound : ∀ b x y, step b x = some y → Lifts p base x y)
    (ok : walk step bs x = some y) : Lifts p base x y := by
  induction bs generalizing x with
  | nil => cases ok; exact fun s hs => ⟨s,.refl _,hs⟩
  | cons b tail ih =>
    cases one : step b x with
    | none => simp only [walk, one, Option.bind_none] at ok; contradiction
    | some z => exact (sound b x z one).trans (ih (by simpa only [walk, one, Option.bind_some] using ok))

inductive Part (p : Program) where
  | enter (i : Nat)
  | scene (v : SceneView p) (steps : List BatchAction)

/-- Each scene consumes exactly one view. Entry steps do not consume views. -/
def attachViews {p : Program} : List (SceneView p) → List WitnessPart → Option (List (Part p))
  | [], [] => some []
  | vs, .enter i :: rest => (attachViews vs rest).map (.enter i :: ·)
  | v :: vs, .scene steps :: rest => (attachViews vs rest).map (.scene v steps :: ·)
  | _, _ => none

example {p : Program} (v : SceneView p) :
    attachViews [v] ([.enter 0, .scene []] ++ [.scene [.advances 1]]) = none := rfl

example {p : Program} (v : SceneView p) :
    attachViews [v, v] [.enter 0, .scene []] = none := rfl

def Part.run {p : Program} (input : Store) : Part p → Snapshot → Option Snapshot
  | .enter i, x => Segment.enter input p x i
  | .scene v steps, x => walk (fun b z => localStep input v z b) steps x

theorem checked {p : Program} {parts : List (Part p)} {input base : Store} {x y : Snapshot}
    (a : Accepts input base) (ok : walk (Part.run input) parts x = some y) :
    Lifts p base x y := by
  apply walk_sound (bs := parts) _ ok
  intro b z u h
  cases b with
  | enter i =>
    intro s hs
    obtain ⟨t,one,ht⟩ := enter_sound a hs h
    exact ⟨t,.cons one (.refl _),ht⟩
  | scene v steps => exact walk_sound (fun b z _ hb => localStep_sound (v := v) (b := b) (x := z) a hb) h

def initial (input : Store) : Snapshot :=
  ⟨{regs := persistent (input.filter (·.2 != 0))},[]⟩

/-- A checked segment can be instantiated at every admissible title. -/
structure Certified (p : Program) where
  input : Store
  exit : Snapshot
  parts : List (Part p)
  sound : ∀ base, Accepts input base → Lifts p base (initial input) exit

def Certified.ofParts {p : Program} (input : Store) (exit : Snapshot) (parts : List (Part p))
    (ok : walk (Part.run input) parts (initial input) = some exit) : Certified p :=
  ⟨input,exit,parts,fun _ a => checked a ok⟩

def overlay (w : Writes) (after before : Store) : Store :=
  after.filter (covered w ·.1) ++ before.filter (!covered w ·.1)

theorem overlay_read {w : Writes} {after before : Store} {r : Slot} : (overlay w after before).read r =
    if covered w r then after.read r else before.read r := by
  unfold overlay Store.read
  rw [List.lookup_append, Store.lookupFilter, Store.lookupFilter before (fun k => !covered w k)]
  cases covered w r
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Option.none_or]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Option.or_none]

def combine (before after : Snapshot) : Snapshot :=
  ⟨{after.state with regs := overlay after.writes after.state.regs before.state.regs},
    after.writes ++ before.writes⟩

theorem frame_chain {base : Store} {x : Snapshot} {mid : Store} {y : Snapshot} {last : Store}
    (ab : Frame base x.writes x.state.regs mid)
    (bc : Frame mid y.writes y.state.regs last) :
    Frame base (combine x y).writes (combine x y).state.regs last := fun r => by
  rw [bc r, ab r]
  by_cases loc : localSlot r = true
  · simp only [combine, overlay_read, covered, loc, Bool.true_or, ↓reduceIte]
  · by_cases b : r ∈ x.writes <;> by_cases c : r ∈ y.writes <;>
      simp only [combine, overlay_read, covered, loc, Bool.false_or, List.contains_iff_mem,
        List.mem_append, b, c, decide_true, decide_false, or_true, true_or, or_false,
        Bool.false_eq_true, ↓reduceIte]

def attach {p : Program} (input : Store) (seg : Certified p) (x : Snapshot) : Option Snapshot := do
  guard (x.state == {regs := persistent x.state.regs})
  guard (seg.input.all fun (r,v) => valid input x r && x.state.regs.read r == v)
  return combine x seg.exit

theorem attach_sound {input base : Store} {p : Program} {x y : Snapshot}
    (a : Accepts input base) (seg : Certified p)
    (ok : attach input seg x = some y) : Lifts p base x y := by
  intro s hs
  simp only [attach,guard,Option.bind_eq_bind,Option.pure_def,Option.bind] at ok
  split at ok <;> try contradiction
  rename_i title
  split at ok <;> try contradiction
  rename_i required
  split at title <;> try contradiction
  split at required <;> try contradiction
  cases ok
  have ctrl : x.state = {regs := persistent x.state.regs} := eq_of_beq (by assumption)
  have fits : Accepts seg.input s.regs := by
    intro r v found
    obtain ⟨l₁,l₂,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have mem : (r,v) ∈ seg.input := by rw [eq]; exact List.mem_append_right _ (List.mem_cons_self _ _)
    have pair := List.all_eq_true.mp (by assumption : seg.input.all (fun (r,v) => valid input x r && x.state.regs.read r == v) = true) _ mem
    simp only [Bool.and_eq_true,beq_iff_eq] at pair
    exact (eval_agrees (e := .read r) a hs.2 pair.1).trans pair.2
  have start : Represents s.regs (initial seg.input) s := by
    constructor
    · exact hs.1.trans (congrArg (fun z : State => {z with regs := s.regs}) ctrl)
    · intro r
      cases loc : localSlot r
      · simp only [initial, covered, loc, List.contains_nil, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      · have ng : (r.bank == .g) = false := by
          simpa only [localSlot, bne_iff_ne, ne_eq, beq_eq_false_iff_ne] using loc
        have eq := congrArg (fun z : State => z.regs.read r) ctrl
        simpa only [hs.2 r, initial, covered, loc, Bool.true_or, ↓reduceIte, persistent_read, ng,
          Bool.false_eq_true] using eq
  obtain ⟨t,reach,ht⟩ := seg.sound s.regs fits s start
  exact ⟨t,reach,ht.1,frame_chain hs.2 ht.2⟩

/-- Compose certified exits without inspecting either segment's instructions. -/
theorem compose {p : Program} {segments : List (Certified p)} {input base : Store} {x y : Snapshot}
    (a : Accepts input base) (ok : walk (attach input) segments x = some y) :
    Lifts p base x y :=
  walk_sound (fun seg _ _ h => attach_sound a seg h) ok

theorem accepts_of_all {input base : Store} (h : input.all (fun (r,v) => base.read r == v) = true) : Accepts input base := by
  intro r v found
  obtain ⟨l₁,l₂,eq,_⟩ := List.lookup_eq_some_iff.mp found
  exact eq_of_beq (List.all_eq_true.mp h (r,v) (by rw [eq]; exact List.mem_append_right _ (List.mem_cons_self _ _)))

theorem title_start (base input : Store) :
    Represents (persistent base) (initial input) {regs := persistent base} := by
  refine ⟨rfl, fun r => ?_⟩
  by_cases g : r.bank = .g
  · simp only [initial, covered, localSlot, g, bne_self_eq_false, List.contains_nil,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  · simp only [initial, covered, localSlot, persistent_read, beq_eq_false_iff_ne.mpr g,
      Bool.false_eq_true, ↓reduceIte, ite_self]

/- Segment plans keep the exact final action sequence so an interrupt
or a mid-scene stop is checked by the original local replay theorem. -/
namespace Plan
open LinearReplay
noncomputable section

private def exec (p : Program) (input : Store) (x : Snapshot) (c : Cursor) (o : Op)
    (b : Nat) : Option Snapshot :=
  bif permitted input x o then
    match LinearReplay.step p x.state c o b with
    | none => none
    | some t => bif t.cursor.isNone then redraw input p x else some ⟨t, afterWrites x.writes o⟩
  else none

private theorem exec_eq (p : Program) (input : Store) (x : Snapshot) (c : Cursor) (o : Op)
    (b : Nat) : exec p input x c o b = instruction input p x c o (action o b) := by
  unfold exec instruction
  rw [step_eq]
  cases permitted input x o
  · rfl
  simp [guard]
  cases execute p x.state c o (action o b) with
  | none => rfl
  | some t => simp

private def machine (p : Program) (input : Store) : Machine Snapshot :=
  ⟨fun x => x.state.cursor, fun x c => {x with state := {x.state with cursor := some c}}, exec p input⟩

private theorem valid {p : Program} {base input : Store} (a : Accepts input base) :
    Valid p (machine p input) (Lifts p base) where
  idle _ s h := ⟨s,.refl _,h⟩
  trans := Lifts.trans
  move _ _ := rfl
  op := by
    intro x y c i b cur loc ex s h
    change exec p input x c i.op b = some y at ex
    rw [exec_eq] at ex
    obtain ⟨t,one,ht⟩ := instruction_sound a h cur loc (act := action i.op b) ex
    exact ⟨t,.cons one (.refl _),ht⟩
  skip := by
    intro x id basePC n cur loc s h
    have pos : s.cursor = some ⟨id,basePC⟩ := (congrArg State.cursor h.1).trans cur
    exact ⟨_, replay_sound (narration pos loc),
      congrArg (fun z => z.afterNarrations ⟨id,basePC⟩ n) h.1,h.2⟩

-- Only input digits affect straight-line execution. As in EntryReplay,
-- each menu or dialog consumes one base-16 digit. These are hints: a
-- successful certificate always checks the exact snapshot, including writes.
private def bits {p : Program} : List (Part p) → Nat :=
  List.rec (motive := fun _ => Nat) 0 fun part _ rest =>
    match part with
    | .enter _ => rest
    | .scene _ bs =>
      List.rec (motive := fun _ => Nat) rest (fun a _ t =>
        match a with
        | .act (.choose j) => Nat.add j (Nat.mul 16 t)
        | .act (.answer y) => Nat.add (if y then 1 else 0) (Nat.mul 16 t)
        | _ => t) bs

private def visits {p : Program} (parts : List (Part p)) : List (SceneView p) :=
  parts.dropLast.filterMap fun
    | .scene v _ => some v
    | .enter _ => none

private def checkFrom {p : Program} (input : Store) (exit : Snapshot) (i : Nat)
    (parts : List (Part p)) : Bool :=
  let vs := visits parts
  (vs.all fun v => LinearReplay.dense v.code) &&
    match enter input p (initial input) i with
    | none => false
    | some x =>
      let y := (run (machine p input) vs x (bits parts.dropLast)).1
      decide (walk (Part.run input) parts.getLast?.toList y = some exit)

def check {p : Program} (input : Store) (exit : Snapshot) : List (Part p) → Bool
  | .enter i :: parts => checkFrom input exit i parts
  | _ => false

theorem sound {p : Program} {input base : Store} {exit : Snapshot} {parts : List (Part p)}
    (ok : check input exit parts = true) (a : Accepts input base) :
    Lifts p base (initial input) exit := by
  match parts with
  | [] | .scene .. :: _ => contradiction
  | .enter i :: parts =>
    simp only [check, checkFrom, Bool.and_eq_true] at ok
    cases e : enter input p (initial input) i with
    | none => simp [e] at ok
    | some x =>
      have start : Lifts p base (initial input) x := by
        intro s h
        obtain ⟨t,one,ht⟩ := enter_sound a h e
        exact ⟨t,.cons one (.refl _),ht⟩
      have mid := run_safe (valid (p := p) a) _ ok.1 x (bits parts.dropLast)
      exact start.trans (mid.trans (checked a (parts := parts.getLast?.toList)
        (by simpa [e] using ok.2)))

end
end Plan

/-- Certify reachability from every accepted store. The prefix supplies
scene and input hints, not a claim about the length of a particular trace. -/
def Certified.ofPlan {p : Program} (input : Store) (exit : Snapshot) (parts : List (Part p))
    (ok : Plan.check input exit parts = true) : Certified p :=
  ⟨input,exit,parts,fun _ => Plan.sound ok⟩

end Clannad.Segment
