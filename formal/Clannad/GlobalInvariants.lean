import Clannad.ProgramIndex
import Clannad.Semantics

namespace Clannad.GlobalInvariants

/-!
# Universal Global Invariants of CLANNAD (Steam Build 6751983)

Kernel-checked inductive invariants proved directly over `Reachable Generated.program`
for all `NameMode` values (default and custom names), arbitrary legal interrupts, and
arbitrary title re-entries. Decoupled from guidebook presentation layout.
-/

/-! ## Generic PC-indexed static bytecode checker -/

def checkFlatAt (rows : Array Instr) (base : Nat) (opOk : Nat → Instr → Bool) (i : Nat := 0) : Bool :=
  if h : i < rows.size then
    opOk (base + i) rows[i] && checkFlatAt rows base opOk (i + 1)
  else true
termination_by rows.size - i

theorem checkFlatAt_sound {rows : Array Instr} {base : Nat} {opOk : Nat → Instr → Bool}
    {i j : Nat} {ins : Instr}
    (ok : checkFlatAt rows base opOk i = true) (hle : i ≤ j) (hget : rows[j]? = some ins) :
    opOk (base + j) ins = true := by
  unfold checkFlatAt at ok
  split at ok
  · rename_i hlt
    simp only [Bool.and_eq_true] at ok
    by_cases heq : i = j
    · subst heq
      rw [Array.getElem?_eq_getElem hlt] at hget
      cases hget
      exact ok.1
    · exact checkFlatAt_sound ok.2 (by omega) hget
  · rename_i hge
    have : rows[j]? = none := Array.getElem?_eq_none (by omega)
    rw [this] at hget
    contradiction
termination_by rows.size - i

def checkCodeAt (base : Nat) (opOk : Nat → Instr → Bool) (narOk : Nat → Nat → Bool) : Code → Bool
  | .flat rows => checkFlatAt rows base opOk
  | .narration n _ _ => narOk base n
  | .branch k l r => checkCodeAt base opOk narOk l && checkCodeAt (base + k) opOk narOk r

theorem checkCodeAt_sound {code : Code} {base pc : Nat} {opOk : Nat → Instr → Bool}
    {narOk : Nat → Nat → Bool} {ins : Instr}
    (passed : checkCodeAt base opOk narOk code = true)
    (nar : ∀ b n p, narOk b n = true → b ≤ p → p < b + n →
      ∀ line serial, opOk p ⟨line, .nar (some serial)⟩ = true)
    (fetched : code.fetch pc = some ins) :
    opOk (base + pc) ins = true := by
  induction code generalizing base pc with
  | flat rows =>
    exact checkFlatAt_sound passed (Nat.zero_le pc) fetched
  | narration n lines serials =>
    simp only [Code.fetch] at fetched
    split at fetched
    · rename_i hlt
      cases fetched
      exact nar base n (base + pc) passed (Nat.le_add_right base pc) (by omega) _ _
    · contradiction
  | branch k l r il ir =>
    simp only [checkCodeAt, Bool.and_eq_true] at passed
    simp only [Code.fetch] at fetched
    split at fetched
    · exact il passed.1 fetched
    · rename_i hge
      have hsub := ir passed.2 fetched
      have heq : base + k + (pc - k) = base + pc := by omega
      rwa [heq] at hsub

def checkProgramAt (p : Program) (opOk : Nat → Nat → Instr → Bool)
    (narOk : Nat → Nat → Nat → Bool) : Bool :=
  p.sceneList.all fun sc => checkCodeAt 0 (opOk sc.id) (narOk sc.id) sc.stream

theorem checkProgramAt_sound {p : Program} {opOk : Nat → Nat → Instr → Bool}
    {narOk : Nat → Nat → Nat → Bool} {c : Cursor} {ins : Instr}
    (passed : checkProgramAt p opOk narOk = true)
    (nar : ∀ sc b n q, narOk sc b n = true → b ≤ q → q < b + n →
      ∀ line serial, opOk sc q ⟨line, .nar (some serial)⟩ = true)
    (fetched : p.fetch c = some ins) :
    opOk c.scene c.pc ins = true := by
  unfold Program.fetch at fetched
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at fetched
  | some sc =>
    have hmem := List.mem_of_find?_eq_some hs
    have hbeq := List.find?_some hs
    have hid : sc.id = c.scene := eq_of_beq hbeq
    have hsc := List.all_eq_true.mp passed sc hmem
    have hres := checkCodeAt_sound hsc (nar sc.id) (by simpa [hs] using fetched)
    simpa [hid] using hres

theorem reachableTrans {p : Program} {a b c : State}
    (hab : Reachable p a b) (hbc : Reachable p b c) : Reachable p a c := by
  induction hab with
  | refl => exact hbc
  | cons one _ ih => exact .cons one (ih hbc)

theorem reachableIndFrom {p : Program} {init s : State} {P : State → Prop}
    (reach : Reachable p init s)
    (initOk : P init)
    (step : ∀ {a b}, Reachable p init a → Step p a b → P a → P b) : P s := by
  suffices ∀ {a b}, Reachable p a b → Reachable p init a → P a → P b from
    this reach (.refl init) initOk
  intro a b rab
  induction rab with
  | refl => intro _ ha; exact ha
  | cons one _ ih => intro hra ha; exact ih (reachableTrans hra (.cons one (.refl _))) (step hra one ha)

theorem list_all_split {α : Type} {l : List α} {p : α → Bool} (n : Nat)
    (h1 : (l.take n).all p = true) (h2 : (l.drop n).all p = true) : l.all p = true := by
  rw [← List.take_append_drop n l, List.all_append, h1, h2]
  rfl

/-! ## Layer 1: Strict monotonicity and binary bounds of all 43 progress flags -/

/-- All 43 persistent global progress flags that are strictly monotone:
6 route/ending clear flags, 14 Light Orb flags, the Fuko wish spend flag (`G[32]`),
and all 22 Steam achievement flags (`G[101..122]`). -/
def monotoneFlags : List Nat :=
  [1, 2, 6, 13, 43, 45,
   3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 30, 31, 33,
   32,
   101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
   112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122]

def isMonotoneSlot (r : Slot) : Bool :=
  match r with
  | ⟨.g, i⟩ => (1 ≤ i && i ≤ 15) || (30 ≤ i && i ≤ 33) || i == 43 || i == 45 || (101 ≤ i && i ≤ 122)
  | _ => false

def opMonotone (op : Op) : Bool :=
  match op with
  | .set r e => !isMonotoneSlot r || e == .lit 1
  | .menu r _ | .dialog r | .nameCheck r .. => !isMonotoneSlot r
  | _ => true

def checkMonotone (p : Program) : Bool :=
  !isMonotoneSlot p.mode && p.checkExplicit (fun i => opMonotone i.op)

private theorem titleUpdate_read_ne {p : Program} {regs : Store} {r : Slot} (hne : r ≠ p.mode) :
    (titleUpdate p regs).read r = regs.read r := by
  unfold titleUpdate
  suffices ∀ (rules : List Promotion) (s : Store),
      (rules.foldl (fun s rule => if rule.guard.eval s != 0 then s.write p.mode rule.mode else s) s).read r =
        s.read r by
    simpa [Array.foldl_toList] using this p.promotions.toList regs
  intro rules
  induction rules with
  | nil => intro s; rfl
  | cons rule rest ih =>
    intro s
    simp only [List.foldl_cons]
    rw [ih]
    split
    · simp [Store.read_write, hne]
    · rfl

private theorem title_read_monotone {p : Program} {s : State} {r : Slot}
    (hmode : isMonotoneSlot p.mode = false) (hr : isMonotoneSlot r = true) :
    (title p s).regs.read r = s.regs.read r := by
  have hne : r ≠ p.mode := by intro h; subst h; rw [hr] at hmode; contradiction
  simp only [title, titleUpdate_read_ne hne]
  cases r with
  | mk bank idx =>
    cases bank <;> try simp [isMonotoneSlot] at hr
    exact Store.read_persistent s.regs idx

private theorem monotone_step_preserve {p : Program} {s t : State} {r : Slot}
    (hok : checkMonotone p = true) (hr : isMonotoneSlot r = true)
    (step : Step p s t) :
    t.regs.read r = s.regs.read r ∨ t.regs.read r = 1 := by
  simp only [checkMonotone, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨hmode, hexpl⟩ := hok
  obtain ⟨a, ha⟩ := step
  cases cur : s.cursor with
  | none =>
    simp only [transition, cur, enterTitle, Option.bind_eq_bind] at ha
    cases a <;> try contradiction
    rename_i i
    cases he : p.entries[i]? with
    | none => simp [he] at ha
    | some e =>
      simp only [he, Option.bind, guard, Option.pure_def] at ha
      by_cases hg : (e.guard.eval s.regs != 0) = true
      · simp only [hg, ↓reduceIte] at ha
        cases ha
        cases r with
        | mk bank idx =>
          cases bank <;> try simp [isMonotoneSlot] at hr
          exact Or.inl (Store.read_persistent s.regs idx)
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, failure] at ha
        contradiction
  | some c =>
    cases hf : p.fetch c with
    | none => simp [transition, cur, hf] at ha
    | some ins =>
      have hop : opMonotone ins.op = true :=
        Program.checkExplicit_sound hexpl (fun _ _ => rfl) hf
      have hexec : execute p s c ins.op a = some t := by
        simpa [transition, cur, hf] using ha
      refine execute_cases (motive := fun op _ u => opMonotone op = true → u.regs.read r = s.regs.read r ∨ u.regs.read r = 1)
        hexec
        (set := fun dst e hm => by
          by_cases heq : r = dst
          · subst heq
            simp only [opMonotone, hr, Bool.not_true, Bool.false_or, beq_iff_eq] at hm
            subst hm
            exact Or.inr (by simp [Store.read_write, Expr.eval])
          · exact Or.inl (by simp [Store.read_write, heq]))
        (test := fun _ _ _ => by split <;> exact Or.inl rfl)
        (go := fun _ _ => Or.inl rfl)
        (jump := fun _ _ _ => Or.inl rfl)
        (call := fun _ _ _ => Or.inl rfl)
        (ret := fun _ => by
          cases s.stack
          · exact Or.inl (title_read_monotone hmode hr)
          · exact Or.inl rfl)
        (returnmenu := fun _ => Or.inl (title_read_monotone hmode hr))
        (narInterrupt := fun _ _ _ => Or.inl (title_read_monotone hmode hr))
        (menuInterrupt := fun _ _ _ _ => Or.inl (title_read_monotone hmode hr))
        (menuChoose := fun dst _ _ _ hm => by
          have hne : r ≠ dst := by intro h; subst h; simp [opMonotone, hr] at hm
          exact Or.inl (by simp [Store.read_write, hne]))
        (syscom := fun _ _ => Or.inl rfl)
        (narAdvance := fun _ _ => Or.inl rfl)
        (event := fun _ _ => Or.inl rfl)
        (dialog := fun dst _ hm => by
          have hne : r ≠ dst := by intro h; subst h; simp [opMonotone, hr] at hm
          exact Or.inl (by simp [Store.read_write, hne]))
        (nameCheck := fun dst _ _ _ _ hm => by
          have hne : r ≠ dst := by intro h; subst h; simp [opMonotone, hr] at hm
          exact Or.inl (by simp [Store.read_write, hne]))
        hop

theorem checkMonotone_sound {p : Program} (hok : checkMonotone p = true) :
    (∀ {s t : State}, Reachable p s t → ∀ r, isMonotoneSlot r = true →
      s.regs.read r = 1 → t.regs.read r = 1) ∧
    (∀ (names : NameMode) {s : State}, Reachable p {names} s → ∀ r, isMonotoneSlot r = true →
      s.regs.read r = 0 ∨ s.regs.read r = 1) := by
  constructor
  · intro s t reach r hr h1
    exact reach.invariant (P := fun st => st.regs.read r = 1) (fun _ _ step prev => by
      rcases monotone_step_preserve hok hr step with heq | heq1
      · rwa [heq]
      · exact heq1) h1
  · intro names s reach r hr
    exact reach.invariant (P := fun st => st.regs.read r = 0 ∨ st.regs.read r = 1) (fun _ _ step prev => by
      rcases monotone_step_preserve hok hr step with heq | heq1
      · rwa [heq]
      · exact Or.inr heq1) (Or.inl rfl)

private theorem monotoneChunk0 :
    (Generated.program.sceneList.take 53).all (fun sc => sc.stream.checkExplicit (fun i => opMonotone i.op)) = true := by
  decide +kernel

private theorem monotoneChunk1 :
    ((Generated.program.sceneList.drop 53).take 53).all (fun sc => sc.stream.checkExplicit (fun i => opMonotone i.op)) = true := by
  decide +kernel

private theorem monotoneChunk2 :
    ((Generated.program.sceneList.drop 106).take 53).all (fun sc => sc.stream.checkExplicit (fun i => opMonotone i.op)) = true := by
  decide +kernel

private theorem monotoneChunk3 :
    (Generated.program.sceneList.drop 159).all (fun sc => sc.stream.checkExplicit (fun i => opMonotone i.op)) = true := by
  decide +kernel

theorem generated_checkMonotone : checkMonotone Generated.program = true := by
  unfold checkMonotone Program.checkExplicit
  have hmode : (!isMonotoneSlot Generated.program.mode) = true := by decide
  rw [hmode, Bool.true_and]
  refine list_all_split 53 monotoneChunk0 (list_all_split 53 monotoneChunk1 ?_)
  rw [List.drop_drop]
  refine list_all_split 53 monotoneChunk2 ?_
  rw [List.drop_drop]
  exact monotoneChunk3

/-- Every clear, Light Orb, spend, and Steam achievement flag is strictly monotone
across all executions of CLANNAD Steam build 6751983. -/
theorem progress_monotone {s t : State} (reach : Reachable Generated.program s t)
    {r : Slot} (hr : isMonotoneSlot r = true) (h1 : s.regs.read r = 1) :
    t.regs.read r = 1 :=
  (checkMonotone_sound generated_checkMonotone).1 reach r hr h1

/-- Every clear, Light Orb, spend, and Steam achievement flag stays binary (`0` or `1`)
across all reachable states from any name mode. -/
theorem progress_binary {names : NameMode} {s : State} (reach : Reachable Generated.program {names} s)
    {r : Slot} (hr : isMonotoneSlot r = true) :
    s.regs.read r = 0 ∨ s.regs.read r = 1 :=
  (checkMonotone_sound generated_checkMonotone).2 names reach r hr

/-! ## Generic `flagSum` helpers (shared by Achievements and Light Orbs) -/

def flagSum : List Nat → Store → Int
  | [], _ => 0
  | f :: fs, r => r.read ⟨.g, f⟩ + flagSum fs r

theorem flagSum_nil (fs : List Nat) : flagSum fs [] = 0 := by
  induction fs with
  | nil => rfl
  | cons _ _ ih => simp [flagSum, Store.read, ih]

theorem flagSum_persistent (fs : List Nat) (r : Store) :
    flagSum fs (r.filter (·.1.bank == .g)) = flagSum fs r := by
  induction fs with
  | nil => rfl
  | cons f _ ih => simp [flagSum, Store.read_persistent, ih]

theorem flagSum_write_of_not_mem {fs : List Nat} {r : Store} {slot : Slot} {v : Int}
    (hnot : ∀ f ∈ fs, slot ≠ ⟨.g, f⟩) :
    flagSum fs (r.write slot v) = flagSum fs r := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hne : (⟨.g, f⟩ : Slot) ≠ slot := Ne.symm (hnot f (List.mem_cons_self _ _))
    simp only [flagSum, Store.read_write, hne, ↓reduceIte]
    rw [ih (fun g hg => hnot g (List.mem_cons_of_mem _ hg))]

theorem flagSum_write_mem {fs : List Nat} {r : Store} {f : Nat} {v : Int}
    (hnodup : fs.Nodup) (hmem : f ∈ fs) :
    flagSum fs (r.write ⟨.g, f⟩ v) = flagSum fs r - r.read ⟨.g, f⟩ + v := by
  induction fs with
  | nil => cases hmem
  | cons g rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hrest⟩ := hnodup
    rcases List.mem_cons.mp hmem with rfl | htail
    · simp only [flagSum, Store.read_write, ↓reduceIte]
      have hsub : flagSum rest (r.write ⟨.g, f⟩ v) = flagSum rest r :=
        flagSum_write_of_not_mem fun k hk heq => hnotmem (by cases heq; exact hk)
      rw [hsub]
      omega
    · have hne : (⟨.g, g⟩ : Slot) ≠ ⟨.g, f⟩ := by
        intro heq; cases heq; exact hnotmem htail
      simp only [flagSum, Store.read_write, hne, ↓reduceIte]
      rw [ih hrest htail]
      omega

theorem flagSum_bounds {fs : List Nat} {r : Store}
    (hbin : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1) :
    0 ≤ flagSum fs r ∧ flagSum fs r ≤ Int.ofNat fs.length := by
  induction fs with
  | nil => simp [flagSum]
  | cons f rest ih =>
    have hf := hbin f (List.mem_cons_self _ _)
    have hrest := ih (fun g hg => hbin g (List.mem_cons_of_mem _ hg))
    simp only [flagSum, List.length_cons]
    have hsucc : Int.ofNat (rest.length + 1) = Int.ofNat rest.length + 1 := rfl
    omega

theorem flagSum_titleUpdate {p : Program} {fs : List Nat} {regs : Store}
    (hmode : ∀ f ∈ fs, p.mode ≠ ⟨.g, f⟩) :
    flagSum fs (titleUpdate p regs) = flagSum fs regs := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    have hne : (⟨.g, f⟩ : Slot) ≠ p.mode := Ne.symm (hmode f (List.mem_cons_self _ _))
    simp only [flagSum, titleUpdate_read_ne hne]
    rw [ih (fun g hg => hmode g (List.mem_cons_of_mem _ hg))]

/-! ## Layer 2: Universal Steam Achievement Counter & Platinum Conservation -/

structure AchBlock where
  scene : Nat
  testPc : Nat
  flag : Nat
  deriving DecidableEq, Repr

/-- The 21 non-platinum Steam achievements tracked by counter `G[123]`. -/
def ach21Flags : List Nat :=
  [101, 103, 104, 105, 106, 107, 108, 109, 110, 111,
   112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122]

/-- All 21 guarded Steam achievement blocks in CLANNAD Steam build 6751983. -/
def achBlocks : List AchBlock := [
  ⟨422, 360, 121⟩, ⟨555, 135, 120⟩, ⟨666, 208, 122⟩, ⟨1430, 545, 117⟩,
  ⟨1518, 462, 104⟩, ⟨2514, 1184, 107⟩, ⟨3505, 600, 113⟩, ⟨3514, 1793, 106⟩,
  ⟨4800, 93, 105⟩, ⟨5430, 2671, 108⟩, ⟨6514, 341, 103⟩, ⟨6803, 207, 116⟩,
  ⟨6900, 27, 101⟩, ⟨7300, 281, 112⟩, ⟨7400, 5701, 110⟩, ⟨7500, 2870, 109⟩,
  ⟨7600, 3359, 111⟩, ⟨9071, 86, 118⟩, ⟨9079, 1, 114⟩, ⟨9079, 7, 115⟩,
  ⟨9999, 56, 119⟩
]

def isAchInterior (sc pc : Nat) : Bool :=
  achBlocks.any fun b => b.scene == sc && b.testPc + 1 ≤ pc && pc ≤ b.testPc + 4

def isAchPending (c : Option Cursor) : Bool :=
  match c with
  | some ⟨sc, pc⟩ => achBlocks.any fun b => b.scene == sc && pc == b.testPc + 2
  | none => false

def isPlatPending (c : Option Cursor) : Bool :=
  match c with
  | some ⟨sc, pc⟩ => achBlocks.any fun b => b.scene == sc && (pc == b.testPc + 3 || pc == b.testPc + 4)
  | none => false

def isAchSlot (r : Slot) : Bool :=
  match r with
  | ⟨.g, i⟩ => 101 ≤ i && i ≤ 123
  | _ => false

def isAchScene (sc : Nat) : Bool :=
  match sc with
  | 422 | 555 | 666 | 1430 | 1518 | 2514 | 3505 | 3514 | 4800 | 5430
  | 6514 | 6803 | 6900 | 7300 | 7400 | 7500 | 7600 | 9071 | 9079 | 9999 => true
  | _ => false

def achBlockAtFast (sc pc : Nat) : Option AchBlock :=
  match sc with
  | 422  => if 360 ≤ pc && pc ≤ 364 then some ⟨422, 360, 121⟩ else none
  | 555  => if 135 ≤ pc && pc ≤ 139 then some ⟨555, 135, 120⟩ else none
  | 666  => if 208 ≤ pc && pc ≤ 212 then some ⟨666, 208, 122⟩ else none
  | 1430 => if 545 ≤ pc && pc ≤ 549 then some ⟨1430, 545, 117⟩ else none
  | 1518 => if 462 ≤ pc && pc ≤ 466 then some ⟨1518, 462, 104⟩ else none
  | 2514 => if 1184 ≤ pc && pc ≤ 1188 then some ⟨2514, 1184, 107⟩ else none
  | 3505 => if 600 ≤ pc && pc ≤ 604 then some ⟨3505, 600, 113⟩ else none
  | 3514 => if 1793 ≤ pc && pc ≤ 1797 then some ⟨3514, 1793, 106⟩ else none
  | 4800 => if 93 ≤ pc && pc ≤ 97 then some ⟨4800, 93, 105⟩ else none
  | 5430 => if 2671 ≤ pc && pc ≤ 2675 then some ⟨5430, 2671, 108⟩ else none
  | 6514 => if 341 ≤ pc && pc ≤ 345 then some ⟨6514, 341, 103⟩ else none
  | 6803 => if 207 ≤ pc && pc ≤ 211 then some ⟨6803, 207, 116⟩ else none
  | 6900 => if 27 ≤ pc && pc ≤ 31 then some ⟨6900, 27, 101⟩ else none
  | 7300 => if 281 ≤ pc && pc ≤ 285 then some ⟨7300, 281, 112⟩ else none
  | 7400 => if 5701 ≤ pc && pc ≤ 5705 then some ⟨7400, 5701, 110⟩ else none
  | 7500 => if 2870 ≤ pc && pc ≤ 2874 then some ⟨7500, 2870, 109⟩ else none
  | 7600 => if 3359 ≤ pc && pc ≤ 3363 then some ⟨7600, 3359, 111⟩ else none
  | 9071 => if 86 ≤ pc && pc ≤ 90 then some ⟨9071, 86, 118⟩ else none
  | 9079 =>
    if 1 ≤ pc && pc ≤ 5 then some ⟨9079, 1, 114⟩
    else if 7 ≤ pc && pc ≤ 11 then some ⟨9079, 7, 115⟩
    else none
  | 9999 => if 56 ≤ pc && pc ≤ 60 then some ⟨9999, 56, 119⟩ else none
  | _ => none

def isAchInteriorFast (sc pc : Nat) : Bool :=
  match sc with
  | 422  => 361 ≤ pc && pc ≤ 364
  | 555  => 136 ≤ pc && pc ≤ 139
  | 666  => 209 ≤ pc && pc ≤ 212
  | 1430 => 546 ≤ pc && pc ≤ 549
  | 1518 => 463 ≤ pc && pc ≤ 466
  | 2514 => 1185 ≤ pc && pc ≤ 1188
  | 3505 => 601 ≤ pc && pc ≤ 604
  | 3514 => 1794 ≤ pc && pc ≤ 1797
  | 4800 => 94 ≤ pc && pc ≤ 97
  | 5430 => 2672 ≤ pc && pc ≤ 2675
  | 6514 => 342 ≤ pc && pc ≤ 345
  | 6803 => 208 ≤ pc && pc ≤ 211
  | 6900 => 28 ≤ pc && pc ≤ 31
  | 7300 => 282 ≤ pc && pc ≤ 285
  | 7400 => 5702 ≤ pc && pc ≤ 5705
  | 7500 => 2871 ≤ pc && pc ≤ 2874
  | 7600 => 3360 ≤ pc && pc ≤ 3363
  | 9071 => 87 ≤ pc && pc ≤ 90
  | 9079 => (2 ≤ pc && pc ≤ 5) || (8 ≤ pc && pc ≤ 11)
  | 9999 => 57 ≤ pc && pc ≤ 60
  | _ => false

def achOpNonAch (op : Op) : Bool :=
  match op with
  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => !isAchSlot r
  | .jump tid tpc | .call tid tpc => !isAchInteriorFast tid tpc
  | _ => true

def achNoWrite (op : Op) : Bool :=
  match op with
  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => !isAchSlot r
  | _ => true

def achTargetsOk (sc pc : Nat) (op : Op) : Bool :=
  match op with
  | .go dst => !isAchInteriorFast sc dst
  | .test _ dst => !isAchInteriorFast sc (pc + 1) && !isAchInteriorFast sc dst
  | .jump tid tpc => !isAchInteriorFast tid tpc
  | .call tid tpc => !isAchInteriorFast tid tpc && !isAchInteriorFast sc (pc + 1)
  | .ret | .returnmenu => true
  | _ => !isAchInteriorFast sc (pc + 1)

def achOpOk (sc pc : Nat) (op : Op) : Bool :=
  match achBlockAtFast sc pc with
  | some b =>
    if pc == b.testPc then
      op == .test (.bin .eq (.read ⟨.g, b.flag⟩) (.lit 0)) (b.testPc + 3)
    else if pc == b.testPc + 1 then
      op == .set ⟨.g, b.flag⟩ (.lit 1)
    else if pc == b.testPc + 2 then
      op == .set ⟨.g, 123⟩ (.bin .add (.read ⟨.g, 123⟩) (.lit 1))
    else if pc == b.testPc + 3 then
      op == .test (.bin .eq (.read ⟨.g, 123⟩) (.lit 21)) (b.testPc + 5)
    else
      op == .set ⟨.g, 102⟩ (.lit 1)
  | none => achNoWrite op && achTargetsOk sc pc op

def achNarOk (sc base n : Nat) : Bool :=
  if !isAchScene sc then true
  else
    !(achBlocks.any fun b => b.scene == sc && base < b.testPc + 5 && b.testPc < base + n) &&
    !isAchInteriorFast sc (base + n)

def checkSceneAch (sc : Scene) : Bool :=
  if isAchScene sc.id then
    checkCodeAt 0 (fun pc i => achOpOk sc.id pc i.op) (achNarOk sc.id) sc.stream
  else
    sc.stream.checkExplicit (fun i => achOpNonAch i.op)

def checkAchievements (p : Program) : Bool :=
  checkMonotone p &&
  !isAchSlot p.mode &&
  p.entries.all (fun e => !isAchInteriorFast e.scene 0) &&
  p.sceneList.all checkSceneAch

private theorem ach21Flags_nodup : ach21Flags.Nodup := by decide

private theorem ach21Flags_subset_monotone :
    ∀ f ∈ ach21Flags, isMonotoneSlot ⟨.g, f⟩ = true := by decide

private theorem achBlocks_flags_mem :
    ∀ b ∈ achBlocks, b.flag ∈ ach21Flags := by decide

private theorem achBlocks_disjoint :
    ∀ b₁ ∈ achBlocks, ∀ b₂ ∈ achBlocks, b₁ ≠ b₂ →
      b₁.scene ≠ b₂.scene ∨ b₁.testPc + 5 < b₂.testPc ∨ b₂.testPc + 5 < b₁.testPc := by
  decide

private theorem achBlocks_not_interior_exit :
    ∀ b ∈ achBlocks, isAchInterior b.scene (b.testPc + 5) = false := by decide

private theorem achBlocks_not_pending_at_start :
    ∀ b ∈ achBlocks, isAchPending (some ⟨b.scene, b.testPc⟩) = false ∧
      isPlatPending (some ⟨b.scene, b.testPc⟩) = false := by decide

private theorem achBlocks_not_pending_at_set :
    ∀ b ∈ achBlocks, isAchPending (some ⟨b.scene, b.testPc + 1⟩) = false ∧
      isPlatPending (some ⟨b.scene, b.testPc + 1⟩) = false := by decide

private theorem achBlocks_pending_at_inc :
    ∀ b ∈ achBlocks, isAchPending (some ⟨b.scene, b.testPc + 2⟩) = true ∧
      isPlatPending (some ⟨b.scene, b.testPc + 2⟩) = false := by decide

private theorem achBlocks_pending_at_test21 :
    ∀ b ∈ achBlocks, isAchPending (some ⟨b.scene, b.testPc + 3⟩) = false ∧
      isPlatPending (some ⟨b.scene, b.testPc + 3⟩) = true := by decide

private theorem achBlocks_pending_at_plat :
    ∀ b ∈ achBlocks, isAchPending (some ⟨b.scene, b.testPc + 4⟩) = false ∧
      isPlatPending (some ⟨b.scene, b.testPc + 4⟩) = true := by decide

private theorem achBlocks_not_pending_at_exit :
    ∀ b ∈ achBlocks, isAchPending (some ⟨b.scene, b.testPc + 5⟩) = false ∧
      isPlatPending (some ⟨b.scene, b.testPc + 5⟩) = false := by decide

private theorem not_interior_implies_not_pending {sc pc : Nat} (h : isAchInterior sc pc = false) :
    isAchPending (some ⟨sc, pc⟩) = false ∧ isPlatPending (some ⟨sc, pc⟩) = false ∧
    (∀ b ∈ achBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 1⟩) ∧
    (∀ b ∈ achBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 4⟩) := by
  simp only [isAchInterior, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    not_and] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [isAchPending, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    intro b hb hsc hpc
    exact h b hb ⟨hsc, by omega⟩ (by omega)
  · simp only [isPlatPending, List.any_eq_false, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_and]
    intro b hb hsc hpc
    exact h b hb ⟨hsc, by omega⟩ (by omega)
  · intro b hb heq
    cases heq
    exact h b hb ⟨rfl, by omega⟩ (by omega)
  · intro b hb heq
    cases heq
    exact h b hb ⟨rfl, by omega⟩ (by omega)

private theorem isAchInteriorFast_eq (sc pc : Nat) :
    isAchInteriorFast sc pc = isAchInterior sc pc := by
  unfold isAchInteriorFast isAchInterior achBlocks
  split <;> simp_all <;> try omega

private theorem achBlockAtFast_some {sc pc : Nat} {b : AchBlock}
    (h : achBlockAtFast sc pc = some b) :
    b ∈ achBlocks ∧ b.scene = sc ∧ b.testPc ≤ pc ∧ pc ≤ b.testPc + 4 := by
  unfold achBlockAtFast at h
  split at h
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · split at h
      · cases h; simp_all [achBlocks]
      · contradiction
  · split at h
    · cases h; simp_all [achBlocks]
    · contradiction
  · contradiction

private theorem achBlockAtFast_none_not_interior {sc pc : Nat} (h : achBlockAtFast sc pc = none) :
    isAchInterior sc pc = false := by
  rw [← isAchInteriorFast_eq]
  unfold achBlockAtFast at h
  unfold isAchInteriorFast
  split at h
  all_goals
    first
    | rfl
    | (split at h
       · contradiction
       · first
         | (simp_all; omega)
         | (split at h
            · contradiction
            · simp_all; omega))

private theorem achBlockAtFast_none_of_disj {sc pc : Nat}
    (h : ∀ b ∈ achBlocks, b.scene = sc → ¬(b.testPc ≤ pc ∧ pc ≤ b.testPc + 4)) :
    achBlockAtFast sc pc = none := by
  cases hres : achBlockAtFast sc pc with
  | none => rfl
  | some b =>
    obtain ⟨hb, hsc, hlo, hhi⟩ := achBlockAtFast_some hres
    exact False.elim (h b hb hsc ⟨hlo, hhi⟩)

private theorem not_isAchScene_bounds {sc : Nat} (h : isAchScene sc = false) :
    ∀ pc, achBlockAtFast sc pc = none ∧ isAchInteriorFast sc pc = false := by
  intro pc
  unfold isAchScene at h
  split at h <;> try contradiction
  unfold achBlockAtFast isAchInteriorFast
  split <;> try contradiction
  exact ⟨rfl, rfl⟩

private theorem achOpNonAch_implies_achOpOk {sc pc : Nat} {op : Op}
    (hns : isAchScene sc = false) (hok : achOpNonAch op = true) :
    achOpOk sc pc op = true := by
  have h0 := not_isAchScene_bounds hns pc
  have h1 := not_isAchScene_bounds hns (pc + 1)
  simp only [achOpOk, h0.1, achNoWrite, achTargetsOk, h1.2, Bool.not_false]
  cases op <;> simp only [achOpNonAch] at hok <;>
    simp [hok, (not_isAchScene_bounds hns _).2]

private theorem achNarOk_implies_opOk (sc b n q : Nat) (hnar : achNarOk sc b n = true)
    (hlo : b ≤ q) (hhi : q < b + n) (line serial : Nat) :
    achOpOk sc q (Instr.mk line (.nar (some serial))).op = true := by
  by_cases hsc : isAchScene sc = true
  · simp only [achNarOk, hsc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, beq_iff_eq, not_and] at hnar
    obtain ⟨hdisj, hnextEnd⟩ := hnar
    have hnone : achBlockAtFast sc q = none :=
      achBlockAtFast_none_of_disj fun blk hblk hscene ⟨hqlo, hqhi⟩ =>
        hdisj blk hblk ⟨hscene, by omega⟩ (by omega)
    have hnext : isAchInterior sc (q + 1) = false := by
      by_cases hlast : q + 1 = b + n
      · rw [hlast, ← isAchInteriorFast_eq]; exact hnextEnd
      · simp only [isAchInterior, List.any_eq_false, Bool.and_eq_true, beq_iff_eq,
          decide_eq_true_eq, not_and]
        intro blk hblk ⟨hscene, hlo'⟩ hhi'
        exact hdisj blk hblk ⟨hscene, by omega⟩ (by omega)
    simp [achOpOk, achNoWrite, achTargetsOk, isAchInteriorFast_eq, hnone, hnext]
  · simp only [Bool.not_eq_true] at hsc
    exact achOpNonAch_implies_achOpOk (op := .nar (some serial)) hsc rfl

private theorem checkSceneAch_sound {p : Program} {c : Cursor} {ins : Instr}
    (passed : p.sceneList.all checkSceneAch = true)
    (fetched : p.fetch c = some ins) :
    achOpOk c.scene c.pc ins.op = true := by
  unfold Program.fetch at fetched
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at fetched
  | some sc =>
    have hmem := List.mem_of_find?_eq_some hs
    have hbeq := List.find?_some hs
    have hid : sc.id = c.scene := eq_of_beq hbeq
    have hsc := List.all_eq_true.mp passed sc hmem
    unfold checkSceneAch at hsc
    split at hsc
    · have hres := checkCodeAt_sound hsc (achNarOk_implies_opOk sc.id) (by simpa [hs] using fetched)
      simpa [hid] using hres
    · rename_i hns
      simp only [Bool.not_eq_true] at hns
      have hres := Code.checkExplicit_sound hsc (fun _ _ => rfl) (by simpa [hs] using fetched)
      rw [← hid]
      exact achOpNonAch_implies_achOpOk hns hres

/-- Inductive invariant for Steam achievement counter `G[123]` and platinum flag `G[102]`. -/
structure AchInv (s : State) : Prop where
  nonneg : 0 ≤ s.regs.read ⟨.g, 123⟩
  eq : s.regs.read ⟨.g, 123⟩ + (if isAchPending s.cursor then 1 else 0) = flagSum ach21Flags s.regs
  atSet : ∀ b ∈ achBlocks, s.cursor = some ⟨b.scene, b.testPc + 1⟩ → s.regs.read ⟨.g, b.flag⟩ = 0
  atPlat : ∀ b ∈ achBlocks, s.cursor = some ⟨b.scene, b.testPc + 4⟩ → s.regs.read ⟨.g, 123⟩ = 21
  platImp : s.regs.read ⟨.g, 102⟩ = 1 → s.regs.read ⟨.g, 123⟩ = 21
  platComplete : isAchPending s.cursor = false → isPlatPending s.cursor = false →
    s.regs.read ⟨.g, 123⟩ = 21 → s.regs.read ⟨.g, 102⟩ = 1
  stackOut : ∀ c ∈ s.stack, isAchInterior c.scene c.pc = false

private theorem achInv_title {p : Program} {s : State}
    (hmode : isAchSlot p.mode = false)
    (hpend : isAchPending s.cursor = false) (hplat : isPlatPending s.cursor = false)
    (h : AchInv s) : AchInv (title p s) := by
  have hne123 : (⟨.g, 123⟩ : Slot) ≠ p.mode := by
    intro heq; rw [← heq] at hmode; simp [isAchSlot] at hmode
  have hne102 : (⟨.g, 102⟩ : Slot) ≠ p.mode := by
    intro heq; rw [← heq] at hmode; simp [isAchSlot] at hmode
  have hne21 : ∀ f ∈ ach21Flags, p.mode ≠ ⟨.g, f⟩ := by
    intro f hf heq; rw [heq] at hmode
    have h21 : ∀ x ∈ ach21Flags, 101 ≤ x ∧ x ≤ 123 := by decide
    have hr := h21 f hf
    simp [isAchSlot, hr.1, hr.2] at hmode
  have h123 : (title p s).regs.read ⟨.g, 123⟩ = s.regs.read ⟨.g, 123⟩ := by
    simp [title, titleUpdate_read_ne hne123, Store.read_persistent]
  have h102 : (title p s).regs.read ⟨.g, 102⟩ = s.regs.read ⟨.g, 102⟩ := by
    simp [title, titleUpdate_read_ne hne102, Store.read_persistent]
  have hsum : flagSum ach21Flags (title p s).regs = flagSum ach21Flags s.regs := by
    simp [title, flagSum_titleUpdate hne21, flagSum_persistent]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h123]; exact h.nonneg
  · have heq := h.eq
    simp only [hpend, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
    rw [h123, hsum, ← heq]
    simp [title, isAchPending]
  · intro _ _ hcur; cases hcur
  · intro _ _ hcur; cases hcur
  · intro h1; rw [h123]; exact h.platImp (by rwa [← h102])
  · intro _ _ h21; rw [h102]; exact h.platComplete hpend hplat (by rwa [← h123])
  · intro _ hc; cases hc

private theorem achInv_unchanged_cursor {s : State} {cur : Cursor} {stk : List Cursor}
    {regs : Store} {sys : Bool}
    (hcurOut : isAchInterior cur.scene cur.pc = false)
    (hprevOut : isAchPending s.cursor = false ∧ isPlatPending s.cursor = false)
    (h123 : regs.read ⟨.g, 123⟩ = s.regs.read ⟨.g, 123⟩)
    (h102 : regs.read ⟨.g, 102⟩ = s.regs.read ⟨.g, 102⟩)
    (hsum : flagSum ach21Flags regs = flagSum ach21Flags s.regs)
    (hstk : ∀ c ∈ stk, isAchInterior c.scene c.pc = false)
    (h : AchInv s) :
    AchInv { s with cursor := some cur, stack := stk, regs := regs, syscomEnabled := sys } := by
  obtain ⟨hp1, hp2, hne1, hne4⟩ := not_interior_implies_not_pending hcurOut
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hstk⟩
  · rw [h123]; exact h.nonneg
  · have heq := h.eq
    simp only [hprevOut.1, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
    simp only [hp1, Bool.false_eq_true, ↓reduceIte, Int.add_zero, h123, hsum, heq]
  · intro b hb hc; cases hc; exact False.elim (hne1 b hb rfl)
  · intro b hb hc; cases hc; exact False.elim (hne4 b hb rfl)
  · intro h1; rw [h123]; exact h.platImp (by rwa [← h102])
  · intro _ _ h21; rw [h102]; exact h.platComplete hprevOut.1 hprevOut.2 (by rwa [← h123])

private theorem achBlock_unique {b b' : AchBlock} {k : Nat}
    (hb : b ∈ achBlocks) (hb' : b' ∈ achBlocks) (hk : k ≤ 4)
    (hcur : (⟨b.scene, b.testPc + k⟩ : Cursor) = ⟨b'.scene, b'.testPc + 1⟩ ∨
            (⟨b.scene, b.testPc + k⟩ : Cursor) = ⟨b'.scene, b'.testPc + 4⟩) :
    b = b' :=
  Decidable.byContradiction fun hne => by
    have hd := achBlocks_disjoint b hb b' hb' hne
    rcases hcur with heq | heq <;>
      · simp only [Cursor.mk.injEq] at heq
        omega

private theorem ach_step {p : Program} {names : NameMode} {s t : State}
    (hok : checkAchievements p = true)
    (hreach : Reachable p {names} s)
    (step : Step p s t) (h : AchInv s) : AchInv t := by
  simp only [checkAchievements, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨hmono, hmode⟩, hentries⟩, hprog⟩ := hok
  have hbin : ∀ f ∈ ach21Flags, s.regs.read ⟨.g, f⟩ = 0 ∨ s.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => (checkMonotone_sound hmono).2 names hreach ⟨.g, f⟩ (ach21Flags_subset_monotone f hf)
  have hsumBounds := flagSum_bounds hbin
  have hlen21 : Int.ofNat ach21Flags.length = 21 := rfl
  rw [hlen21] at hsumBounds
  obtain ⟨a, ha⟩ := step
  cases cur : s.cursor with
  | none =>
    simp only [transition, cur, enterTitle, Option.bind_eq_bind] at ha
    cases a <;> try contradiction
    rename_i i
    cases he : p.entries[i]? with
    | none => simp [he] at ha
    | some e =>
      simp only [he, Option.bind, guard, Option.pure_def] at ha
      by_cases hg : (e.guard.eval s.regs != 0) = true
      · simp only [hg, ↓reduceIte] at ha
        cases ha
        have heOut : isAchInterior e.scene 0 = false := by
          have hall := Array.all_eq_true_iff_forall_mem.mp hentries e (Array.mem_of_getElem? he)
          rw [← isAchInteriorFast_eq]; simpa using hall
        exact achInv_unchanged_cursor heOut (by simp [cur, isAchPending, isPlatPending])
          (Store.read_persistent s.regs 123) (Store.read_persistent s.regs 102)
          (flagSum_persistent ach21Flags s.regs) (fun _ hc => by cases hc) h
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, failure] at ha; contradiction
  | some c =>
    cases hf : p.fetch c with
    | none => simp [transition, cur, hf] at ha
    | some ins =>
      have hop : achOpOk c.scene c.pc ins.op = true :=
        checkSceneAch_sound hprog hf
      have hexec : execute p s c ins.op a = some t := by simpa [transition, cur, hf] using ha
      rw [achOpOk] at hop
      cases hblk : achBlockAtFast c.scene c.pc with
      | none =>
        have hcOut : isAchInterior c.scene c.pc = false := achBlockAtFast_none_not_interior hblk
        have hprev := not_interior_implies_not_pending hcOut
        have hprevOut : isAchPending s.cursor = false ∧ isPlatPending s.cursor = false := by
          rw [cur]; exact ⟨hprev.1, hprev.2.1⟩
        simp only [hblk, Bool.and_eq_true] at hop
        obtain ⟨hnowr, htgt⟩ := hop
        have hwriteUnchanged : ∀ (dst : Slot) (v : Int), isAchSlot dst = false →
            (s.regs.write dst v).read ⟨.g, 123⟩ = s.regs.read ⟨.g, 123⟩ ∧
            (s.regs.write dst v).read ⟨.g, 102⟩ = s.regs.read ⟨.g, 102⟩ ∧
            flagSum ach21Flags (s.regs.write dst v) = flagSum ach21Flags s.regs := by
          intro dst v hno
          refine ⟨?_, ?_, ?_⟩
          · have hne : (⟨.g, 123⟩ : Slot) ≠ dst := by intro e; rw [← e] at hno; simp [isAchSlot] at hno
            simp [Store.read_write, hne]
          · have hne : (⟨.g, 102⟩ : Slot) ≠ dst := by intro e; rw [← e] at hno; simp [isAchSlot] at hno
            simp [Store.read_write, hne]
          · exact flagSum_write_of_not_mem fun f hf' e => by
              rw [e] at hno
              have hrange : 101 ≤ f ∧ f ≤ 123 := by
                have h21 : ∀ x ∈ ach21Flags, 101 ≤ x ∧ x ≤ 123 := by decide
                exact h21 f hf'
              simp [isAchSlot, hrange.1, hrange.2] at hno
        refine execute_cases (motive := fun op _ u =>
          achNoWrite op = true → achTargetsOk c.scene c.pc op = true → AchInv u)
          hexec
          (set := fun dst e hnw htg => by
            simp only [achNoWrite, achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at hnw htg
            obtain ⟨h1, h2, h3⟩ := hwriteUnchanged dst (e.eval s.regs) hnw
            exact achInv_unchanged_cursor htg hprevOut h1 h2 h3 h.stackOut h)
          (test := fun _ dst _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.and_eq_true, Bool.not_eq_true'] at htg
            split
            · exact achInv_unchanged_cursor htg.1 hprevOut rfl rfl rfl h.stackOut h
            · exact achInv_unchanged_cursor htg.2 hprevOut rfl rfl rfl h.stackOut h)
          (go := fun dst _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at htg
            exact achInv_unchanged_cursor htg hprevOut rfl rfl rfl h.stackOut h)
          (jump := fun tid tpc _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at htg
            exact achInv_unchanged_cursor htg hprevOut rfl rfl rfl h.stackOut h)
          (call := fun tid tpc _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.and_eq_true, Bool.not_eq_true'] at htg
            refine achInv_unchanged_cursor htg.1 hprevOut rfl rfl rfl ?_ h
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact htg.2
            · exact h.stackOut x hmem)
          (ret := fun _ _ => by
            cases hstk : s.stack with
            | nil => exact achInv_title hmode hprevOut.1 hprevOut.2 h
            | cons dest rest =>
              have hdest := h.stackOut dest (hstk ▸ List.mem_cons_self _ _)
              have hrest : ∀ x ∈ rest, isAchInterior x.scene x.pc = false :=
                fun x hx => h.stackOut x (hstk ▸ List.mem_cons_of_mem _ hx)
              exact achInv_unchanged_cursor hdest hprevOut rfl rfl rfl hrest h)
          (returnmenu := fun _ _ => achInv_title hmode hprevOut.1 hprevOut.2 h)
          (narInterrupt := fun _ _ _ _ => achInv_title hmode hprevOut.1 hprevOut.2 h)
          (menuInterrupt := fun _ _ _ _ _ => achInv_title hmode hprevOut.1 hprevOut.2 h)
          (menuChoose := fun dst _ i _ hnw htg => by
            simp only [achNoWrite, achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at hnw htg
            obtain ⟨h1, h2, h3⟩ := hwriteUnchanged dst i hnw
            exact achInv_unchanged_cursor htg hprevOut h1 h2 h3 h.stackOut h)
          (syscom := fun _ _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at htg
            exact achInv_unchanged_cursor htg hprevOut rfl rfl rfl h.stackOut h)
          (narAdvance := fun _ _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at htg
            exact achInv_unchanged_cursor htg hprevOut rfl rfl rfl h.stackOut h)
          (event := fun _ _ htg => by
            simp only [achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at htg
            exact achInv_unchanged_cursor htg hprevOut rfl rfl rfl h.stackOut h)
          (dialog := fun dst b hnw htg => by
            simp only [achNoWrite, achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at hnw htg
            obtain ⟨h1, h2, h3⟩ := hwriteUnchanged dst (truth b) hnw
            exact achInv_unchanged_cursor htg hprevOut h1 h2 h3 h.stackOut h)
          (nameCheck := fun dst _ _ b _ hnw htg => by
            simp only [achNoWrite, achTargetsOk, isAchInteriorFast_eq, Bool.not_eq_true'] at hnw htg
            obtain ⟨h1, h2, h3⟩ := hwriteUnchanged dst (truth b) hnw
            exact achInv_unchanged_cursor htg hprevOut h1 h2 h3 h.stackOut h)
          hnowr htgt
      | some b =>
        obtain ⟨hbMem, hbSc, hbLo, hbHi⟩ := achBlockAtFast_some hblk
        have hflMem : b.flag ∈ ach21Flags := achBlocks_flags_mem b hbMem
        simp only [hblk] at hop
        by_cases h0 : c.pc = b.testPc
        · -- PC = b.testPc: .test (G[b.flag] == 0) (b.testPc + 3)
          simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
          rw [hop] at hexec
          cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
          cases hexec
          have hp0 := achBlocks_not_pending_at_start b hbMem
          have hcur0 : s.cursor = some ⟨b.scene, b.testPc⟩ := by
            rw [cur]; congr 1; cases c; simp_all
          have heq := h.eq
          rw [hcur0, hp0.1] at heq
          simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
          split
          · -- True branch: G[b.flag] == 0, advance to b.testPc + 1
            rename_i htrue
            have hfl0 : s.regs.read ⟨.g, b.flag⟩ = 0 := Decidable.byContradiction fun hne => by
              simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at htrue
              have : (s.regs.read ⟨.g, b.flag⟩ == 0) = false := beq_false_of_ne hne
              simp [this] at htrue
            have hp1 := achBlocks_not_pending_at_set b hbMem
            have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 1⟩ := by
              cases c; simp_all
            refine ⟨h.nonneg, ?_, ?_, ?_, h.platImp, ?_, h.stackOut⟩
            · simp [hnext, hp1.1, heq]
            · intro b' hb' hc'
              simp only [hnext, Option.some.injEq] at hc'
              have hbe := achBlock_unique hbMem hb' (by omega) (Or.inl hc')
              subst hbe; exact hfl0
            · intro b' hb' hc'
              simp only [hnext, Option.some.injEq] at hc'
              have hbe := achBlock_unique hbMem hb' (by omega) (Or.inr hc')
              subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
            · intro _ _ h21
              exact h.platComplete (by rw [hcur0]; exact hp0.1) (by rw [hcur0]; exact hp0.2) h21
          · -- False branch: jump to b.testPc + 3 (platinum check)
            have hp3 := achBlocks_pending_at_test21 b hbMem
            have hnext : ({ c with pc := b.testPc + 3 } : Cursor) = ⟨b.scene, b.testPc + 3⟩ := by
              cases c; simp_all
            refine ⟨h.nonneg, ?_, ?_, ?_, h.platImp, ?_, h.stackOut⟩
            · simp [hnext, hp3.1, heq]
            · intro b' hb' hc'
              simp only [hnext, Option.some.injEq] at hc'
              have hbe := achBlock_unique hbMem hb' (by omega) (Or.inl hc')
              subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
            · intro b' hb' hc'
              simp only [hnext, Option.some.injEq] at hc'
              have hbe := achBlock_unique hbMem hb' (by omega) (Or.inr hc')
              subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
            · intro _ hpp
              simp [hnext, hp3.2] at hpp
        · by_cases h1 : c.pc = b.testPc + 1
          · -- PC = b.testPc + 1: .set G[b.flag] 1
            have hne0 : (c.pc == b.testPc) = false := beq_false_of_ne h0
            simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hop
            simp only [h1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
            rw [hop] at hexec
            cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
            cases hexec
            have hcur1 : s.cursor = some ⟨b.scene, b.testPc + 1⟩ := by
              rw [cur]; congr 1; cases c; simp_all
            have hfl0 : s.regs.read ⟨.g, b.flag⟩ = 0 := h.atSet b hbMem hcur1
            have hp1 := achBlocks_not_pending_at_set b hbMem
            have hp2 := achBlocks_pending_at_inc b hbMem
            have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 2⟩ := by
              cases c; simp_all
            have hne123 : (⟨.g, 123⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by
              intro e
              have hidx : 123 = b.flag := by injection e
              rw [← hidx] at hflMem
              exact absurd hflMem (by decide)
            have hne102 : (⟨.g, 102⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by
              intro e
              have hidx : 102 = b.flag := by injection e
              rw [← hidx] at hflMem
              exact absurd hflMem (by decide)
            have heq := h.eq
            rw [hcur1, hp1.1] at heq
            simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
            have hsum' : flagSum ach21Flags (s.regs.write ⟨.g, b.flag⟩ 1) = flagSum ach21Flags s.regs + 1 := by
              rw [flagSum_write_mem ach21Flags_nodup hflMem, hfl0]; omega
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.stackOut⟩
            · simp only [Expr.eval, Store.read_write, hne123, ↓reduceIte]; exact h.nonneg
            · simp only [hnext, hp2.1, ↓reduceIte, Expr.eval, Store.read_write, hne123, hsum', heq]
            · intro b' hb' hc'
              simp only [hnext, Option.some.injEq] at hc'
              have hbe := achBlock_unique hbMem hb' (by omega) (Or.inl hc')
              subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
            · intro b' hb' hc'
              simp only [hnext, Option.some.injEq] at hc'
              have hbe := achBlock_unique hbMem hb' (by omega) (Or.inr hc')
              subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
            · intro h102
              simp only [Expr.eval, Store.read_write, hne123, hne102, ↓reduceIte] at h102 ⊢
              exact h.platImp h102
            · intro hpa
              simp [hnext, hp2.1] at hpa
          · by_cases h2 : c.pc = b.testPc + 2
            · -- PC = b.testPc + 2: .set G[123] (G[123] + 1)
              have hne0 : (c.pc == b.testPc) = false := beq_false_of_ne h0
              have hne1 : (c.pc == b.testPc + 1) = false := beq_false_of_ne h1
              simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte] at hop
              simp only [h2, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
              rw [hop] at hexec
              cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
              cases hexec
              have hcur2 : s.cursor = some ⟨b.scene, b.testPc + 2⟩ := by
                rw [cur]; congr 1; cases c; simp_all
              have hp2 := achBlocks_pending_at_inc b hbMem
              have hp3 := achBlocks_pending_at_test21 b hbMem
              have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 3⟩ := by
                cases c; simp_all
              have heq := h.eq
              rw [hcur2, hp2.1] at heq
              simp only [↓reduceIte] at heq
              have hsum' : flagSum ach21Flags (s.regs.write ⟨.g, 123⟩ (s.regs.read ⟨.g, 123⟩ + 1)) =
                  flagSum ach21Flags s.regs :=
                flagSum_write_of_not_mem fun f hf' e => by cases e; exact absurd hf' (by decide)
              have hne102 : (⟨.g, 102⟩ : Slot) ≠ ⟨.g, 123⟩ := by decide
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.stackOut⟩
              · simp only [Expr.eval, Store.read_write, ↓reduceIte]; have := h.nonneg; omega
              · simp only [hnext, hp3.1, Bool.false_eq_true, ↓reduceIte, Int.add_zero, Expr.eval,
                  Store.read_write]
                rw [hsum', heq]
              · intro b' hb' hc'
                simp only [hnext, Option.some.injEq] at hc'
                have hbe := achBlock_unique hbMem hb' (by omega) (Or.inl hc')
                subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
              · intro b' hb' hc'
                simp only [hnext, Option.some.injEq] at hc'
                have hbe := achBlock_unique hbMem hb' (by omega) (Or.inr hc')
                subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
              · intro h102
                simp only [Expr.eval, Store.read_write, hne102, ↓reduceIte] at h102 ⊢
                have h21 := h.platImp h102
                omega
              · intro _ hpp
                simp [hnext, hp3.2] at hpp
            · by_cases h3 : c.pc = b.testPc + 3
              · -- PC = b.testPc + 3: .test (G[123] == 21) (b.testPc + 5)
                have hne0 : (c.pc == b.testPc) = false := beq_false_of_ne h0
                have hne1 : (c.pc == b.testPc + 1) = false := beq_false_of_ne h1
                have hne2 : (c.pc == b.testPc + 2) = false := beq_false_of_ne h2
                simp only [hne0, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hop
                simp only [h3, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
                rw [hop] at hexec
                cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec
                have hcur3 : s.cursor = some ⟨b.scene, b.testPc + 3⟩ := by
                  rw [cur]; congr 1; cases c; simp_all
                have hp3 := achBlocks_pending_at_test21 b hbMem
                have heq := h.eq
                rw [hcur3, hp3.1] at heq
                simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
                split
                · -- True: G[123] == 21, advance to b.testPc + 4
                  rename_i htrue
                  have h21 : s.regs.read ⟨.g, 123⟩ = 21 := Decidable.byContradiction fun hne => by
                    simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at htrue
                    have : (s.regs.read ⟨.g, 123⟩ == 21) = false := beq_false_of_ne hne
                    simp [this] at htrue
                  have hp4 := achBlocks_pending_at_plat b hbMem
                  have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 4⟩ := by
                    cases c; simp_all
                  refine ⟨h.nonneg, ?_, ?_, ?_, h.platImp, ?_, h.stackOut⟩
                  · simp [hnext, hp4.1, heq]
                  · intro b' hb' hc'
                    simp only [hnext, Option.some.injEq] at hc'
                    have hbe := achBlock_unique hbMem hb' (by omega) (Or.inl hc')
                    subst hbe; simp only [Cursor.mk.injEq] at hc'; omega
                  · intro b' hb' hc'
                    exact h21
                  · intro _ hpp
                    simp [hnext, hp4.2] at hpp
                · -- False: G[123] != 21, jump to b.testPc + 5
                  rename_i hfalse
                  have hne21 : s.regs.read ⟨.g, 123⟩ ≠ 21 := by
                    intro h21
                    apply hfalse
                    simp [Expr.eval, truth, h21]
                  have hp5 := achBlocks_not_pending_at_exit b hbMem
                  have hnext : ({ c with pc := b.testPc + 5 } : Cursor) = ⟨b.scene, b.testPc + 5⟩ := by
                    cases c; simp_all
                  have hnotInt5 := achBlocks_not_interior_exit b hbMem
                  obtain ⟨_, _, hne1, hne4⟩ := not_interior_implies_not_pending hnotInt5
                  refine ⟨h.nonneg, ?_, ?_, ?_, h.platImp, ?_, h.stackOut⟩
                  · simp [hnext, hp5.1, heq]
                  · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'; exact False.elim (hne1 b' hb' hc')
                  · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'; exact False.elim (hne4 b' hb' hc')
                  · intro _ _ h21; exact False.elim (hne21 h21)
              · -- PC = b.testPc + 4: .set G[102] 1
                have h4 : c.pc = b.testPc + 4 := by omega
                have hne0 : (c.pc == b.testPc) = false := beq_false_of_ne h0
                have hne1 : (c.pc == b.testPc + 1) = false := beq_false_of_ne h1
                have hne2 : (c.pc == b.testPc + 2) = false := beq_false_of_ne h2
                have hne3 : (c.pc == b.testPc + 3) = false := beq_false_of_ne h3
                simp only [hne0, hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hop
                rw [hop] at hexec
                cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec
                have hcur4 : s.cursor = some ⟨b.scene, b.testPc + 4⟩ := by
                  rw [cur]; congr 1; cases c; simp_all
                have h21 : s.regs.read ⟨.g, 123⟩ = 21 := h.atPlat b hbMem hcur4
                have hp4 := achBlocks_pending_at_plat b hbMem
                have hp5 := achBlocks_not_pending_at_exit b hbMem
                have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 5⟩ := by
                  cases c; simp_all
                have hnotInt5 := achBlocks_not_interior_exit b hbMem
                obtain ⟨_, _, hne1', hne4'⟩ := not_interior_implies_not_pending hnotInt5
                have heq := h.eq
                rw [hcur4, hp4.1] at heq
                simp only [Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
                have hne123 : (⟨.g, 123⟩ : Slot) ≠ ⟨.g, 102⟩ := by decide
                have hsum' : flagSum ach21Flags (s.regs.write ⟨.g, 102⟩ 1) = flagSum ach21Flags s.regs :=
                  flagSum_write_of_not_mem fun f hf' e => by cases e; exact absurd hf' (by decide)
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.stackOut⟩
                · simp only [Expr.eval, Store.read_write, hne123, ↓reduceIte]; exact h.nonneg
                · simp [hnext, hp5.1, Expr.eval, Store.read_write, hne123, hsum', heq]
                · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'; exact False.elim (hne1' b' hb' hc')
                · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'; exact False.elim (hne4' b' hb' hc')
                · intro _; simp [Expr.eval, Store.read_write, hne123, h21]
                · intro _ _ _; simp [Expr.eval, Store.read_write]

theorem checkAchievements_sound {p : Program} (hok : checkAchievements p = true) :
    ∀ (names : NameMode) {s : State}, Reachable p {names} s → AchInv s := by
  intro names s reach
  refine reachableIndFrom reach ?_ (fun hr step hs => ach_step hok hr step hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Store.read]
  · simp [isAchPending, Store.read, flagSum_nil]
  · intro _ _ hc; cases hc
  · intro _ _ hc; cases hc
  · intro h1; simp [Store.read] at h1
  · intro _ _ h21; simp [Store.read] at h21
  · intro _ hc; cases hc

private theorem achChunk0 :
    (Generated.program.sceneList.take 53).all checkSceneAch = true := by
  decide +kernel

private theorem achChunk1 :
    ((Generated.program.sceneList.drop 53).take 53).all checkSceneAch = true := by
  decide +kernel

private theorem achChunk2 :
    ((Generated.program.sceneList.drop 106).take 53).all checkSceneAch = true := by
  decide +kernel

private theorem achChunk3 :
    (Generated.program.sceneList.drop 159).all checkSceneAch = true := by
  decide +kernel

theorem generated_checkAchievements : checkAchievements Generated.program = true := by
  unfold checkAchievements
  have h1 : checkMonotone Generated.program = true := generated_checkMonotone
  have h2 : (!isAchSlot Generated.program.mode) = true := by decide
  have h3 : Generated.program.entries.all (fun e => !isAchInteriorFast e.scene 0) = true := by decide
  rw [h1, h2, h3]
  simp only [Bool.true_and]
  refine list_all_split 53 achChunk0 (list_all_split 53 achChunk1 ?_)
  rw [List.drop_drop]
  refine list_all_split 53 achChunk2 ?_
  rw [List.drop_drop]
  exact achChunk3

/-- Universal Steam achievement bounds across ALL reachable states of CLANNAD
(any name mode, any interrupts, any re-entries): `0 ≤ G[123] ≤ 21` and
`ACH_SCENARIO_CLEAR` (`G[102]`) can only be `1` when `G[123] = 21`. -/
theorem achievements_bounds {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    0 ≤ s.regs.read ⟨.g, 123⟩ ∧ s.regs.read ⟨.g, 123⟩ ≤ 21 ∧
    (s.regs.read ⟨.g, 102⟩ = 1 → s.regs.read ⟨.g, 123⟩ = 21) := by
  have hinv := checkAchievements_sound generated_checkAchievements names reach
  have hbin : ∀ f ∈ ach21Flags, s.regs.read ⟨.g, f⟩ = 0 ∨ s.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => progress_binary reach (ach21Flags_subset_monotone f hf)
  have hsum := flagSum_bounds hbin
  have hlen : Int.ofNat ach21Flags.length = 21 := rfl
  rw [hlen] at hsum
  have heq := hinv.eq
  have hnn := hinv.nonneg
  by_cases hp : isAchPending s.cursor = true
  · simp only [hp, ↓reduceIte] at heq
    exact ⟨hnn, by omega, hinv.platImp⟩
  · simp only [hp, ↓reduceIte, Int.add_zero] at heq
    exact ⟨hnn, by omega, hinv.platImp⟩

/-- Universal Steam achievement conservation and Platinum biconditional at every
reachable title state (`s.cursor = none`): `G[123]` equals the exact sum of the
21 other Steam achievements, and `ACH_SCENARIO_CLEAR` (`G[102] = 1`) holds if and
only if all 21 other achievements are unlocked (`G[123] = 21`). -/
theorem achievements_conservation {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) (atTitle : s.cursor = none) :
    s.regs.read ⟨.g, 123⟩ = flagSum ach21Flags s.regs ∧
    0 ≤ s.regs.read ⟨.g, 123⟩ ∧ s.regs.read ⟨.g, 123⟩ ≤ 21 ∧
    (s.regs.read ⟨.g, 102⟩ = 1 ↔ s.regs.read ⟨.g, 123⟩ = 21) := by
  have hinv := checkAchievements_sound generated_checkAchievements names reach
  have hbin : ∀ f ∈ ach21Flags, s.regs.read ⟨.g, f⟩ = 0 ∨ s.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => progress_binary reach (ach21Flags_subset_monotone f hf)
  have hsum := flagSum_bounds hbin
  have hlen : Int.ofNat ach21Flags.length = 21 := rfl
  rw [hlen] at hsum
  have heq := hinv.eq
  simp only [atTitle, isAchPending, Bool.false_eq_true, ↓reduceIte, Int.add_zero] at heq
  refine ⟨heq, by omega, by omega, hinv.platImp, ?_⟩
  exact hinv.platComplete (by simp [atTitle, isAchPending]) (by simp [atTitle, isPlatPending])

/-! ## Layer 3: Universal Light Orb Conservation, Bounds, Wish Laws, and 13-Orb Permanence -/

structure OrbGainBlock where
  scene : Nat
  testPc : Nat
  addPc : Nat
  flag : Nat
  skipTo : Nat
  deriving DecidableEq, Repr

structure OrbSpendBlock where
  scene : Nat
  testPc : Nat
  subPc : Nat
  skipTo : Nat
  deriving DecidableEq, Repr

/-- The 14 Light Orb source flags (8 School Life + 6 After Story, including the two
Fuko wish recovery orbs `G[33]` and `G[10]` enabled by `G[32]`). -/
def orbFlags : List Nat :=
  [3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 30, 31, 33]

def orbGainBlocks : List OrbGainBlock := [
  ⟨2511, 739, 741, 31, 744⟩,
  ⟨2514, 1182, 1189, 3, 1192⟩,
  ⟨3514, 1791, 1798, 4, 1801⟩,
  ⟨4800, 91, 98, 5, 101⟩,
  ⟨5430, 2494, 2496, 30, 2500⟩,
  ⟨6802, 1987, 1989, 14, 1992⟩,
  ⟨6802, 2588, 2590, 33, 2593⟩,
  ⟨6802, 2642, 2644, 10, 2647⟩,
  ⟨7000, 867, 869, 8, 872⟩,
  ⟨7100, 1851, 1853, 11, 1856⟩,
  ⟨7200, 1074, 1076, 7, 1079⟩,
  ⟨7300, 279, 286, 15, 289⟩,
  ⟨7400, 5699, 5706, 9, 5709⟩,
  ⟨7600, 3357, 3364, 12, 3367⟩
]

def orbSpendBlocks : List OrbSpendBlock := [
  ⟨6429, 149, 151, 153⟩,
  ⟨6729, 112, 114, 116⟩
]

def isOrbSlot (r : Slot) : Bool :=
  match r with
  | ⟨.g, i⟩ => i == 0 || (3 ≤ i && i ≤ 5) || (7 ≤ i && i ≤ 12) || i == 14 || i == 15 || (30 ≤ i && i ≤ 33)
  | _ => false

def isOrbScene (sc : Nat) : Bool :=
  match sc with
  | 2511 | 2514 | 3514 | 4800 | 5430 | 6429 | 6729
  | 6802 | 7000 | 7100 | 7200 | 7300 | 7400 | 7600 => true
  | _ => false

def orbGainAt (sc pc : Nat) : Option OrbGainBlock :=
  match sc with
  | 2511 => if 739 ≤ pc && pc ≤ 741 then some ⟨2511, 739, 741, 31, 744⟩ else none
  | 2514 => if 1182 ≤ pc && pc ≤ 1189 then some ⟨2514, 1182, 1189, 3, 1192⟩ else none
  | 3514 => if 1791 ≤ pc && pc ≤ 1798 then some ⟨3514, 1791, 1798, 4, 1801⟩ else none
  | 4800 => if 91 ≤ pc && pc ≤ 98 then some ⟨4800, 91, 98, 5, 101⟩ else none
  | 5430 => if 2494 ≤ pc && pc ≤ 2496 then some ⟨5430, 2494, 2496, 30, 2500⟩ else none
  | 6802 =>
    if 1987 ≤ pc && pc ≤ 1989 then some ⟨6802, 1987, 1989, 14, 1992⟩
    else if 2588 ≤ pc && pc ≤ 2590 then some ⟨6802, 2588, 2590, 33, 2593⟩
    else if 2642 ≤ pc && pc ≤ 2644 then some ⟨6802, 2642, 2644, 10, 2647⟩
    else none
  | 7000 => if 867 ≤ pc && pc ≤ 869 then some ⟨7000, 867, 869, 8, 872⟩ else none
  | 7100 => if 1851 ≤ pc && pc ≤ 1853 then some ⟨7100, 1851, 1853, 11, 1856⟩ else none
  | 7200 => if 1074 ≤ pc && pc ≤ 1076 then some ⟨7200, 1074, 1076, 7, 1079⟩ else none
  | 7300 => if 279 ≤ pc && pc ≤ 286 then some ⟨7300, 279, 286, 15, 289⟩ else none
  | 7400 => if 5699 ≤ pc && pc ≤ 5706 then some ⟨7400, 5699, 5706, 9, 5709⟩ else none
  | 7600 => if 3357 ≤ pc && pc ≤ 3364 then some ⟨7600, 3357, 3364, 12, 3367⟩ else none
  | _ => none

def orbSpendAt (sc pc : Nat) : Option OrbSpendBlock :=
  match sc with
  | 6429 => if 149 ≤ pc && pc ≤ 151 then some ⟨6429, 149, 151, 153⟩ else none
  | 6729 => if 112 ≤ pc && pc ≤ 114 then some ⟨6729, 112, 114, 116⟩ else none
  | _ => none

def isOrbInterior (sc pc : Nat) : Bool :=
  match sc with
  | 2511 => 740 ≤ pc && pc ≤ 741
  | 2514 => 1183 ≤ pc && pc ≤ 1189
  | 3514 => 1792 ≤ pc && pc ≤ 1798
  | 4800 => 92 ≤ pc && pc ≤ 98
  | 5430 => 2495 ≤ pc && pc ≤ 2496
  | 6429 => 150 ≤ pc && pc ≤ 151
  | 6729 => 113 ≤ pc && pc ≤ 114
  | 6802 => (1988 ≤ pc && pc ≤ 1989) || (2589 ≤ pc && pc ≤ 2590) || (2643 ≤ pc && pc ≤ 2644)
  | 7000 => 868 ≤ pc && pc ≤ 869
  | 7100 => 1852 ≤ pc && pc ≤ 1853
  | 7200 => 1075 ≤ pc && pc ≤ 1076
  | 7300 => 280 ≤ pc && pc ≤ 286
  | 7400 => 5700 ≤ pc && pc ≤ 5706
  | 7600 => 3358 ≤ pc && pc ≤ 3364
  | _ => false

def orbPending (c : Option Cursor) : Int :=
  match c with
  | none => 0
  | some ⟨sc, pc⟩ =>
    match sc with
    | 2511 => if pc == 741 then 1 else 0
    | 2514 => if 1184 ≤ pc && pc ≤ 1189 then 1 else 0
    | 3514 => if 1793 ≤ pc && pc ≤ 1798 then 1 else 0
    | 4800 => if 93 ≤ pc && pc ≤ 98 then 1 else 0
    | 5430 => if pc == 2496 then 1 else 0
    | 6429 => if pc == 151 then -1 else 0
    | 6729 => if pc == 114 then -1 else 0
    | 6802 => if pc == 1989 || pc == 2590 || pc == 2644 then 1 else 0
    | 7000 => if pc == 869 then 1 else 0
    | 7100 => if pc == 1853 then 1 else 0
    | 7200 => if pc == 1076 then 1 else 0
    | 7300 => if 281 ≤ pc && pc ≤ 286 then 1 else 0
    | 7400 => if 5701 ≤ pc && pc ≤ 5706 then 1 else 0
    | 7600 => if 3359 ≤ pc && pc ≤ 3364 then 1 else 0
    | _ => 0

def inSpendFuko (sc pc : Nat) : Bool :=
  (sc == 6429 && 118 ≤ pc && pc ≤ 151) || (sc == 6729 && 81 ≤ pc && pc ≤ 114)

def inSpendPos (sc pc : Nat) : Bool :=
  (sc == 6429 && 145 ≤ pc && pc ≤ 151) || (sc == 6729 && 108 ≤ pc && pc ≤ 114)

def inWish33 (sc pc : Nat) : Bool :=
  sc == 6802 && 2160 ≤ pc && pc ≤ 2591

def inWishGuard (sc pc : Nat) : Bool :=
  sc == 6802 && 2159 ≤ pc && pc ≤ 2644

def inWish10 (sc pc : Nat) : Bool :=
  sc == 6802 && 2623 ≤ pc && pc ≤ 2644

/-- Cursors that must never appear on the call stack or be jumped into from outside. -/
def isOrbStrictRegion (sc pc : Nat) : Bool :=
  isOrbInterior sc pc || inSpendFuko sc pc || inSpendPos sc pc || inWish33 sc pc || inWish10 sc pc

def isOrbAnyGuarded (sc pc : Nat) : Bool :=
  isOrbStrictRegion sc pc || inWishGuard sc pc

def orbEdgeAllowed (sc pc tsc tpc : Nat) : Bool :=
  !isOrbInterior tsc tpc &&
  (inSpendFuko tsc tpc → inSpendFuko sc pc) &&
  (inSpendPos tsc tpc → inSpendPos sc pc) &&
  (inWish33 tsc tpc → inWish33 sc pc) &&
  (inWishGuard tsc tpc → inWishGuard sc pc) &&
  (inWish10 tsc tpc → inWish10 sc pc)

def orbWriteAllowed (sc pc : Nat) (r : Slot) (e : Option Expr) : Bool :=
  !isOrbSlot r &&
  (if r == ⟨.f, 45⟩ then e == some (.lit 1) && !inWish10 sc pc else true)

def orbOpNonOrb (op : Op) : Bool :=
  match op with
  | .set r e => !isOrbSlot r && (r != ⟨.f, 45⟩ || e == .lit 1)
  | .menu r _ | .dialog r | .nameCheck r .. => !isOrbSlot r && r != ⟨.f, 45⟩
  | .jump tid tpc | .call tid tpc => !isOrbAnyGuarded tid tpc
  | _ => true

def orbOpOutsideBlock (sc pc : Nat) (op : Op) : Bool :=
  -- Special gate instructions establishing each guard window:
  if sc == 6429 && pc == 117 then
    op == .test (.bin .and (.bin .eq (.read ⟨.g, 2⟩) (.lit 1)) (.bin .eq (.read ⟨.g, 32⟩) (.lit 0))) 183
  else if sc == 6429 && pc == 144 then
    op == .test (.bin .gt (.read ⟨.g, 0⟩) (.lit 0)) 169
  else if sc == 6729 && pc == 80 then
    op == .test (.bin .and (.bin .eq (.read ⟨.g, 2⟩) (.lit 1)) (.bin .eq (.read ⟨.g, 32⟩) (.lit 0))) 149
  else if sc == 6729 && pc == 107 then
    op == .test (.bin .gt (.read ⟨.g, 0⟩) (.lit 0)) 135
  else if sc == 6802 && pc == 2157 then
    op == .test (.bin .eq (.read ⟨.g, 32⟩) (.lit 0)) 2160
  else if sc == 6802 && pc == 2158 then
    op == .set ⟨.f, 45⟩ (.lit 1)
  else if sc == 6802 && pc == 2620 then
    op == .test (.bin .eq (.read ⟨.f, 45⟩) (.lit 1)) 2623
  else
    let wrOk := match op with
      | .set r e => orbWriteAllowed sc pc r (some e)
      | .menu r _ | .dialog r | .nameCheck r .. => orbWriteAllowed sc pc r none
      | _ => true
    let flowOk := match op with
      | .go dst => orbEdgeAllowed sc pc sc dst
      | .test _ dst => orbEdgeAllowed sc pc sc (pc + 1) && orbEdgeAllowed sc pc sc dst
      | .jump tid tpc => orbEdgeAllowed sc pc tid tpc
      | .call tid tpc => orbEdgeAllowed sc pc tid tpc && orbEdgeAllowed sc pc sc (pc + 1) && !isOrbStrictRegion sc (pc + 1)
      | .ret | .returnmenu => true
      | _ => orbEdgeAllowed sc pc sc (pc + 1)
    wrOk && flowOk

def orbOpOk (sc pc : Nat) (op : Op) : Bool :=
  match orbGainAt sc pc with
  | some b =>
    if pc == b.testPc then
      op == .test (.bin .eq (.read ⟨.g, b.flag⟩) (.lit 0)) b.skipTo
    else if pc == b.testPc + 1 then
      op == .set ⟨.g, b.flag⟩ (.lit 1)
    else if pc < b.addPc then
      match op with
      | .set r _ => !isOrbSlot r && r != ⟨.f, 45⟩
      | .test _ dst => b.testPc + 2 ≤ dst && dst ≤ b.addPc
      | _ => false
    else
      op == .set ⟨.g, 0⟩ (.bin .add (.read ⟨.g, 0⟩) (.lit 1))
  | none =>
    match orbSpendAt sc pc with
    | some b =>
      if pc == b.testPc then
        op == .test (.bin .eq (.read ⟨.g, 32⟩) (.lit 0)) b.skipTo
      else if pc == b.testPc + 1 then
        op == .set ⟨.g, 32⟩ (.lit 1)
      else
        op == .set ⟨.g, 0⟩ (.bin .sub (.read ⟨.g, 0⟩) (.lit 1))
    | none => orbOpOutsideBlock sc pc op

private def rangeOverlaps (a b c d : Nat) : Bool := a ≤ d && c ≤ b

def orbNarOk (sc base n : Nat) : Bool :=
  if !isOrbScene sc || n == 0 then true
  else
    let hi := base + n - 1
    let noBlock :=
      !(orbGainBlocks.any fun b => b.scene == sc && rangeOverlaps base hi b.testPc b.addPc) &&
      !(orbSpendBlocks.any fun b => b.scene == sc && rangeOverlaps base hi b.testPc b.subPc)
    let noGate :=
      !(sc == 6429 && (rangeOverlaps base hi 117 117 || rangeOverlaps base hi 144 144)) &&
      !(sc == 6729 && (rangeOverlaps base hi 80 80 || rangeOverlaps base hi 107 107)) &&
      !(sc == 6802 && (rangeOverlaps base hi 2157 2158 || rangeOverlaps base hi 2620 2620))
    let noEnter :=
      !isOrbInterior sc (base + n) &&
      (inSpendFuko sc (base + n) → inSpendFuko sc hi) &&
      (inSpendPos sc (base + n) → inSpendPos sc hi) &&
      (inWish33 sc (base + n) → inWish33 sc hi) &&
      (inWishGuard sc (base + n) → inWishGuard sc hi) &&
      (inWish10 sc (base + n) → inWish10 sc hi) &&
      -- No internal step q -> q+1 inside [base..hi] enters a window without already being in it:
      !(sc == 6429 && base < 118 && 118 ≤ hi) &&
      !(sc == 6429 && base < 145 && 145 ≤ hi) &&
      !(sc == 6729 && base < 81 && 81 ≤ hi) &&
      !(sc == 6729 && base < 108 && 108 ≤ hi) &&
      !(sc == 6802 && base < 2159 && 2159 ≤ hi) &&
      !(sc == 6802 && base < 2160 && 2160 ≤ hi) &&
      !(sc == 6802 && base < 2623 && 2623 ≤ hi)
    noBlock && noGate && noEnter

def checkSceneOrb (sc : Scene) : Bool :=
  if isOrbScene sc.id then
    checkCodeAt 0 (fun pc i => orbOpOk sc.id pc i.op) (orbNarOk sc.id) sc.stream
  else
    sc.stream.checkExplicit (fun i => orbOpNonOrb i.op)

def checkLightOrbs (p : Program) : Bool :=
  checkMonotone p &&
  !isOrbSlot p.mode &&
  p.entries.all (fun e => !isOrbAnyGuarded e.scene 0) &&
  p.sceneList.all checkSceneOrb

private theorem orbFlags_nodup : orbFlags.Nodup := by decide

private theorem orbFlags_subset_monotone :
    ∀ f ∈ orbFlags, isMonotoneSlot ⟨.g, f⟩ = true := by decide

private theorem cursor_eq {c : Cursor} {sc pc : Nat} (h1 : c.scene = sc) (h2 : c.pc = pc) :
    c = ⟨sc, pc⟩ := by
  cases c; cases h1; cases h2; rfl

private theorem flagSum_le_sub_one {fs : List Nat} {r : Store} {k : Nat}
    (hmem : k ∈ fs)
    (hbin : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1)
    (hz : r.read ⟨.g, k⟩ = 0) :
    flagSum fs r ≤ Int.ofNat fs.length - 1 := by
  induction fs with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [flagSum, List.length_cons]
    have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := Int.ofNat_add xs.length 1
    have hbx := hbin x (List.mem_cons_self _ _)
    have hbin' : ∀ f ∈ xs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1 :=
      fun f hf => hbin f (List.mem_cons_of_mem _ hf)
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hbd := (flagSum_bounds hbin').2
      rw [hz]; omega
    · have := ih hmem' hbin'
      rcases hbx with hx0 | hx1 <;> omega

private theorem flagSum_le_sub_two {fs : List Nat} {r : Store} {k1 k2 : Nat}
    (h1 : k1 ∈ fs) (h2 : k2 ∈ fs) (hne : k1 ≠ k2)
    (hbin : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1)
    (hz1 : r.read ⟨.g, k1⟩ = 0) (hz2 : r.read ⟨.g, k2⟩ = 0) :
    flagSum fs r ≤ Int.ofNat fs.length - 2 := by
  induction fs with
  | nil => cases h1
  | cons x xs ih =>
    simp only [flagSum, List.length_cons]
    have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := Int.ofNat_add xs.length 1
    have hbx := hbin x (List.mem_cons_self _ _)
    have hbin' : ∀ f ∈ xs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1 :=
      fun f hf => hbin f (List.mem_cons_of_mem _ hf)
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with heq | h2'
      · exact False.elim (hne heq.symm)
      · have := flagSum_le_sub_one h2' hbin' hz2
        rw [hz1]; omega
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · have := flagSum_le_sub_one h1' hbin' hz1
        rw [hz2]; omega
      · have := ih h1' h2' hbin'
        rcases hbx with hx0 | hx1 <;> omega

private theorem flagSum_eq_length_imp_all_one {fs : List Nat} {r : Store}
    (hbin : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1)
    (heq : flagSum fs r = Int.ofNat fs.length) :
    ∀ f ∈ fs, r.read ⟨.g, f⟩ = 1 := by
  intro f hf
  rcases hbin f hf with hz | ho
  · have := flagSum_le_sub_one hf hbin hz; omega
  · exact ho

private theorem flagSum_of_all_one {fs : List Nat} {r : Store}
    (hall : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 1) :
    flagSum fs r = Int.ofNat fs.length := by
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [flagSum, List.length_cons]
    have hsucc : Int.ofNat (xs.length + 1) = Int.ofNat xs.length + 1 := Int.ofNat_add xs.length 1
    rw [hall x (List.mem_cons_self _ _), ih (fun f hf => hall f (List.mem_cons_of_mem _ hf))]
    omega

private theorem flagSum_orbFlags_le_12 {r : Store}
    (hbin : ∀ f ∈ orbFlags, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1)
    (h33 : r.read ⟨.g, 33⟩ = 0) (h10 : r.read ⟨.g, 10⟩ = 0) :
    flagSum orbFlags r ≤ 12 := by
  have h := flagSum_le_sub_two (by decide : 33 ∈ orbFlags) (by decide : 10 ∈ orbFlags)
    (by decide) hbin h33 h10
  have hlen : Int.ofNat orbFlags.length = 14 := rfl
  omega

private theorem orbGainAt_spec {sc pc : Nat} {b : OrbGainBlock} (h : orbGainAt sc pc = some b) :
    b ∈ orbGainBlocks ∧ b.scene = sc ∧ b.testPc ≤ pc ∧ pc ≤ b.addPc ∧ b.flag ∈ orbFlags ∧
    b.testPc + 2 ≤ b.addPc ∧
    (∀ x, b.testPc + 2 ≤ x → x ≤ b.addPc → orbPending (some ⟨b.scene, x⟩) = 1) ∧
    orbPending (some ⟨b.scene, b.testPc⟩) = 0 ∧
    orbPending (some ⟨b.scene, b.testPc + 1⟩) = 0 ∧
    orbPending (some ⟨b.scene, b.addPc + 1⟩) = 0 ∧
    orbPending (some ⟨b.scene, b.skipTo⟩) = 0 ∧
    (inSpendPos b.scene b.addPc = false) ∧
    (b.flag = 33 → inWish33 b.scene (b.testPc + 1) = true) ∧
    (b.flag = 10 → inWish10 b.scene (b.testPc + 1) = true ∧ inWishGuard b.scene (b.testPc + 1) = true) ∧
    (inSpendFuko b.scene (b.addPc + 1) = false ∧ inSpendPos b.scene (b.addPc + 1) = false ∧
     (inWish33 b.scene (b.addPc + 1) = true → inWish33 b.scene b.addPc = true) ∧
     (inWishGuard b.scene (b.addPc + 1) = true → inWishGuard b.scene b.addPc = true) ∧
     (inWish10 b.scene (b.addPc + 1) = true → inWish10 b.scene b.addPc = true)) ∧
    (inSpendFuko b.scene b.skipTo = false ∧ inSpendPos b.scene b.skipTo = false ∧
     inWish33 b.scene b.skipTo = false ∧
     (inWishGuard b.scene b.skipTo = true → inWishGuard b.scene b.testPc = true) ∧
     inWish10 b.scene b.skipTo = false) ∧
    (∀ b' ∈ orbGainBlocks, (⟨b.scene, b.addPc + 1⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
    (∀ b' ∈ orbGainBlocks, (⟨b.scene, b.skipTo⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
    (∀ b' ∈ orbSpendBlocks, (⟨b.scene, b.addPc + 1⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
    (∀ b' ∈ orbSpendBlocks, (⟨b.scene, b.skipTo⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
    (∀ b' ∈ orbGainBlocks, ∀ x, b.testPc + 2 ≤ x → x ≤ b.addPc →
      (⟨b.scene, x⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
    (∀ b' ∈ orbSpendBlocks, ∀ x, b.testPc ≤ x → x ≤ b.addPc →
      (⟨b.scene, x⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
    (∀ b' ∈ orbGainBlocks, (⟨b.scene, b.testPc + 1⟩ : Cursor) = ⟨b'.scene, b'.testPc + 1⟩ → b = b') ∧
    (b.scene ≠ 6429 ∧ b.scene ≠ 6729) ∧
    (∀ x, b.testPc ≤ x → x ≤ b.addPc →
      inWish33 b.scene x = inWish33 b.scene b.testPc ∧
      inWishGuard b.scene x = inWishGuard b.scene b.testPc ∧
      inWish10 b.scene x = inWish10 b.scene b.testPc) := by
  have closeBlock : ∀ (blk : OrbGainBlock), blk ∈ orbGainBlocks →
      blk.scene = sc → blk.testPc ≤ pc → pc ≤ blk.addPc →
      (blk ∈ orbGainBlocks ∧ blk.scene = sc ∧ blk.testPc ≤ pc ∧ pc ≤ blk.addPc ∧ blk.flag ∈ orbFlags ∧
       blk.testPc + 2 ≤ blk.addPc ∧
       (∀ x, blk.testPc + 2 ≤ x → x ≤ blk.addPc → orbPending (some ⟨blk.scene, x⟩) = 1) ∧
       orbPending (some ⟨blk.scene, blk.testPc⟩) = 0 ∧
       orbPending (some ⟨blk.scene, blk.testPc + 1⟩) = 0 ∧
       orbPending (some ⟨blk.scene, blk.addPc + 1⟩) = 0 ∧
       orbPending (some ⟨blk.scene, blk.skipTo⟩) = 0 ∧
       (inSpendPos blk.scene blk.addPc = false) ∧
       (blk.flag = 33 → inWish33 blk.scene (blk.testPc + 1) = true) ∧
       (blk.flag = 10 → inWish10 blk.scene (blk.testPc + 1) = true ∧ inWishGuard blk.scene (blk.testPc + 1) = true) ∧
       (inSpendFuko blk.scene (blk.addPc + 1) = false ∧ inSpendPos blk.scene (blk.addPc + 1) = false ∧
        (inWish33 blk.scene (blk.addPc + 1) = true → inWish33 blk.scene blk.addPc = true) ∧
        (inWishGuard blk.scene (blk.addPc + 1) = true → inWishGuard blk.scene blk.addPc = true) ∧
        (inWish10 blk.scene (blk.addPc + 1) = true → inWish10 blk.scene blk.addPc = true)) ∧
       (inSpendFuko blk.scene blk.skipTo = false ∧ inSpendPos blk.scene blk.skipTo = false ∧
        inWish33 blk.scene blk.skipTo = false ∧
        (inWishGuard blk.scene blk.skipTo = true → inWishGuard blk.scene blk.testPc = true) ∧
        inWish10 blk.scene blk.skipTo = false) ∧
       (∀ b' ∈ orbGainBlocks, (⟨blk.scene, blk.addPc + 1⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
       (∀ b' ∈ orbGainBlocks, (⟨blk.scene, blk.skipTo⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
       (∀ b' ∈ orbSpendBlocks, (⟨blk.scene, blk.addPc + 1⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
       (∀ b' ∈ orbSpendBlocks, (⟨blk.scene, blk.skipTo⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
       (∀ b' ∈ orbGainBlocks, ∀ x, blk.testPc + 2 ≤ x → x ≤ blk.addPc →
         (⟨blk.scene, x⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
       (∀ b' ∈ orbSpendBlocks, ∀ x, blk.testPc ≤ x → x ≤ blk.addPc →
         (⟨blk.scene, x⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
       (∀ b' ∈ orbGainBlocks, (⟨blk.scene, blk.testPc + 1⟩ : Cursor) = ⟨b'.scene, b'.testPc + 1⟩ → blk = b') ∧
       (blk.scene ≠ 6429 ∧ blk.scene ≠ 6729) ∧
       (∀ x, blk.testPc ≤ x → x ≤ blk.addPc →
         inWish33 blk.scene x = inWish33 blk.scene blk.testPc ∧
         inWishGuard blk.scene x = inWishGuard blk.scene blk.testPc ∧
         inWish10 blk.scene x = inWish10 blk.scene blk.testPc)) := by
    intro blk hmem hsc hlo hhi
    have hall : ∀ g ∈ orbGainBlocks,
        g.flag ∈ orbFlags ∧ g.testPc + 2 ≤ g.addPc ∧
        ((List.range (g.addPc + 1 - (g.testPc + 2))).all fun k =>
          orbPending (some ⟨g.scene, g.testPc + 2 + k⟩) == 1) = true ∧
        orbPending (some ⟨g.scene, g.testPc⟩) = 0 ∧
        orbPending (some ⟨g.scene, g.testPc + 1⟩) = 0 ∧
        orbPending (some ⟨g.scene, g.addPc + 1⟩) = 0 ∧
        orbPending (some ⟨g.scene, g.skipTo⟩) = 0 ∧
        inSpendPos g.scene g.addPc = false ∧
        (g.flag = 33 → inWish33 g.scene (g.testPc + 1) = true) ∧
        (g.flag = 10 → inWish10 g.scene (g.testPc + 1) = true ∧ inWishGuard g.scene (g.testPc + 1) = true) ∧
        (inSpendFuko g.scene (g.addPc + 1) = false ∧ inSpendPos g.scene (g.addPc + 1) = false ∧
         (inWish33 g.scene (g.addPc + 1) = true → inWish33 g.scene g.addPc = true) ∧
         (inWishGuard g.scene (g.addPc + 1) = true → inWishGuard g.scene g.addPc = true) ∧
         (inWish10 g.scene (g.addPc + 1) = true → inWish10 g.scene g.addPc = true)) ∧
        (inSpendFuko g.scene g.skipTo = false ∧ inSpendPos g.scene g.skipTo = false ∧
         inWish33 g.scene g.skipTo = false ∧
         (inWishGuard g.scene g.skipTo = true → inWishGuard g.scene g.testPc = true) ∧
         inWish10 g.scene g.skipTo = false) ∧
        (∀ b' ∈ orbGainBlocks, (⟨g.scene, g.addPc + 1⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
        (∀ b' ∈ orbGainBlocks, (⟨g.scene, g.skipTo⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
        (∀ b' ∈ orbSpendBlocks, (⟨g.scene, g.addPc + 1⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
        (∀ b' ∈ orbSpendBlocks, (⟨g.scene, g.skipTo⟩ : Cursor) ≠ ⟨b'.scene, b'.testPc + 1⟩) ∧
        (∀ b' ∈ orbGainBlocks, g.scene ≠ b'.scene ∨ b'.testPc + 1 < g.testPc + 2 ∨ g.addPc < b'.testPc + 1) ∧
        (∀ b' ∈ orbSpendBlocks, g.scene ≠ b'.scene) ∧
        (∀ b' ∈ orbGainBlocks, (⟨g.scene, g.testPc + 1⟩ : Cursor) = ⟨b'.scene, b'.testPc + 1⟩ → g = b') ∧
        (g.scene ≠ 6429 ∧ g.scene ≠ 6729) ∧
        ((List.range (g.addPc + 1 - g.testPc)).all fun k =>
          inWish33 g.scene (g.testPc + k) == inWish33 g.scene g.testPc &&
          inWishGuard g.scene (g.testPc + k) == inWishGuard g.scene g.testPc &&
          inWish10 g.scene (g.testPc + k) == inWish10 g.scene g.testPc) = true := by decide
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩ :=
      hall blk hmem
    refine ⟨hmem, hsc, hlo, hhi, h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16,
      ?_, ?_, h19, h20, ?_⟩
    · intro x hx1 hx2
      have hk : x - (blk.testPc + 2) ∈ List.range (blk.addPc + 1 - (blk.testPc + 2)) :=
        List.mem_range.mpr (by omega)
      have heq := eq_of_beq (List.all_eq_true.mp h3 _ hk)
      have hsub : blk.testPc + 2 + (x - (blk.testPc + 2)) = x := by omega
      rwa [hsub] at heq
    · intro b' hb' x hx1 hx2 heq
      simp only [Cursor.mk.injEq] at heq
      rcases h17 b' hb' with hne | hlt | hgt <;> omega
    · intro b' hb' x _ _ heq
      simp only [Cursor.mk.injEq] at heq
      exact h18 b' hb' heq.1
    · intro x hx1 hx2
      have hk : x - blk.testPc ∈ List.range (blk.addPc + 1 - blk.testPc) :=
        List.mem_range.mpr (by omega)
      have hallx := List.all_eq_true.mp h21 _ hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hallx
      have hsub : blk.testPc + (x - blk.testPc) = x := by omega
      rw [hsub] at hallx
      exact ⟨hallx.1.1, hallx.1.2, hallx.2⟩
  unfold orbGainAt at h
  split at h
  all_goals
    first
    | contradiction
    | (split at h
       · rename_i hcond
         cases h
         simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
         exact closeBlock _ (by decide) rfl hcond.1 hcond.2
       · first
         | contradiction
         | (split at h
            · rename_i hcond
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
              exact closeBlock _ (by decide) rfl hcond.1 hcond.2
            · split at h
              · rename_i hcond
                cases h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                exact closeBlock _ (by decide) rfl hcond.1 hcond.2
              · contradiction))

private theorem orbSpendAt_spec {sc pc : Nat} {b : OrbSpendBlock} (h : orbSpendAt sc pc = some b) :
    b ∈ orbSpendBlocks ∧ b.scene = sc ∧ b.testPc ≤ pc ∧ pc ≤ b.subPc ∧
    b.subPc = b.testPc + 2 ∧
    orbPending (some ⟨b.scene, b.testPc⟩) = 0 ∧
    orbPending (some ⟨b.scene, b.testPc + 1⟩) = 0 ∧
    orbPending (some ⟨b.scene, b.subPc⟩) = -1 ∧
    orbPending (some ⟨b.scene, b.subPc + 1⟩) = 0 ∧
    orbPending (some ⟨b.scene, b.skipTo⟩) = 0 ∧
    inSpendFuko b.scene (b.testPc + 1) = true ∧
    inSpendPos b.scene (b.testPc + 1) = true ∧
    inSpendFuko b.scene b.subPc = true ∧
    inSpendPos b.scene b.subPc = true ∧
    inSpendFuko b.scene (b.subPc + 1) = false ∧
    inSpendPos b.scene (b.subPc + 1) = false ∧
    inSpendFuko b.scene b.skipTo = false ∧
    inSpendPos b.scene b.skipTo = false ∧
    inWish33 b.scene b.testPc = false ∧ inWishGuard b.scene b.testPc = false ∧ inWish10 b.scene b.testPc = false ∧
    (b.scene = 6429 ∧ b.subPc = 151 ∧ b.skipTo = 153 ∨ b.scene = 6729 ∧ b.subPc = 114 ∧ b.skipTo = 116) := by
  unfold orbSpendAt at h
  split at h
  · split at h
    · rename_i hcond; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by decide, rfl, hcond.1, hcond.2, rfl, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · contradiction
  · split at h
    · rename_i hcond; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by decide, rfl, hcond.1, hcond.2, rfl, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
        by decide, by decide, by decide, Or.inr ⟨rfl, rfl, rfl⟩⟩
    · contradiction
  · contradiction

private theorem not_orbInterior_implies {sc pc : Nat} (h : isOrbInterior sc pc = false) :
    orbPending (some ⟨sc, pc⟩) = 0 ∧
    (∀ b ∈ orbGainBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 1⟩) ∧
    (∀ b ∈ orbSpendBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 1⟩) ∧
    (⟨sc, pc⟩ : Cursor) ≠ ⟨6429, 151⟩ ∧ (⟨sc, pc⟩ : Cursor) ≠ ⟨6729, 114⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold isOrbInterior at h; unfold orbPending
    split at h
    all_goals first | rfl | (simp only [Bool.eq_false_iff, ne_eq, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, ite_eq_right_iff] at h ⊢; try omega)
  · intro b hb heq
    have hall : ∀ g ∈ orbGainBlocks, isOrbInterior g.scene (g.testPc + 1) = true := by decide
    have ht := hall b hb
    simp only [Cursor.mk.injEq] at heq
    rw [← heq.1, ← heq.2, h] at ht
    contradiction
  · intro b hb heq
    have hall : ∀ g ∈ orbSpendBlocks, isOrbInterior g.scene (g.testPc + 1) = true := by decide
    have ht := hall b hb
    simp only [Cursor.mk.injEq] at heq
    rw [← heq.1, ← heq.2, h] at ht
    contradiction
  · intro heq; simp only [Cursor.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact absurd h (by decide)
  · intro heq; simp only [Cursor.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact absurd h (by decide)

private theorem orbNone_implies_not_interior {sc pc : Nat}
    (hg : orbGainAt sc pc = none) (hs : orbSpendAt sc pc = none) :
    isOrbInterior sc pc = false := by
  by_cases h : isOrbInterior sc pc = true
  · exfalso
    unfold isOrbInterior at h
    split at h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbSpendAt] at hs; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hs; cases hs
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbSpendAt] at hs; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hs; cases hs
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
            if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
      · rw [if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
            if_neg (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega),
            if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      dsimp only [orbGainAt] at hg; rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; omega)] at hg; cases hg
    · cases h
  · exact Bool.eq_false_iff.mpr h

private theorem not_isOrbScene_bounds {sc : Nat} (h : isOrbScene sc = false) :
    ∀ pc, orbGainAt sc pc = none ∧ orbSpendAt sc pc = none ∧ isOrbAnyGuarded sc pc = false := by
  intro pc
  have hne6429 : sc ≠ 6429 := fun e => by subst e; exact absurd h (by decide)
  have hne6729 : sc ≠ 6729 := fun e => by subst e; exact absurd h (by decide)
  have hne6802 : sc ≠ 6802 := fun e => by subst e; exact absurd h (by decide)
  unfold isOrbScene at h
  split at h <;> try contradiction
  refine ⟨?_, ?_, ?_⟩
  · unfold orbGainAt; split <;> first | rfl | contradiction
  · unfold orbSpendAt; split <;> first | rfl | contradiction
  · have hni : isOrbInterior sc pc = false := by unfold isOrbInterior; split <;> first | rfl | contradiction
    have hsf : inSpendFuko sc pc = false := by unfold inSpendFuko; simp [beq_false_of_ne hne6429, beq_false_of_ne hne6729]
    have hsp : inSpendPos sc pc = false := by unfold inSpendPos; simp [beq_false_of_ne hne6429, beq_false_of_ne hne6729]
    have hw33 : inWish33 sc pc = false := by unfold inWish33; simp [beq_false_of_ne hne6802]
    have hwg : inWishGuard sc pc = false := by unfold inWishGuard; simp [beq_false_of_ne hne6802]
    have hw10 : inWish10 sc pc = false := by unfold inWish10; simp [beq_false_of_ne hne6802]
    simp [isOrbAnyGuarded, isOrbStrictRegion, hni, hsf, hsp, hw33, hwg, hw10]

private theorem orbOpNonOrb_implies_orbOpOk {sc pc : Nat} {op : Op}
    (hns : isOrbScene sc = false) (hok : orbOpNonOrb op = true) :
    orbOpOk sc pc op = true := by
  have h0 := not_isOrbScene_bounds hns pc
  have h1 := not_isOrbScene_bounds hns (pc + 1)
  have hne : sc ≠ 6429 ∧ sc ≠ 6729 ∧ sc ≠ 6802 := by
    refine ⟨?_, ?_, ?_⟩ <;> (intro heq; subst heq; exact absurd hns (by decide))
  have hguard : ∀ q, isOrbInterior sc q = false ∧ inSpendFuko sc q = false ∧ inSpendPos sc q = false ∧
      inWish33 sc q = false ∧ inWishGuard sc q = false ∧ inWish10 sc q = false := by
    intro q
    have hq := (not_isOrbScene_bounds hns q).2.2
    simp only [isOrbAnyGuarded, isOrbStrictRegion, Bool.or_eq_false_iff] at hq
    exact ⟨hq.1.1.1.1.1, hq.1.1.1.1.2, hq.1.1.1.2, hq.1.1.2, hq.2, hq.1.2⟩
  have hedgeLocal : ∀ dst, orbEdgeAllowed sc pc sc dst = true := fun dst => by
    have hd := hguard dst
    simp [orbEdgeAllowed, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2]
  have hedgeExt : ∀ tid tpc, isOrbAnyGuarded tid tpc = false → orbEdgeAllowed sc pc tid tpc = true := by
    intro tid tpc hnt
    simp only [isOrbAnyGuarded, isOrbStrictRegion, Bool.or_eq_false_iff] at hnt
    simp [orbEdgeAllowed, hnt.1.1.1.1.1, hnt.1.1.1.1.2, hnt.1.1.1.2, hnt.1.1.2, hnt.2, hnt.1.2]
  have hstrict1 : isOrbStrictRegion sc (pc + 1) = false := by
    have := h1.2.2; simp only [isOrbAnyGuarded, Bool.or_eq_false_iff] at this; exact this.1
  have hb1 : (sc == 6429) = false := beq_false_of_ne hne.1
  have hb2 : (sc == 6729) = false := beq_false_of_ne hne.2.1
  have hb3 : (sc == 6802) = false := beq_false_of_ne hne.2.2
  simp only [orbOpOk, h0.1, h0.2.1, orbOpOutsideBlock, hb1, hb2, hb3,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp only [orbOpNonOrb] at hok
  · -- set
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq] at hok
    simp only [orbWriteAllowed, hok.1, Bool.not_false, Bool.true_and, hedgeLocal, Bool.and_true]
    split
    · rename_i heqf
      have heqf' : _ = (⟨.f, 45⟩ : Slot) := eq_of_beq heqf
      rcases hok.2 with hneq | hlit
      · exact False.elim (hneq heqf')
      · simp [hlit, (hguard pc).2.2.2.2.2]
    · rfl
  · simp [hedgeLocal]
  · simp [hedgeLocal]
  · simp only [Bool.not_eq_true'] at hok; simp [hedgeExt _ _ hok]
  · simp only [Bool.not_eq_true'] at hok; simp [hedgeExt _ _ hok, hedgeLocal, hstrict1]
  · rfl
  · rfl
  · simp [hedgeLocal]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
    simp [orbWriteAllowed, hok.1, hok.2, hedgeLocal]
  · simp [hedgeLocal]
  · simp [hedgeLocal]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
    simp [orbWriteAllowed, hok.1, hok.2, hedgeLocal]
  · simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hok
    simp [orbWriteAllowed, hok.1, hok.2, hedgeLocal]

private theorem orbNarOk_implies_opOk (sc b n q : Nat) (hnar : orbNarOk sc b n = true)
    (hlo : b ≤ q) (hhi : q < b + n) (line serial : Nat) :
    orbOpOk sc q (Instr.mk line (.nar (some serial))).op = true := by
  by_cases hsc : isOrbScene sc = true
  · have hn0b : (n == 0) = false := beq_false_of_ne (by omega)
    simp only [orbNarOk, hsc, Bool.not_true, hn0b, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, rangeOverlaps,
      decide_eq_true_eq, beq_iff_eq, not_and] at hnar
    obtain ⟨⟨⟨hnoGain, hnoSpend⟩, ⟨⟨hng1, hng2⟩, hng3⟩⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hniEnd, hsfEnd⟩, hspEnd⟩, hw33End⟩, hwgEnd⟩, hw10End⟩,
        h6429a⟩, h6429b⟩, h6729a⟩, h6729b⟩, h6802a⟩, h6802b⟩, h6802c⟩⟩ := hnar
    have hgainNone : orbGainAt sc q = none := by
      cases hg : orbGainAt sc q with
      | none => rfl
      | some blk =>
        obtain ⟨hbMem, hbSc, hbLo, hbHi, _⟩ := orbGainAt_spec hg
        exact False.elim (hnoGain blk hbMem hbSc (by omega) (by omega))
    have hspendNone : orbSpendAt sc q = none := by
      cases hs : orbSpendAt sc q with
      | none => rfl
      | some blk =>
        obtain ⟨hbMem, hbSc, hbLo, hbHi, _⟩ := orbSpendAt_spec hs
        exact False.elim (hnoSpend blk hbMem hbSc (by omega) (by omega))
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hng1 hng2 hng3 h6429a h6429b h6729a h6729b h6802a h6802b h6802c
    have hnotGate :
        !(sc == 6429 && q == 117) ∧ !(sc == 6429 && q == 144) ∧
        !(sc == 6729 && q == 80) ∧ !(sc == 6729 && q == 107) ∧
        !(sc == 6802 && q == 2157) ∧ !(sc == 6802 && q == 2158) ∧
        !(sc == 6802 && q == 2620) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng1 with h | ⟨h1 | h1, _⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng1 with h | ⟨_, h2 | h2⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng2 with h | ⟨h1 | h1, _⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng2 with h | ⟨_, h2 | h2⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng3 with h | ⟨h1 | h1, _⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng3 with h | ⟨h1 | h1, _⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
      · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        rcases hng3 with h | ⟨_, h2 | h2⟩
        · exact Or.inl h
        · exact Or.inr (by omega)
        · exact Or.inr (by omega)
    have hnotIntNext : isOrbInterior sc (q + 1) = false := by
      by_cases hlast : q + 1 = b + n
      · rwa [hlast]
      · cases hg' : orbGainAt sc (q + 1) with
        | some blk =>
          obtain ⟨hbMem, hbSc, hbLo, hbHi, _⟩ := orbGainAt_spec hg'
          exact False.elim (hnoGain blk hbMem hbSc (by omega) (by omega))
        | none =>
          cases hs' : orbSpendAt sc (q + 1) with
          | some blk =>
            obtain ⟨hbMem, hbSc, hbLo, hbHi, _⟩ := orbSpendAt_spec hs'
            exact False.elim (hnoSpend blk hbMem hbSc (by omega) (by omega))
          | none => exact orbNone_implies_not_interior hg' hs'
    have hedge : orbEdgeAllowed sc q sc (q + 1) = true := by
      simp only [orbEdgeAllowed, hnotIntNext, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · intro h; simp only [inSpendFuko, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
        rcases h with ⟨⟨rfl, hq1⟩, hq2⟩ | ⟨⟨rfl, hq1⟩, hq2⟩
        · by_cases hlast : q + 1 = b + n
          · have := hsfEnd (by simp only [inSpendFuko, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]; left; omega)
            simp only [inSpendFuko, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
            left
            rcases this with ⟨⟨_, _⟩, _⟩ | ⟨⟨hc, _⟩, _⟩
            · omega
            · cases hc
          · left
            rcases h6429a with (hc | hc) | hc
            · exact False.elim (hc rfl)
            · omega
            · omega
        · by_cases hlast : q + 1 = b + n
          · have := hsfEnd (by simp only [inSpendFuko, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]; right; omega)
            simp only [inSpendFuko, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
            right
            rcases this with ⟨⟨hc, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩
            · cases hc
            · omega
          · right
            rcases h6729a with (hc | hc) | hc
            · exact False.elim (hc rfl)
            · omega
            · omega
      · intro h; simp only [inSpendPos, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
        rcases h with ⟨⟨rfl, hq1⟩, hq2⟩ | ⟨⟨rfl, hq1⟩, hq2⟩
        · by_cases hlast : q + 1 = b + n
          · have := hspEnd (by simp only [inSpendPos, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]; left; omega)
            simp only [inSpendPos, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
            left
            rcases this with ⟨⟨_, _⟩, _⟩ | ⟨⟨hc, _⟩, _⟩
            · omega
            · cases hc
          · left
            rcases h6429b with (hc | hc) | hc
            · exact False.elim (hc rfl)
            · omega
            · omega
        · by_cases hlast : q + 1 = b + n
          · have := hspEnd (by simp only [inSpendPos, beq_self_eq_true, Bool.true_and, Bool.or_eq_true,
              Bool.and_eq_true, decide_eq_true_eq]; right; omega)
            simp only [inSpendPos, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
            right
            rcases this with ⟨⟨hc, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩
            · cases hc
            · omega
          · right
            rcases h6729b with (hc | hc) | hc
            · exact False.elim (hc rfl)
            · omega
            · omega
      · intro h; simp only [inWish33, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
        rcases h with ⟨⟨rfl, hq1⟩, hq2⟩
        by_cases hlast : q + 1 = b + n
        · have := hw33End (by simp only [inWish33, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; omega)
          simp only [inWish33, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at this
          exact ⟨⟨rfl, by omega⟩, by omega⟩
        · rcases h6802b with (hc | hc) | hc
          · exact False.elim (hc rfl)
          · exact ⟨⟨rfl, by omega⟩, by omega⟩
          · exact ⟨⟨rfl, by omega⟩, by omega⟩
      · intro h; simp only [inWishGuard, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
        rcases h with ⟨⟨rfl, hq1⟩, hq2⟩
        by_cases hlast : q + 1 = b + n
        · have := hwgEnd (by simp only [inWishGuard, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; omega)
          simp only [inWishGuard, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at this
          exact ⟨⟨rfl, by omega⟩, by omega⟩
        · rcases h6802a with (hc | hc) | hc
          · exact False.elim (hc rfl)
          · exact ⟨⟨rfl, by omega⟩, by omega⟩
          · exact ⟨⟨rfl, by omega⟩, by omega⟩
      · intro h; simp only [inWish10, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
        rcases h with ⟨⟨rfl, hq1⟩, hq2⟩
        by_cases hlast : q + 1 = b + n
        · have := hw10End (by simp only [inWish10, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; omega)
          simp only [inWish10, beq_self_eq_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq] at this
          exact ⟨⟨rfl, by omega⟩, by omega⟩
        · rcases h6802c with (hc | hc) | hc
          · exact False.elim (hc rfl)
          · exact ⟨⟨rfl, by omega⟩, by omega⟩
          · exact ⟨⟨rfl, by omega⟩, by omega⟩
    simp only [orbOpOk, hgainNone, hspendNone, orbOpOutsideBlock]
    simp only [Bool.not_eq_true'] at hnotGate
    simp only [hnotGate.1, hnotGate.2.1, hnotGate.2.2.1, hnotGate.2.2.2.1, hnotGate.2.2.2.2.1,
      hnotGate.2.2.2.2.2.1, hnotGate.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, hedge, Bool.true_and]
  · simp only [Bool.not_eq_true] at hsc
    exact orbOpNonOrb_implies_orbOpOk (op := .nar (some serial)) hsc rfl

private theorem checkSceneOrb_sound {p : Program} {c : Cursor} {ins : Instr}
    (passed : p.sceneList.all checkSceneOrb = true)
    (fetched : p.fetch c = some ins) :
    orbOpOk c.scene c.pc ins.op = true := by
  unfold Program.fetch at fetched
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at fetched
  | some sc =>
    have hmem := List.mem_of_find?_eq_some hs
    have hbeq := List.find?_some hs
    have hid : sc.id = c.scene := eq_of_beq hbeq
    have hsc := List.all_eq_true.mp passed sc hmem
    unfold checkSceneOrb at hsc
    split at hsc
    · have hres := checkCodeAt_sound hsc (orbNarOk_implies_opOk sc.id) (by simpa [hs] using fetched)
      simpa [hid] using hres
    · rename_i hns
      simp only [Bool.not_eq_true] at hns
      have hres := Code.checkExplicit_sound hsc (fun _ _ => rfl) (by simpa [hs] using fetched)
      rw [← hid]
      exact orbOpNonOrb_implies_orbOpOk hns hres

/-- Inductive invariant for Light Orb count `G[0]`, all 14 orb flags, and the Fuko wish spend flag `G[32]`. -/
structure OrbInv (s : State) : Prop where
  nonneg : 0 ≤ s.regs.read ⟨.g, 0⟩
  eq : s.regs.read ⟨.g, 0⟩ + orbPending s.cursor = flagSum orbFlags s.regs - s.regs.read ⟨.g, 32⟩
  atGainSet : ∀ b ∈ orbGainBlocks, s.cursor = some ⟨b.scene, b.testPc + 1⟩ → s.regs.read ⟨.g, b.flag⟩ = 0
  atSpendSet : ∀ b ∈ orbSpendBlocks, s.cursor = some ⟨b.scene, b.testPc + 1⟩ → s.regs.read ⟨.g, 32⟩ = 0
  spendReqFuko : s.regs.read ⟨.g, 32⟩ = 1 → s.regs.read ⟨.g, 2⟩ = 1
  wish33ReqSpend : s.regs.read ⟨.g, 33⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1
  wish10ReqSpend : s.regs.read ⟨.g, 10⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1
  atSpendSubNoWish : (s.cursor = some ⟨6429, 151⟩ ∨ s.cursor = some ⟨6729, 114⟩) →
    s.regs.read ⟨.g, 32⟩ = 1 ∧ s.regs.read ⟨.g, 33⟩ = 0 ∧ s.regs.read ⟨.g, 10⟩ = 0
  inSpendFukoOk : ∀ c, s.cursor = some c → inSpendFuko c.scene c.pc = true → s.regs.read ⟨.g, 2⟩ = 1
  inSpendPosOk : ∀ c, s.cursor = some c → inSpendPos c.scene c.pc = true → 0 < s.regs.read ⟨.g, 0⟩
  inWish33Ok : ∀ c, s.cursor = some c → inWish33 c.scene c.pc = true → s.regs.read ⟨.g, 32⟩ = 1
  inWishGuardOk : ∀ c, s.cursor = some c → inWishGuard c.scene c.pc = true →
    s.regs.read ⟨.g, 32⟩ = 0 → s.regs.read ⟨.f, 45⟩ = 1
  inWish10Ok : ∀ c, s.cursor = some c → inWish10 c.scene c.pc = true → s.regs.read ⟨.f, 45⟩ ≠ 1
  stackOk : ∀ c ∈ s.stack,
    isOrbStrictRegion c.scene c.pc = false ∧
    (inWishGuard c.scene c.pc = true → s.regs.read ⟨.g, 32⟩ = 0 → s.regs.read ⟨.f, 45⟩ = 1)

private theorem orbInv_title {p : Program} {s : State}
    (hmode : isOrbSlot p.mode = false) (hmode2 : p.mode ≠ ⟨.g, 2⟩)
    (hpend : orbPending s.cursor = 0)
    (h : OrbInv s) : OrbInv (title p s) := by
  have hne0 : (⟨.g, 0⟩ : Slot) ≠ p.mode := by intro e; rw [← e] at hmode; simp [isOrbSlot] at hmode
  have hne32 : (⟨.g, 32⟩ : Slot) ≠ p.mode := by intro e; rw [← e] at hmode; simp [isOrbSlot] at hmode
  have hne33 : (⟨.g, 33⟩ : Slot) ≠ p.mode := by intro e; rw [← e] at hmode; simp [isOrbSlot] at hmode
  have hne10 : (⟨.g, 10⟩ : Slot) ≠ p.mode := by intro e; rw [← e] at hmode; simp [isOrbSlot] at hmode
  have hne2 : (⟨.g, 2⟩ : Slot) ≠ p.mode := Ne.symm hmode2
  have hneOrbs : ∀ f ∈ orbFlags, p.mode ≠ ⟨.g, f⟩ := by
    intro f hf e; rw [e] at hmode
    have horb : ∀ x ∈ orbFlags, isOrbSlot ⟨.g, x⟩ = true := by decide
    have := horb f hf; rw [hmode] at this; contradiction
  have h0 : (title p s).regs.read ⟨.g, 0⟩ = s.regs.read ⟨.g, 0⟩ := by
    simp [title, titleUpdate_read_ne hne0, Store.read_persistent]
  have h32 : (title p s).regs.read ⟨.g, 32⟩ = s.regs.read ⟨.g, 32⟩ := by
    simp [title, titleUpdate_read_ne hne32, Store.read_persistent]
  have h33 : (title p s).regs.read ⟨.g, 33⟩ = s.regs.read ⟨.g, 33⟩ := by
    simp [title, titleUpdate_read_ne hne33, Store.read_persistent]
  have h10 : (title p s).regs.read ⟨.g, 10⟩ = s.regs.read ⟨.g, 10⟩ := by
    simp [title, titleUpdate_read_ne hne10, Store.read_persistent]
  have h2 : (title p s).regs.read ⟨.g, 2⟩ = s.regs.read ⟨.g, 2⟩ := by
    simp [title, titleUpdate_read_ne hne2, Store.read_persistent]
  have hsum : flagSum orbFlags (title p s).regs = flagSum orbFlags s.regs := by
    unfold title; dsimp only; rw [flagSum_titleUpdate hneOrbs, flagSum_persistent]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact h.nonneg
  · have heq := h.eq; rw [hpend, Int.add_zero] at heq
    rw [h0, hsum, h32, ← heq]
    have htc : (title p s).cursor = none := rfl
    rw [htc]
    exact Int.add_zero _
  · intro _ _ hc; cases hc
  · intro _ _ hc; cases hc
  · intro h1; rw [h2]; exact h.spendReqFuko (by rwa [← h32])
  · intro h1; rw [h32]; exact h.wish33ReqSpend (by rwa [← h33])
  · intro h1; rw [h32]; exact h.wish10ReqSpend (by rwa [← h10])
  · rintro (hc | hc) <;> cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc

private theorem orbInv_outside_step {s : State} {cur : Cursor} {stk : List Cursor}
    {regs : Store} {sys : Bool}
    (hcurOut : isOrbInterior cur.scene cur.pc = false)
    (hprevPend : orbPending s.cursor = 0)
    (h0 : regs.read ⟨.g, 0⟩ = s.regs.read ⟨.g, 0⟩)
    (h32 : regs.read ⟨.g, 32⟩ = s.regs.read ⟨.g, 32⟩)
    (h33 : regs.read ⟨.g, 33⟩ = s.regs.read ⟨.g, 33⟩)
    (h10 : regs.read ⟨.g, 10⟩ = s.regs.read ⟨.g, 10⟩)
    (h2 : regs.read ⟨.g, 2⟩ = s.regs.read ⟨.g, 2⟩)
    (hsum : flagSum orbFlags regs = flagSum orbFlags s.regs)
    (hsf : inSpendFuko cur.scene cur.pc = true → regs.read ⟨.g, 2⟩ = 1)
    (hsp : inSpendPos cur.scene cur.pc = true → 0 < regs.read ⟨.g, 0⟩)
    (hw33 : inWish33 cur.scene cur.pc = true → regs.read ⟨.g, 32⟩ = 1)
    (hwg : inWishGuard cur.scene cur.pc = true → regs.read ⟨.g, 32⟩ = 0 → regs.read ⟨.f, 45⟩ = 1)
    (hw10 : inWish10 cur.scene cur.pc = true → regs.read ⟨.f, 45⟩ ≠ 1)
    (hstk : ∀ c ∈ stk, isOrbStrictRegion c.scene c.pc = false ∧
      (inWishGuard c.scene c.pc = true → regs.read ⟨.g, 32⟩ = 0 → regs.read ⟨.f, 45⟩ = 1))
    (h : OrbInv s) :
    OrbInv { s with cursor := some cur, stack := stk, regs := regs, syscomEnabled := sys } := by
  obtain ⟨hpend0, hneG, hneS, hne6429, hne6729⟩ := not_orbInterior_implies hcurOut
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstk⟩
  · rw [h0]; exact h.nonneg
  · have heq := h.eq; rw [hprevPend, Int.add_zero] at heq
    simp only [hpend0, Int.add_zero, h0, hsum, h32, heq]
  · intro b hb hc; simp only [Option.some.injEq] at hc; exact False.elim (hneG b hb hc)
  · intro b hb hc; simp only [Option.some.injEq] at hc; exact False.elim (hneS b hb hc)
  · intro h1; rw [h2]; exact h.spendReqFuko (by rwa [← h32])
  · intro h1; rw [h32]; exact h.wish33ReqSpend (by rwa [← h33])
  · intro h1; rw [h32]; exact h.wish10ReqSpend (by rwa [← h10])
  · rintro (hc | hc) <;> simp only [Option.some.injEq] at hc
    · exact False.elim (hne6429 hc)
    · exact False.elim (hne6729 hc)
  · intro c' hc'; simp only [Option.some.injEq] at hc'; subst hc'; exact hsf
  · intro c' hc'; simp only [Option.some.injEq] at hc'; subst hc'; exact hsp
  · intro c' hc'; simp only [Option.some.injEq] at hc'; subst hc'; exact hw33
  · intro c' hc'; simp only [Option.some.injEq] at hc'; subst hc'; exact hwg
  · intro c' hc'; simp only [Option.some.injEq] at hc'; subst hc'; exact hw10

private theorem orb_step {p : Program} {names : NameMode} {s t : State}
    (hok : checkLightOrbs p = true)
    (hreach : Reachable p {names} s)
    (step : Step p s t) (h : OrbInv s) : OrbInv t := by
  simp only [checkLightOrbs, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨hmono, hmode⟩, hentries⟩, hprog⟩ := hok
  have hmode2 : p.mode ≠ ⟨.g, 2⟩ := by
    have hmon := hmono
    simp only [checkMonotone, Bool.and_eq_true, Bool.not_eq_true'] at hmon
    intro e; rw [e] at hmon; simp [isMonotoneSlot] at hmon
  have hbin32 : s.regs.read ⟨.g, 32⟩ = 0 ∨ s.regs.read ⟨.g, 32⟩ = 1 :=
    (checkMonotone_sound hmono).2 names hreach ⟨.g, 32⟩ (by decide)
  obtain ⟨a, ha⟩ := step
  cases cur : s.cursor with
  | none =>
    simp only [transition, cur, enterTitle, Option.bind_eq_bind] at ha
    cases a <;> try contradiction
    rename_i i
    cases he : p.entries[i]? with
    | none => simp [he] at ha
    | some e =>
      simp only [he, Option.bind, guard, Option.pure_def] at ha
      by_cases hg : (e.guard.eval s.regs != 0) = true
      · simp only [hg, ↓reduceIte] at ha
        cases ha
        have heOut : isOrbAnyGuarded e.scene 0 = false := by
          have hall := Array.all_eq_true_iff_forall_mem.mp hentries e (Array.mem_of_getElem? he)
          simpa using hall
        simp only [isOrbAnyGuarded, isOrbStrictRegion, Bool.or_eq_false_iff] at heOut
        exact orbInv_outside_step heOut.1.1.1.1.1 (by rw [cur]; rfl)
          (Store.read_persistent s.regs 0) (Store.read_persistent s.regs 32)
          (Store.read_persistent s.regs 33) (Store.read_persistent s.regs 10)
          (Store.read_persistent s.regs 2) (flagSum_persistent orbFlags s.regs)
          (by simp [heOut.1.1.1.1.2]) (by simp [heOut.1.1.1.2]) (by simp [heOut.1.1.2])
          (by simp [heOut.2]) (by simp [heOut.1.2]) (fun _ hc => by cases hc) h
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, failure] at ha; contradiction
  | some c =>
    cases hf : p.fetch c with
    | none => simp [transition, cur, hf] at ha
    | some ins =>
      have hop : orbOpOk c.scene c.pc ins.op = true := checkSceneOrb_sound hprog hf
      have hexec : execute p s c ins.op a = some t := by simpa [transition, cur, hf] using ha
      rw [orbOpOk] at hop
      cases hgb : orbGainAt c.scene c.pc with
      | some b =>
        obtain ⟨hbMem, hbSc, hbLo, hbHi, hflMem, hlen2, hpendMid, hpend0, hpend1, hpendEnd,
          hpendSkip, hnotPos, h33Win, h10Win, hEndWin, hSkipWin, hEndNotG, hSkipNotG,
          hEndNotS, hSkipNotS, hMidNotG, hMidNotS, hUniqG, hNotSpendSc, hWinConst⟩ := orbGainAt_spec hgb
        simp only [hgb] at hop
        have hne0 : (⟨.g, 0⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by
          intro e; have hidx : 0 = b.flag := by injection e
          rw [← hidx] at hflMem; exact absurd hflMem (by decide)
        have hne32 : (⟨.g, 32⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by
          intro e; have hidx : 32 = b.flag := by injection e
          rw [← hidx] at hflMem; exact absurd hflMem (by decide)
        have hne2 : (⟨.g, 2⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by
          intro e; have hidx : 2 = b.flag := by injection e
          rw [← hidx] at hflMem; exact absurd hflMem (by decide)
        have hneF45 : (⟨.f, 45⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by intro e; cases e
        have hnotSf : inSpendFuko b.scene c.pc = false := by
          simp [inSpendFuko, hNotSpendSc.1, hNotSpendSc.2]
        have hnotSp : inSpendPos b.scene c.pc = false := by
          simp [inSpendPos, hNotSpendSc.1, hNotSpendSc.2]
        by_cases h0 : c.pc = b.testPc
        · -- PC = b.testPc: .test (G[b.flag] == 0) b.skipTo
          simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
          rw [hop] at hexec
          cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
          cases hexec
          have hcur0 : s.cursor = some ⟨b.scene, b.testPc⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm h0)
          have heq := h.eq; rw [hcur0, hpend0, Int.add_zero] at heq
          split
          · rename_i htrue
            have hfl0 : s.regs.read ⟨.g, b.flag⟩ = 0 := Decidable.byContradiction fun hne => by
              simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at htrue
              have : (s.regs.read ⟨.g, b.flag⟩ == 0) = false := beq_false_of_ne hne
              simp [this] at htrue
            have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 1⟩ :=
              cursor_eq hbSc.symm (by dsimp; omega)
            have hw1 := hWinConst (b.testPc + 1) (by omega) (by omega)
            refine ⟨h.nonneg, ?_, ?_, ?_, h.spendReqFuko, h.wish33ReqSpend, h.wish10ReqSpend,
              ?_, ?_, ?_, ?_, ?_, ?_, h.stackOk⟩
            · simp [hnext, hpend1, heq]
            · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
              have hbe := hUniqG b' hb' hc'; subst hbe; exact hfl0
            · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
              exact False.elim (hMidNotS b' hb' (b.testPc + 1) (by omega) (by omega) hc')
            · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
              · exact False.elim (hNotSpendSc.1 hc'.1)
              · exact False.elim (hNotSpendSc.2 hc'.1)
            · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [inSpendFuko, hNotSpendSc.1, hNotSpendSc.2] at hsf
            · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [inSpendPos, hNotSpendSc.1, hNotSpendSc.2] at hsp
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              exact h.inWish33Ok _ hcur0 (by rwa [← hw1.1])
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              exact h.inWishGuardOk _ hcur0 (by rwa [← hw1.2.1])
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              exact h.inWish10Ok _ hcur0 (by rwa [← hw1.2.2])
          · have hnext : ({ c with pc := b.skipTo } : Cursor) = ⟨b.scene, b.skipTo⟩ :=
              cursor_eq hbSc.symm rfl
            refine ⟨h.nonneg, ?_, ?_, ?_, h.spendReqFuko, h.wish33ReqSpend, h.wish10ReqSpend,
              ?_, ?_, ?_, ?_, ?_, ?_, h.stackOk⟩
            · simp [hnext, hpendSkip, heq]
            · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
              exact False.elim (hSkipNotG b' hb' hc')
            · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
              exact False.elim (hSkipNotS b' hb' hc')
            · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
              · exact False.elim (hNotSpendSc.1 hc'.1)
              · exact False.elim (hNotSpendSc.2 hc'.1)
            · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [hSkipWin.1] at hsf
            · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [hSkipWin.2.1] at hsp
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [hSkipWin.2.2.1] at hw
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              exact h.inWishGuardOk _ hcur0 (hSkipWin.2.2.2.1 hw)
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [hSkipWin.2.2.2.2] at hw
        · by_cases h1 : c.pc = b.testPc + 1
          · -- PC = b.testPc + 1: .set G[b.flag] 1
            have hne0' : (c.pc == b.testPc) = false := beq_false_of_ne h0
            simp only [hne0', Bool.false_eq_true, ↓reduceIte] at hop
            simp only [h1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
            rw [hop] at hexec
            cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
            cases hexec
            have hcur1 : s.cursor = some ⟨b.scene, b.testPc + 1⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm h1)
            have hfl0 : s.regs.read ⟨.g, b.flag⟩ = 0 := h.atGainSet b hbMem hcur1
            have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 2⟩ :=
              cursor_eq hbSc.symm (by dsimp; omega)
            have hpend2 : orbPending (some ⟨b.scene, b.testPc + 2⟩) = 1 := hpendMid (b.testPc + 2) (by omega) (by omega)
            have heq := h.eq; rw [hcur1, hpend1, Int.add_zero] at heq
            have hsum' : flagSum orbFlags (s.regs.write ⟨.g, b.flag⟩ 1) = flagSum orbFlags s.regs + 1 := by
              rw [flagSum_write_mem orbFlags_nodup hflMem, hfl0]; omega
            have hw1 := hWinConst (b.testPc + 1) (by omega) (by omega)
            have hw2 := hWinConst (b.testPc + 2) (by omega) (by omega)
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [Expr.eval, Store.read_write, hne0, ↓reduceIte]; exact h.nonneg
            · simp only [hnext, hpend2, Expr.eval, Store.read_write, hne0, hne32, ↓reduceIte, hsum']
              omega
            · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
              exact False.elim (hMidNotG b' hb' (b.testPc + 2) (by omega) (by omega) hc')
            · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
              exact False.elim (hMidNotS b' hb' (b.testPc + 2) (by omega) (by omega) hc')
            · intro h32'; simp only [Expr.eval, Store.read_write, hne32, hne2, ↓reduceIte] at h32' ⊢
              exact h.spendReqFuko h32'
            · intro h33'
              simp only [Expr.eval, Store.read_write, hne32, ↓reduceIte] at h33' ⊢
              by_cases hfl33 : b.flag = 33
              · exact h.inWish33Ok _ hcur1 (h33Win hfl33)
              · have hne33 : (⟨.g, 33⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by intro e; apply hfl33; injection e; symm; assumption
                simp only [hne33, ↓reduceIte] at h33'
                exact h.wish33ReqSpend h33'
            · intro h10'
              simp only [Expr.eval, Store.read_write, hne32, ↓reduceIte] at h10' ⊢
              by_cases hfl10 : b.flag = 10
              · obtain ⟨hw10', hwg'⟩ := h10Win hfl10
                have hnf45 := h.inWish10Ok _ hcur1 hw10'
                have himp := h.inWishGuardOk _ hcur1 hwg'
                rcases hbin32 with h32z | h32o
                · exact False.elim (hnf45 (himp h32z))
                · exact h32o
              · have hne10 : (⟨.g, 10⟩ : Slot) ≠ ⟨.g, b.flag⟩ := by intro e; apply hfl10; injection e; symm; assumption
                simp only [hne10, ↓reduceIte] at h10'
                exact h.wish10ReqSpend h10'
            · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
              · exact False.elim (hNotSpendSc.1 hc'.1)
              · exact False.elim (hNotSpendSc.2 hc'.1)
            · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [inSpendFuko, hNotSpendSc.1, hNotSpendSc.2] at hsf
            · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp [inSpendPos, hNotSpendSc.1, hNotSpendSc.2] at hsp
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp only [Expr.eval, Store.read_write, hne32, ↓reduceIte]
              exact h.inWish33Ok _ hcur1 (by rw [hw1.1, ← hw2.1]; exact hw)
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp only [Expr.eval, Store.read_write, hne32, hneF45, ↓reduceIte]
              exact h.inWishGuardOk _ hcur1 (by rw [hw1.2.1, ← hw2.2.1]; exact hw)
            · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
              simp only [Expr.eval, Store.read_write, hneF45, ↓reduceIte]
              exact h.inWish10Ok _ hcur1 (by rw [hw1.2.2, ← hw2.2.2]; exact hw)
            · intro x hx
              have hxs := h.stackOk x hx
              refine ⟨hxs.1, fun hwg => ?_⟩
              simp only [Expr.eval, Store.read_write, hne32, hneF45, ↓reduceIte]
              exact hxs.2 hwg
          · by_cases hlt : c.pc < b.addPc
            · -- Intermediate PC inside nested achievement block: b.testPc + 2 ≤ c.pc < b.addPc
              have hne0' : (c.pc == b.testPc) = false := beq_false_of_ne h0
              have hne1' : (c.pc == b.testPc + 1) = false := beq_false_of_ne h1
              simp only [hne0', hne1', hlt, Bool.false_eq_true, ↓reduceIte] at hop
              have hge2 : b.testPc + 2 ≤ c.pc := by omega
              have hcurM : s.cursor = some ⟨b.scene, c.pc⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm rfl)
              have hpendC : orbPending s.cursor = 1 := by rw [hcurM]; exact hpendMid c.pc hge2 (by omega)
              have heq := h.eq; rw [hpendC] at heq
              have hwC := hWinConst c.pc (by omega) (by omega)
              cases hop_case : ins.op <;> simp only [hop_case] at hop <;> try contradiction
              · -- .set dst e (non-orb, non-F45)
                rename_i dst e
                simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hop
                obtain ⟨hnotOrb, hneF45'⟩ := hop
                rw [hop_case] at hexec
                cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec
                have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, c.pc + 1⟩ :=
                  cursor_eq hbSc.symm rfl
                have hpendN : orbPending (some ⟨b.scene, c.pc + 1⟩) = 1 := hpendMid (c.pc + 1) (by omega) (by omega)
                have hwN := hWinConst (c.pc + 1) (by omega) (by omega)
                have hne0d : (⟨.g, 0⟩ : Slot) ≠ dst := by intro he; rw [← he] at hnotOrb; simp [isOrbSlot] at hnotOrb
                have hne32d : (⟨.g, 32⟩ : Slot) ≠ dst := by intro he; rw [← he] at hnotOrb; simp [isOrbSlot] at hnotOrb
                have hne33d : (⟨.g, 33⟩ : Slot) ≠ dst := by intro he; rw [← he] at hnotOrb; simp [isOrbSlot] at hnotOrb
                have hne10d : (⟨.g, 10⟩ : Slot) ≠ dst := by intro he; rw [← he] at hnotOrb; simp [isOrbSlot] at hnotOrb
                have hneF45d : (⟨.f, 45⟩ : Slot) ≠ dst := Ne.symm hneF45'
                have hsum' : flagSum orbFlags (s.regs.write dst (e.eval s.regs)) = flagSum orbFlags s.regs :=
                  flagSum_write_of_not_mem fun f hf' he => by
                    rw [he] at hnotOrb
                    have horb : ∀ x ∈ orbFlags, isOrbSlot ⟨.g, x⟩ = true := by decide
                    have := horb f hf'; rw [hnotOrb] at this; contradiction
                have h2mono : s.regs.read ⟨.g, 2⟩ = 1 → (s.regs.write dst (e.eval s.regs)).read ⟨.g, 2⟩ = 1 := by
                  intro h2o
                  by_cases h2d : (⟨.g, 2⟩ : Slot) = dst
                  · have hstep2 : Step p s { s with cursor := some { c with pc := c.pc + 1 }, regs := s.regs.write dst (e.eval s.regs) } :=
                      ⟨.advance, by simp [transition, cur, hf, hop_case, execute]⟩
                    rcases monotone_step_preserve hmono (by decide : isMonotoneSlot ⟨.g, 2⟩ = true) hstep2 with heq2 | heq1
                    · rwa [heq2]
                    · exact heq1
                  · simp [Store.read_write, h2d, h2o]
                refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · simp only [Store.read_write, hne0d, ↓reduceIte]; exact h.nonneg
                · simp only [hnext, hpendN, Store.read_write, hne0d, hne32d, ↓reduceIte, hsum', heq]
                · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                  exact False.elim (hMidNotG b' hb' (c.pc + 1) (by omega) (by omega) hc')
                · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                  exact False.elim (hMidNotS b' hb' (c.pc + 1) (by omega) (by omega) hc')
                · intro h32'; simp only [Store.read_write, hne32d, ↓reduceIte] at h32'
                  exact h2mono (h.spendReqFuko h32')
                · intro h33'; simp only [Store.read_write, hne32d, hne33d, ↓reduceIte] at h33' ⊢
                  exact h.wish33ReqSpend h33'
                · intro h10'; simp only [Store.read_write, hne32d, hne10d, ↓reduceIte] at h10' ⊢
                  exact h.wish10ReqSpend h10'
                · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                  · exact False.elim (hNotSpendSc.1 hc'.1)
                  · exact False.elim (hNotSpendSc.2 hc'.1)
                · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                  simp [inSpendFuko, hNotSpendSc.1, hNotSpendSc.2] at hsf
                · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                  simp [inSpendPos, hNotSpendSc.1, hNotSpendSc.2] at hsp
                · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                  simp only [Store.read_write, hne32d, ↓reduceIte]
                  exact h.inWish33Ok _ hcurM (by rw [hwC.1, ← hwN.1]; exact hw)
                · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                  simp only [Store.read_write, hne32d, hneF45d, ↓reduceIte]
                  exact h.inWishGuardOk _ hcurM (by rw [hwC.2.1, ← hwN.2.1]; exact hw)
                · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                  simp only [Store.read_write, hneF45d, ↓reduceIte]
                  exact h.inWish10Ok _ hcurM (by rw [hwC.2.2, ← hwN.2.2]; exact hw)
                · intro x hx
                  have hxs := h.stackOk x hx
                  refine ⟨hxs.1, fun hwg => ?_⟩
                  simp only [Store.read_write, hne32d, hneF45d, ↓reduceIte]
                  exact hxs.2 hwg
              · -- .test cond dst (stays within [b.testPc + 2 .. b.addPc])
                rename_i cond dst
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hop
                obtain ⟨hdstLo, hdstHi⟩ := hop
                rw [hop_case] at hexec
                cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec
                split
                · have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, c.pc + 1⟩ :=
                    cursor_eq hbSc.symm rfl
                  have hpendN : orbPending (some ⟨b.scene, c.pc + 1⟩) = 1 := hpendMid (c.pc + 1) (by omega) (by omega)
                  have hwN := hWinConst (c.pc + 1) (by omega) (by omega)
                  refine ⟨h.nonneg, ?_, ?_, ?_, h.spendReqFuko, h.wish33ReqSpend, h.wish10ReqSpend,
                    ?_, ?_, ?_, ?_, ?_, ?_, h.stackOk⟩
                  · simp [hnext, hpendN, heq]
                  · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                    exact False.elim (hMidNotG b' hb' (c.pc + 1) (by omega) (by omega) hc')
                  · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                    exact False.elim (hMidNotS b' hb' (c.pc + 1) (by omega) (by omega) hc')
                  · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                    · exact False.elim (hNotSpendSc.1 hc'.1)
                    · exact False.elim (hNotSpendSc.2 hc'.1)
                  · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    simp [inSpendFuko, hNotSpendSc.1, hNotSpendSc.2] at hsf
                  · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    simp [inSpendPos, hNotSpendSc.1, hNotSpendSc.2] at hsp
                  · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    exact h.inWish33Ok _ hcurM (by rw [hwC.1, ← hwN.1]; exact hw)
                  · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    exact h.inWishGuardOk _ hcurM (by rw [hwC.2.1, ← hwN.2.1]; exact hw)
                  · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    exact h.inWish10Ok _ hcurM (by rw [hwC.2.2, ← hwN.2.2]; exact hw)
                · have hnext : ({ c with pc := dst } : Cursor) = ⟨b.scene, dst⟩ :=
                    cursor_eq hbSc.symm rfl
                  have hpendN : orbPending (some ⟨b.scene, dst⟩) = 1 := hpendMid dst hdstLo hdstHi
                  have hwN := hWinConst dst (by omega) hdstHi
                  refine ⟨h.nonneg, ?_, ?_, ?_, h.spendReqFuko, h.wish33ReqSpend, h.wish10ReqSpend,
                    ?_, ?_, ?_, ?_, ?_, ?_, h.stackOk⟩
                  · simp [hnext, hpendN, heq]
                  · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                    exact False.elim (hMidNotG b' hb' dst hdstLo hdstHi hc')
                  · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                    exact False.elim (hMidNotS b' hb' dst (by omega) hdstHi hc')
                  · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                    · exact False.elim (hNotSpendSc.1 hc'.1)
                    · exact False.elim (hNotSpendSc.2 hc'.1)
                  · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    simp [inSpendFuko, hNotSpendSc.1, hNotSpendSc.2] at hsf
                  · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    simp [inSpendPos, hNotSpendSc.1, hNotSpendSc.2] at hsp
                  · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    exact h.inWish33Ok _ hcurM (by rw [hwC.1, ← hwN.1]; exact hw)
                  · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    exact h.inWishGuardOk _ hcurM (by rw [hwC.2.1, ← hwN.2.1]; exact hw)
                  · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                    exact h.inWish10Ok _ hcurM (by rw [hwC.2.2, ← hwN.2.2]; exact hw)
            · -- PC = b.addPc: .set G[0] (G[0] + 1)
              have hadd : c.pc = b.addPc := by omega
              have hne0' : (c.pc == b.testPc) = false := beq_false_of_ne h0
              have hne1' : (c.pc == b.testPc + 1) = false := beq_false_of_ne h1
              simp only [hne0', hne1', hlt, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hop
              rw [hop] at hexec
              cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
              cases hexec
              have hcurA : s.cursor = some ⟨b.scene, b.addPc⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm hadd)
              have hpendA : orbPending s.cursor = 1 := by rw [hcurA]; exact hpendMid b.addPc hlen2 (Nat.le_refl _)
              have heq := h.eq; rw [hpendA] at heq
              have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.addPc + 1⟩ :=
                cursor_eq hbSc.symm (by dsimp; omega)
              have hsum' : flagSum orbFlags (s.regs.write ⟨.g, 0⟩ (s.regs.read ⟨.g, 0⟩ + 1)) = flagSum orbFlags s.regs :=
                flagSum_write_of_not_mem fun f hf' e => by
                  have hidx : 0 = f := by injection e
                  rw [← hidx] at hf'; exact absurd hf' (by decide)
              have hne32' : (⟨.g, 32⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hne33' : (⟨.g, 33⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hne10' : (⟨.g, 10⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hne2' : (⟨.g, 2⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hneF45' : (⟨.f, 45⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [Expr.eval, Store.read_write, ↓reduceIte]; have := h.nonneg; omega
              · simp only [hnext, hpendEnd, Int.add_zero, Expr.eval, Store.read_write, hne32', ↓reduceIte]
                rw [hsum']; omega
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                exact False.elim (hEndNotG b' hb' hc')
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq] at hc'
                exact False.elim (hEndNotS b' hb' hc')
              · intro h32; simp only [Expr.eval, Store.read_write, hne32', hne2', ↓reduceIte] at h32 ⊢
                exact h.spendReqFuko h32
              · intro h33; simp only [Expr.eval, Store.read_write, hne32', hne33', ↓reduceIte] at h33 ⊢
                exact h.wish33ReqSpend h33
              · intro h10; simp only [Expr.eval, Store.read_write, hne32', hne10', ↓reduceIte] at h10 ⊢
                exact h.wish10ReqSpend h10
              · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                · exact False.elim (hNotSpendSc.1 hc'.1)
                · exact False.elim (hNotSpendSc.2 hc'.1)
              · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [hEndWin.1] at hsf
              · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [hEndWin.2.1] at hsp
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp only [Expr.eval, Store.read_write, hne32', ↓reduceIte]
                exact h.inWish33Ok _ hcurA (hEndWin.2.2.1 hw)
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp only [Expr.eval, Store.read_write, hne32', hneF45', ↓reduceIte]
                exact h.inWishGuardOk _ hcurA (hEndWin.2.2.2.1 hw)
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp only [Expr.eval, Store.read_write, hneF45', ↓reduceIte]
                exact h.inWish10Ok _ hcurA (hEndWin.2.2.2.2 hw)
              · intro x hx
                have hxs := h.stackOk x hx
                refine ⟨hxs.1, fun hwg => ?_⟩
                simp only [Expr.eval, Store.read_write, hne32', hneF45', ↓reduceIte]
                exact hxs.2 hwg
      | none =>
        simp only [hgb] at hop
        cases hsb : orbSpendAt c.scene c.pc with
        | some b =>
          obtain ⟨hbMem, hbSc, hbLo, hbHi, hsub2, hpend0, hpend1, hpendSub, hpendEnd, hpendSkip,
            hsf1, hsp1, hsfSub, hspSub, hsfEnd, hspEnd, hsfSkip, hspSkip, hw33f, hwgf, hw10f, hscCase⟩ :=
            orbSpendAt_spec hsb
          simp only [hsb] at hop
          have hnotWishSc : b.scene ≠ 6802 := by rcases hscCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
          have hnotGainSc : ∀ b' ∈ orbGainBlocks, b'.scene ≠ b.scene := by
            have hall : ∀ g ∈ orbGainBlocks, g.scene ≠ 6429 ∧ g.scene ≠ 6729 := by decide
            intro b' hb'
            rcases hscCase with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · rw [h1]; exact (hall b' hb').1
            · rw [h1]; exact (hall b' hb').2
          by_cases h0 : c.pc = b.testPc
          · -- PC = b.testPc: .test (G[32] == 0) b.skipTo
            simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
            rw [hop] at hexec
            cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
            cases hexec
            have hcur0 : s.cursor = some ⟨b.scene, b.testPc⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm h0)
            have heq := h.eq; rw [hcur0, hpend0, Int.add_zero] at heq
            have hsf0 : inSpendFuko b.scene b.testPc = true := by
              rcases hscCase with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> (simp [inSpendFuko, h1]; omega)
            have hsp0 : inSpendPos b.scene b.testPc = true := by
              rcases hscCase with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> (simp [inSpendPos, h1]; omega)
            split
            · rename_i htrue
              have h32z : s.regs.read ⟨.g, 32⟩ = 0 := Decidable.byContradiction fun hne => by
                simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at htrue
                have : (s.regs.read ⟨.g, 32⟩ == 0) = false := beq_false_of_ne hne
                simp [this] at htrue
              have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.testPc + 1⟩ :=
                cursor_eq hbSc.symm (by dsimp; omega)
              refine ⟨h.nonneg, ?_, ?_, ?_, h.spendReqFuko, h.wish33ReqSpend, h.wish10ReqSpend,
                ?_, ?_, ?_, ?_, ?_, ?_, h.stackOk⟩
              · simp [hnext, hpend1, heq]
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                exact False.elim (hnotGainSc b' hb' hc'.1.symm)
              · intro _ _ _; exact h32z
              · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc' <;>
                  (rcases hscCase with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> omega)
              · intro c' hc' _; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                exact h.inSpendFukoOk _ hcur0 hsf0
              · intro c' hc' _; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                exact h.inSpendPosOk _ hcur0 hsp0
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish33, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWishGuard, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish10, hnotWishSc] at hw
            · have hnext : ({ c with pc := b.skipTo } : Cursor) = ⟨b.scene, b.skipTo⟩ :=
                cursor_eq hbSc.symm rfl
              refine ⟨h.nonneg, ?_, ?_, ?_, h.spendReqFuko, h.wish33ReqSpend, h.wish10ReqSpend,
                ?_, ?_, ?_, ?_, ?_, ?_, h.stackOk⟩
              · simp [hnext, hpendSkip, heq]
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                exact False.elim (hnotGainSc b' hb' hc'.1.symm)
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                simp only [orbSpendBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb'
                rcases hb' with rfl | rfl <;> (dsimp only at hc'; rcases hscCase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega)
              · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc' <;>
                  (rcases hscCase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> omega)
              · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [hsfSkip] at hsf
              · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [hspSkip] at hsp
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish33, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWishGuard, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish10, hnotWishSc] at hw
          · by_cases h1 : c.pc = b.testPc + 1
            · -- PC = b.testPc + 1: .set G[32] 1
              have hne0' : (c.pc == b.testPc) = false := beq_false_of_ne h0
              simp only [hne0', Bool.false_eq_true, ↓reduceIte] at hop
              simp only [h1, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
              rw [hop] at hexec
              cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
              cases hexec
              have hcur1 : s.cursor = some ⟨b.scene, b.testPc + 1⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm h1)
              have h32z : s.regs.read ⟨.g, 32⟩ = 0 := h.atSpendSet b hbMem hcur1
              have h2o : s.regs.read ⟨.g, 2⟩ = 1 := h.inSpendFukoOk _ hcur1 hsf1
              have h0pos : 0 < s.regs.read ⟨.g, 0⟩ := h.inSpendPosOk _ hcur1 hsp1
              have h33z : s.regs.read ⟨.g, 33⟩ = 0 := by
                rcases (checkMonotone_sound hmono).2 names hreach ⟨.g, 33⟩ (by decide) with hz | ho
                · exact hz
                · have := h.wish33ReqSpend ho; omega
              have h10z : s.regs.read ⟨.g, 10⟩ = 0 := by
                rcases (checkMonotone_sound hmono).2 names hreach ⟨.g, 10⟩ (by decide) with hz | ho
                · exact hz
                · have := h.wish10ReqSpend ho; omega
              have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.subPc⟩ :=
                cursor_eq hbSc.symm (by dsimp; omega)
              have heq := h.eq; rw [hcur1, hpend1, Int.add_zero] at heq
              have hsum' : flagSum orbFlags (s.regs.write ⟨.g, 32⟩ 1) = flagSum orbFlags s.regs :=
                flagSum_write_of_not_mem fun f hf' e => by cases e; exact absurd hf' (by decide)
              have hne0s : (⟨.g, 0⟩ : Slot) ≠ ⟨.g, 32⟩ := by decide
              have hne2s : (⟨.g, 2⟩ : Slot) ≠ ⟨.g, 32⟩ := by decide
              have hne33s : (⟨.g, 33⟩ : Slot) ≠ ⟨.g, 32⟩ := by decide
              have hne10s : (⟨.g, 10⟩ : Slot) ≠ ⟨.g, 32⟩ := by decide
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [Expr.eval, Store.read_write, hne0s, ↓reduceIte]; exact h.nonneg
              · simp only [hnext, hpendSub, Expr.eval, Store.read_write, hne0s, ↓reduceIte, hsum']
                omega
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                exact False.elim (hnotGainSc b' hb' hc'.1.symm)
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                simp only [orbSpendBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb'
                rcases hb' with rfl | rfl <;> (dsimp only at hc'; rcases hscCase with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> omega)
              · intro _; simp [Expr.eval, Store.read_write, hne2s, h2o]
              · intro _; simp [Expr.eval, Store.read_write]
              · intro _; simp [Expr.eval, Store.read_write]
              · intro _; simp [Expr.eval, Store.read_write, hne33s, hne10s, h33z, h10z]
              · intro _ _ _; simp [Expr.eval, Store.read_write, hne2s, h2o]
              · intro _ _ _; simp [Expr.eval, Store.read_write, hne0s, h0pos]
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish33, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWishGuard, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish10, hnotWishSc] at hw
              · intro x hx
                refine ⟨(h.stackOk x hx).1, fun _ h32z' => ?_⟩
                simp [Expr.eval, Store.read_write] at h32z'
            · -- PC = b.subPc: .set G[0] (G[0] - 1)
              have hsub : c.pc = b.subPc := by omega
              have hne0' : (c.pc == b.testPc) = false := beq_false_of_ne h0
              have hne1' : (c.pc == b.testPc + 1) = false := beq_false_of_ne h1
              simp only [hne0', hne1', Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hop
              rw [hop] at hexec
              cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
              cases hexec
              have hcurS : s.cursor = some ⟨b.scene, b.subPc⟩ := cur ▸ congrArg some (cursor_eq hbSc.symm hsub)
              have h0pos : 0 < s.regs.read ⟨.g, 0⟩ := h.inSpendPosOk _ hcurS hspSub
              have heq := h.eq; rw [hcurS, hpendSub] at heq
              have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨b.scene, b.subPc + 1⟩ :=
                cursor_eq hbSc.symm (by dsimp; omega)
              have hsum' : flagSum orbFlags (s.regs.write ⟨.g, 0⟩ (s.regs.read ⟨.g, 0⟩ - 1)) = flagSum orbFlags s.regs :=
                flagSum_write_of_not_mem fun f hf' e => by cases e; exact absurd hf' (by decide)
              have hne32' : (⟨.g, 32⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hne33' : (⟨.g, 33⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hne10' : (⟨.g, 10⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hne2' : (⟨.g, 2⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              have hneF45' : (⟨.f, 45⟩ : Slot) ≠ ⟨.g, 0⟩ := by decide
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · simp only [Expr.eval, Store.read_write, ↓reduceIte]; omega
              · simp only [hnext, hpendEnd, Int.add_zero, Expr.eval, Store.read_write, hne32', ↓reduceIte]
                rw [hsum']; omega
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                exact False.elim (hnotGainSc b' hb' hc'.1.symm)
              · intro b' hb' hc'; simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc'
                simp only [orbSpendBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb'
                rcases hb' with rfl | rfl <;> (dsimp only at hc'; rcases hscCase with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> omega)
              · intro h32; simp only [Expr.eval, Store.read_write, hne32', hne2', ↓reduceIte] at h32 ⊢
                exact h.spendReqFuko h32
              · intro h33; simp only [Expr.eval, Store.read_write, hne32', hne33', ↓reduceIte] at h33 ⊢
                exact h.wish33ReqSpend h33
              · intro h10; simp only [Expr.eval, Store.read_write, hne32', hne10', ↓reduceIte] at h10 ⊢
                exact h.wish10ReqSpend h10
              · rintro (hc' | hc') <;> simp only [hnext, Option.some.injEq, Cursor.mk.injEq] at hc' <;>
                  (rcases hscCase with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> omega)
              · intro c' hc' hsf; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [hsfEnd] at hsf
              · intro c' hc' hsp; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [hspEnd] at hsp
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish33, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWishGuard, hnotWishSc] at hw
              · intro c' hc' hw; simp only [hnext, Option.some.injEq] at hc'; subst hc'
                simp [inWish10, hnotWishSc] at hw
              · intro x hx
                have hxs := h.stackOk x hx
                refine ⟨hxs.1, fun hwg => ?_⟩
                simp only [Expr.eval, Store.read_write, hne32', hneF45', ↓reduceIte]
                exact hxs.2 hwg
        | none =>
          -- Outside any orb gain/spend block: orbOpOutsideBlock c.scene c.pc ins.op = true
          simp only [hsb] at hop
          have hcOut : isOrbInterior c.scene c.pc = false := orbNone_implies_not_interior hgb hsb
          have hprevPend : orbPending s.cursor = 0 := by rw [cur]; exact (not_orbInterior_implies hcOut).1
          -- Handle the 7 explicit gate PCs first, then the generic outside-block instruction:
          by_cases hg1 : c.scene = 6429 ∧ c.pc = 117
          · obtain ⟨hsc, hpc⟩ := hg1
            simp only [orbOpOutsideBlock, hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
            rw [hop] at hexec
            cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
            cases hexec
            split
            · rename_i htrue
              have h2o : s.regs.read ⟨.g, 2⟩ = 1 := Decidable.byContradiction fun hne => by
                simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at htrue
                have : (s.regs.read ⟨.g, 2⟩ == 1) = false := beq_false_of_ne hne
                simp [this] at htrue
              have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6429, 118⟩ := cursor_eq hsc (by dsimp; omega)
              rw [hnext]
              exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                (fun _ => h2o) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
            · have hnext : ({ c with pc := 183 } : Cursor) = ⟨6429, 183⟩ := cursor_eq hsc rfl
              rw [hnext]
              exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
          · by_cases hg2 : c.scene = 6429 ∧ c.pc = 144
            · obtain ⟨hsc, hpc⟩ := hg2
              have hne1 : (c.scene == 6429 && c.pc == 117) = false := by simp [hsc, hpc]
              simp only [orbOpOutsideBlock, hne1, Bool.false_eq_true, ↓reduceIte] at hop
              simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
              rw [hop] at hexec
              cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
              cases hexec
              have hsf144 : s.regs.read ⟨.g, 2⟩ = 1 := h.inSpendFukoOk c cur (by simp [inSpendFuko, hsc, hpc])
              split
              · rename_i htrue
                have hpos : 0 < s.regs.read ⟨.g, 0⟩ := Decidable.byContradiction fun hle => by
                  simp only [Expr.eval, truth, gt_iff_lt, bne_iff_ne, ne_eq] at htrue
                  have : ¬(0 < s.regs.read ⟨.g, 0⟩) := hle
                  simp [this] at htrue
                have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6429, 145⟩ := cursor_eq hsc (by dsimp; omega)
                rw [hnext]
                exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                  (fun _ => hsf144) (fun _ => hpos) (fun hf => absurd hf (by decide))
                  (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
              · have hnext : ({ c with pc := 169 } : Cursor) = ⟨6429, 169⟩ := cursor_eq hsc rfl
                rw [hnext]
                exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                  (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                  (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
            · by_cases hg3 : c.scene = 6729 ∧ c.pc = 80
              · obtain ⟨hsc, hpc⟩ := hg3
                have hne1 : (c.scene == 6429 && c.pc == 117) = false := by simp [hsc]
                have hne2 : (c.scene == 6429 && c.pc == 144) = false := by simp [hsc]
                simp only [orbOpOutsideBlock, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hop
                simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
                rw [hop] at hexec
                cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec
                split
                · rename_i htrue
                  have h2o : s.regs.read ⟨.g, 2⟩ = 1 := Decidable.byContradiction fun hne => by
                    simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at htrue
                    have : (s.regs.read ⟨.g, 2⟩ == 1) = false := beq_false_of_ne hne
                    simp [this] at htrue
                  have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6729, 81⟩ := cursor_eq hsc (by dsimp; omega)
                  rw [hnext]
                  exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                    (fun _ => h2o) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                    (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
                · have hnext : ({ c with pc := 149 } : Cursor) = ⟨6729, 149⟩ := cursor_eq hsc rfl
                  rw [hnext]
                  exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                    (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                    (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
              · by_cases hg4 : c.scene = 6729 ∧ c.pc = 107
                · obtain ⟨hsc, hpc⟩ := hg4
                  have hne1 : (c.scene == 6429 && c.pc == 117) = false := by simp [hsc]
                  have hne2 : (c.scene == 6429 && c.pc == 144) = false := by simp [hsc]
                  have hne3 : (c.scene == 6729 && c.pc == 80) = false := by simp [hsc, hpc]
                  simp only [orbOpOutsideBlock, hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte] at hop
                  simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
                  rw [hop] at hexec
                  cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                  cases hexec
                  have hsf107 : s.regs.read ⟨.g, 2⟩ = 1 := h.inSpendFukoOk c cur (by simp [inSpendFuko, hsc, hpc])
                  split
                  · rename_i htrue
                    have hpos : 0 < s.regs.read ⟨.g, 0⟩ := Decidable.byContradiction fun hle => by
                      simp only [Expr.eval, truth, gt_iff_lt, bne_iff_ne, ne_eq] at htrue
                      simp [hle] at htrue
                    have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6729, 108⟩ := cursor_eq hsc (by dsimp; omega)
                    rw [hnext]
                    exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                      (fun _ => hsf107) (fun _ => hpos) (fun hf => absurd hf (by decide))
                      (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
                  · have hnext : ({ c with pc := 135 } : Cursor) = ⟨6729, 135⟩ := cursor_eq hsc rfl
                    rw [hnext]
                    exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                      (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                      (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
                · by_cases hg5 : c.scene = 6802 ∧ c.pc = 2157
                  · obtain ⟨hsc, hpc⟩ := hg5
                    have hne1 : (c.scene == 6429 && c.pc == 117) = false := by simp [hsc]
                    have hne2 : (c.scene == 6429 && c.pc == 144) = false := by simp [hsc]
                    have hne3 : (c.scene == 6729 && c.pc == 80) = false := by simp [hsc]
                    have hne4 : (c.scene == 6729 && c.pc == 107) = false := by simp [hsc]
                    simp only [orbOpOutsideBlock, hne1, hne2, hne3, hne4, Bool.false_eq_true, ↓reduceIte] at hop
                    simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
                    rw [hop] at hexec
                    cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                    cases hexec
                    split
                    · have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6802, 2158⟩ := cursor_eq hsc (by dsimp; omega)
                      rw [hnext]
                      exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                        (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                        (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) h.stackOk h
                    · rename_i hfalse
                      have h32o : s.regs.read ⟨.g, 32⟩ = 1 := by
                        rcases hbin32 with hz | ho
                        · exfalso; apply hfalse; simp [Expr.eval, truth, hz]
                        · exact ho
                      have hnext : ({ c with pc := 2160 } : Cursor) = ⟨6802, 2160⟩ := cursor_eq hsc rfl
                      rw [hnext]
                      exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                        (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun _ => h32o)
                        (fun _ hz => by omega) (fun hf => absurd hf (by decide)) h.stackOk h
                  · by_cases hg6 : c.scene = 6802 ∧ c.pc = 2158
                    · obtain ⟨hsc, hpc⟩ := hg6
                      have hne1 : (c.scene == 6429 && c.pc == 117) = false := by simp [hsc]
                      have hne2 : (c.scene == 6429 && c.pc == 144) = false := by simp [hsc]
                      have hne3 : (c.scene == 6729 && c.pc == 80) = false := by simp [hsc]
                      have hne4 : (c.scene == 6729 && c.pc == 107) = false := by simp [hsc]
                      have hne5 : (c.scene == 6802 && c.pc == 2157) = false := by simp [hsc, hpc]
                      simp only [orbOpOutsideBlock, hne1, hne2, hne3, hne4, hne5, Bool.false_eq_true, ↓reduceIte] at hop
                      simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
                      rw [hop] at hexec
                      cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                      cases hexec
                      have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6802, 2159⟩ := cursor_eq hsc (by dsimp; omega)
                      rw [hnext]
                      have hsum' : flagSum orbFlags (s.regs.write ⟨.f, 45⟩ 1) = flagSum orbFlags s.regs :=
                        flagSum_write_of_not_mem fun _ _ e => by cases e
                      refine orbInv_outside_step (by decide) hprevPend
                        (by simp [Expr.eval, Store.read_write]) (by simp [Expr.eval, Store.read_write])
                        (by simp [Expr.eval, Store.read_write]) (by simp [Expr.eval, Store.read_write])
                        (by simp [Expr.eval, Store.read_write]) (by simpa [Expr.eval] using hsum')
                        (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                        (fun _ _ => by simp [Expr.eval, Store.read_write]) (fun hf => absurd hf (by decide)) ?_ h
                      intro x hx
                      exact ⟨(h.stackOk x hx).1, fun _ _ => by simp [Expr.eval, Store.read_write]⟩
                    · by_cases hg7 : c.scene = 6802 ∧ c.pc = 2620
                      · obtain ⟨hsc, hpc⟩ := hg7
                        have hne1 : (c.scene == 6429 && c.pc == 117) = false := by simp [hsc]
                        have hne2 : (c.scene == 6429 && c.pc == 144) = false := by simp [hsc]
                        have hne3 : (c.scene == 6729 && c.pc == 80) = false := by simp [hsc]
                        have hne4 : (c.scene == 6729 && c.pc == 107) = false := by simp [hsc]
                        have hne5 : (c.scene == 6802 && c.pc == 2157) = false := by simp [hsc, hpc]
                        have hne6 : (c.scene == 6802 && c.pc == 2158) = false := by simp [hsc, hpc]
                        simp only [orbOpOutsideBlock, hne1, hne2, hne3, hne4, hne5, hne6, Bool.false_eq_true, ↓reduceIte] at hop
                        simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
                        rw [hop] at hexec
                        cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                        cases hexec
                        have hwg2620 : s.regs.read ⟨.g, 32⟩ = 0 → s.regs.read ⟨.f, 45⟩ = 1 :=
                          h.inWishGuardOk c cur (by simp [inWishGuard, hsc, hpc])
                        split
                        · have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨6802, 2621⟩ := cursor_eq hsc (by dsimp; omega)
                          rw [hnext]
                          exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                            (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                            (fun _ => hwg2620) (fun hf => absurd hf (by decide)) h.stackOk h
                        · rename_i hfalse
                          have hnf45 : s.regs.read ⟨.f, 45⟩ ≠ 1 := by
                            intro h1; apply hfalse; simp [Expr.eval, truth, h1]
                          have hnext : ({ c with pc := 2623 } : Cursor) = ⟨6802, 2623⟩ := cursor_eq hsc rfl
                          rw [hnext]
                          exact orbInv_outside_step (by decide) hprevPend rfl rfl rfl rfl rfl rfl
                            (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide)) (fun hf => absurd hf (by decide))
                            (fun _ => hwg2620) (fun _ => hnf45) h.stackOk h
                      · -- Generic non-gate instruction outside any orb block!
                        have hnotG :
                            (c.scene == 6429 && c.pc == 117) = false ∧ (c.scene == 6429 && c.pc == 144) = false ∧
                            (c.scene == 6729 && c.pc == 80) = false ∧ (c.scene == 6729 && c.pc == 107) = false ∧
                            (c.scene == 6802 && c.pc == 2157) = false ∧ (c.scene == 6802 && c.pc == 2158) = false ∧
                            (c.scene == 6802 && c.pc == 2620) = false := by
                          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                            (simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne];
                             first
                             | (by_cases hs' : c.scene = 6429
                                · right; intro hp'; exact hg1 ⟨hs', hp'⟩
                                · exact Or.inl hs')
                             | (by_cases hs' : c.scene = 6429
                                · right; intro hp'; exact hg2 ⟨hs', hp'⟩
                                · exact Or.inl hs')
                             | (by_cases hs' : c.scene = 6729
                                · right; intro hp'; exact hg3 ⟨hs', hp'⟩
                                · exact Or.inl hs')
                             | (by_cases hs' : c.scene = 6729
                                · right; intro hp'; exact hg4 ⟨hs', hp'⟩
                                · exact Or.inl hs')
                             | (by_cases hs' : c.scene = 6802
                                · right; intro hp'; exact hg5 ⟨hs', hp'⟩
                                · exact Or.inl hs')
                             | (by_cases hs' : c.scene = 6802
                                · right; intro hp'; exact hg6 ⟨hs', hp'⟩
                                · exact Or.inl hs')
                             | (by_cases hs' : c.scene = 6802
                                · right; intro hp'; exact hg7 ⟨hs', hp'⟩
                                · exact Or.inl hs'))
                        simp only [orbOpOutsideBlock, hnotG.1, hnotG.2.1, hnotG.2.2.1, hnotG.2.2.2.1,
                          hnotG.2.2.2.2.1, hnotG.2.2.2.2.2.1, hnotG.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte,
                          Bool.and_eq_true] at hop
                        obtain ⟨hwrOk, hflowOk⟩ := hop
                        have hstepEdge : ∀ (dstCur : Cursor) (regs' : Store) (stk' : List Cursor) (sys' : Bool),
                            orbEdgeAllowed c.scene c.pc dstCur.scene dstCur.pc = true →
                            regs'.read ⟨.g, 0⟩ = s.regs.read ⟨.g, 0⟩ →
                            regs'.read ⟨.g, 32⟩ = s.regs.read ⟨.g, 32⟩ →
                            regs'.read ⟨.g, 33⟩ = s.regs.read ⟨.g, 33⟩ →
                            regs'.read ⟨.g, 10⟩ = s.regs.read ⟨.g, 10⟩ →
                            (s.regs.read ⟨.g, 2⟩ = 1 → regs'.read ⟨.g, 2⟩ = 1) →
                            flagSum orbFlags regs' = flagSum orbFlags s.regs →
                            (s.regs.read ⟨.f, 45⟩ = 1 → regs'.read ⟨.f, 45⟩ = 1) →
                            (inWish10 c.scene c.pc = true → s.regs.read ⟨.f, 45⟩ ≠ 1 → regs'.read ⟨.f, 45⟩ ≠ 1) →
                            (∀ x ∈ stk', isOrbStrictRegion x.scene x.pc = false ∧
                              (inWishGuard x.scene x.pc = true → regs'.read ⟨.g, 32⟩ = 0 → regs'.read ⟨.f, 45⟩ = 1)) →
                            OrbInv { s with cursor := some dstCur, stack := stk', regs := regs', syscomEnabled := sys' } := by
                          intro dstCur regs' stk' sys' hedge h0' h32' h33' h10' h2m hsum' hf45m hf45n hstk'
                          simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hedge
                          obtain ⟨⟨⟨⟨⟨hni, hsf⟩, hsp⟩, hw33⟩, hwg⟩, hw10⟩ := hedge
                          have h2' : regs'.read ⟨.g, 32⟩ = 1 → regs'.read ⟨.g, 2⟩ = 1 := fun h32o =>
                            h2m (h.spendReqFuko (by rwa [← h32']))
                          obtain ⟨hpend0', hneG', hneS', hne6429', hne6729'⟩ := not_orbInterior_implies hni
                          refine ⟨?_, ?_, ?_, ?_, h2', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hstk'⟩
                          · rw [h0']; exact h.nonneg
                          · have heq := h.eq; rw [hprevPend, Int.add_zero] at heq
                            simp only [hpend0', Int.add_zero, h0', hsum', h32', heq]
                          · intro b hb hc; simp only [Option.some.injEq] at hc; exact False.elim (hneG' b hb hc)
                          · intro b hb hc; simp only [Option.some.injEq] at hc; exact False.elim (hneS' b hb hc)
                          · intro h33o; rw [h32']; exact h.wish33ReqSpend (by rwa [← h33'])
                          · intro h10o; rw [h32']; exact h.wish10ReqSpend (by rwa [← h10'])
                          · rintro (hc | hc) <;> simp only [Option.some.injEq] at hc
                            · exact False.elim (hne6429' hc)
                            · exact False.elim (hne6729' hc)
                          · intro c' hc' hsf'; simp only [Option.some.injEq] at hc'; subst hc'
                            exact h2m (h.inSpendFukoOk c cur (hsf hsf'))
                          · intro c' hc' hsp'; simp only [Option.some.injEq] at hc'; subst hc'
                            rw [h0']; exact h.inSpendPosOk c cur (hsp hsp')
                          · intro c' hc' hw'; simp only [Option.some.injEq] at hc'; subst hc'
                            rw [h32']; exact h.inWish33Ok c cur (hw33 hw')
                          · intro c' hc' hw' h32z'; simp only [Option.some.injEq] at hc'; subst hc'
                            exact hf45m (h.inWishGuardOk c cur (hwg hw') (by rwa [← h32']))
                          · intro c' hc' hw'; simp only [Option.some.injEq] at hc'; subst hc'
                            exact hf45n (hw10 hw') (h.inWish10Ok c cur (hw10 hw'))
                        have hwritePres : ∀ (dst : Slot) (v : Int) (eOpt : Option Expr),
                            orbWriteAllowed c.scene c.pc dst eOpt = true →
                            (eOpt = some (.lit 1) → v = 1) →
                            (s.regs.read ⟨.g, 2⟩ = 1 → (s.regs.write dst v).read ⟨.g, 2⟩ = 1) →
                            (s.regs.write dst v).read ⟨.g, 0⟩ = s.regs.read ⟨.g, 0⟩ ∧
                            (s.regs.write dst v).read ⟨.g, 32⟩ = s.regs.read ⟨.g, 32⟩ ∧
                            (s.regs.write dst v).read ⟨.g, 33⟩ = s.regs.read ⟨.g, 33⟩ ∧
                            (s.regs.write dst v).read ⟨.g, 10⟩ = s.regs.read ⟨.g, 10⟩ ∧
                            flagSum orbFlags (s.regs.write dst v) = flagSum orbFlags s.regs ∧
                            (s.regs.read ⟨.f, 45⟩ = 1 → (s.regs.write dst v).read ⟨.f, 45⟩ = 1) ∧
                            (inWish10 c.scene c.pc = true → s.regs.read ⟨.f, 45⟩ ≠ 1 → (s.regs.write dst v).read ⟨.f, 45⟩ ≠ 1) := by
                          intro dst v eOpt hwa hv1 _
                          simp only [orbWriteAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hwa
                          obtain ⟨hnoOrb, hf45⟩ := hwa
                          have hne0d : (⟨.g, 0⟩ : Slot) ≠ dst := by intro e; rw [← e] at hnoOrb; simp [isOrbSlot] at hnoOrb
                          have hne32d : (⟨.g, 32⟩ : Slot) ≠ dst := by intro e; rw [← e] at hnoOrb; simp [isOrbSlot] at hnoOrb
                          have hne33d : (⟨.g, 33⟩ : Slot) ≠ dst := by intro e; rw [← e] at hnoOrb; simp [isOrbSlot] at hnoOrb
                          have hne10d : (⟨.g, 10⟩ : Slot) ≠ dst := by intro e; rw [← e] at hnoOrb; simp [isOrbSlot] at hnoOrb
                          refine ⟨by simp [Store.read_write, hne0d], by simp [Store.read_write, hne32d],
                            by simp [Store.read_write, hne33d], by simp [Store.read_write, hne10d], ?_, ?_, ?_⟩
                          · exact flagSum_write_of_not_mem fun f hf' e => by
                              rw [e] at hnoOrb
                              have horb : ∀ x ∈ orbFlags, isOrbSlot ⟨.g, x⟩ = true := by decide
                              have := horb f hf'; rw [hnoOrb] at this; contradiction
                          · intro hf1
                            by_cases hd45 : (⟨.f, 45⟩ : Slot) = dst
                            · subst hd45
                              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hf45
                              simp [Store.read_write, hv1 hf45.1]
                            · simp [Store.read_write, hd45, hf1]
                          · intro hw10 hnf
                            by_cases hd45 : (⟨.f, 45⟩ : Slot) = dst
                            · subst hd45
                              simp only [beq_self_eq_true, ↓reduceIte, hw10, Bool.not_true, Bool.and_false] at hf45
                              contradiction
                            · simp [Store.read_write, hd45, hnf]
                        have h2step : ∀ u, Step p s u → s.regs.read ⟨.g, 2⟩ = 1 → u.regs.read ⟨.g, 2⟩ = 1 :=
                          fun u hst h2o => by
                            rcases monotone_step_preserve hmono (by decide : isMonotoneSlot ⟨.g, 2⟩ = true) hst with heq | heq1
                            · rwa [heq]
                            · exact heq1
                        refine execute_cases (motive := fun op act u =>
                          execute p s c op act = some u →
                          (match op with
                            | .set r e => orbWriteAllowed c.scene c.pc r (some e)
                            | .menu r _ | .dialog r | .nameCheck r .. => orbWriteAllowed c.scene c.pc r none
                            | _ => true) = true →
                          (match op with
                            | .go dst => orbEdgeAllowed c.scene c.pc c.scene dst
                            | .test _ dst => orbEdgeAllowed c.scene c.pc c.scene (c.pc + 1) && orbEdgeAllowed c.scene c.pc c.scene dst
                            | .jump tid tpc => orbEdgeAllowed c.scene c.pc tid tpc
                            | .call tid tpc => orbEdgeAllowed c.scene c.pc tid tpc && orbEdgeAllowed c.scene c.pc c.scene (c.pc + 1) && !isOrbStrictRegion c.scene (c.pc + 1)
                            | .ret | .returnmenu => true
                            | _ => orbEdgeAllowed c.scene c.pc c.scene (c.pc + 1)) = true →
                          (s.regs.read ⟨.g, 2⟩ = 1 → u.regs.read ⟨.g, 2⟩ = 1) →
                          OrbInv u)
                          hexec
                          (set := fun dst e _ hwa hfl h2m => by
                            obtain ⟨h0', h32', h33', h10', hsum', hf45m, hf45n⟩ :=
                              hwritePres dst (e.eval s.regs) (some e) hwa (fun he => by cases he; rfl) h2m
                            refine hstepEdge _ _ _ _ hfl h0' h32' h33' h10' h2m hsum' hf45m hf45n ?_
                            intro x hx
                            exact ⟨(h.stackOk x hx).1, fun hwg h32z => hf45m ((h.stackOk x hx).2 hwg (by rwa [← h32']))⟩)
                          (test := fun _ dst _ _ hfl _ => by
                            simp only [Bool.and_eq_true] at hfl
                            split
                            · exact hstepEdge _ _ _ _ hfl.1 rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk
                            · exact hstepEdge _ _ _ _ hfl.2 rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk)
                          (go := fun _ _ _ hfl _ => hstepEdge _ _ _ _ hfl rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk)
                          (jump := fun _ _ _ _ hfl _ => hstepEdge _ _ _ _ hfl rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk)
                          (call := fun _ _ _ _ hfl _ => by
                            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
                            obtain ⟨⟨hedge1, hedge2⟩, hnotStrict⟩ := hfl
                            refine hstepEdge _ _ _ _ hedge1 rfl rfl rfl rfl id rfl id (fun _ => id) ?_
                            intro x hx
                            rcases List.mem_cons.mp hx with rfl | hmem
                            · refine ⟨hnotStrict, fun hwg => ?_⟩
                              simp only [orbEdgeAllowed, Bool.and_eq_true, decide_eq_true_eq] at hedge2
                              exact h.inWishGuardOk c cur (hedge2.1.2 hwg)
                            · exact h.stackOk x hmem)
                          (ret := fun _ _ _ _ => by
                            cases hstk : s.stack with
                            | nil => exact orbInv_title hmode hmode2 hprevPend h
                            | cons dest rest =>
                              have hdest := h.stackOk dest (hstk ▸ List.mem_cons_self _ _)
                              have hrest : ∀ x ∈ rest, isOrbStrictRegion x.scene x.pc = false ∧
                                  (inWishGuard x.scene x.pc = true → s.regs.read ⟨.g, 32⟩ = 0 → s.regs.read ⟨.f, 45⟩ = 1) :=
                                fun x hx => h.stackOk x (hstk ▸ List.mem_cons_of_mem _ hx)
                              have hds := hdest.1
                              simp only [isOrbStrictRegion, Bool.or_eq_false_iff] at hds
                              exact orbInv_outside_step hds.1.1.1.1 hprevPend rfl rfl rfl rfl rfl rfl
                                (by simp [hds.1.1.1.2]) (by simp [hds.1.1.2]) (by simp [hds.1.2])
                                hdest.2 (by simp [hds.2]) hrest h)
                          (returnmenu := fun _ _ _ _ => orbInv_title hmode hmode2 hprevPend h)
                          (narInterrupt := fun _ _ _ _ _ _ => orbInv_title hmode hmode2 hprevPend h)
                          (menuInterrupt := fun _ _ _ _ _ _ _ => orbInv_title hmode hmode2 hprevPend h)
                          (menuChoose := fun dst _ i _ _ hwa hfl h2m => by
                            obtain ⟨h0', h32', h33', h10', hsum', hf45m, hf45n⟩ :=
                              hwritePres dst i none hwa (fun he => by cases he) h2m
                            refine hstepEdge _ _ _ _ hfl h0' h32' h33' h10' h2m hsum' hf45m hf45n ?_
                            intro x hx
                            exact ⟨(h.stackOk x hx).1, fun hwg h32z => hf45m ((h.stackOk x hx).2 hwg (by rwa [← h32']))⟩)
                          (syscom := fun _ _ _ hfl _ => hstepEdge _ _ _ _ hfl rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk)
                          (narAdvance := fun _ _ _ hfl _ => hstepEdge _ _ _ _ hfl rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk)
                          (event := fun _ _ _ hfl _ => hstepEdge _ _ _ _ hfl rfl rfl rfl rfl id rfl id (fun _ => id) h.stackOk)
                          (dialog := fun dst b _ hwa hfl h2m => by
                            obtain ⟨h0', h32', h33', h10', hsum', hf45m, hf45n⟩ :=
                              hwritePres dst (truth b) none hwa (fun he => by cases he) h2m
                            refine hstepEdge _ _ _ _ hfl h0' h32' h33' h10' h2m hsum' hf45m hf45n ?_
                            intro x hx
                            exact ⟨(h.stackOk x hx).1, fun hwg h32z => hf45m ((h.stackOk x hx).2 hwg (by rwa [← h32']))⟩)
                          (nameCheck := fun dst _ _ b _ _ hwa hfl h2m => by
                            obtain ⟨h0', h32', h33', h10', hsum', hf45m, hf45n⟩ :=
                              hwritePres dst (truth b) none hwa (fun he => by cases he) h2m
                            refine hstepEdge _ _ _ _ hfl h0' h32' h33' h10' h2m hsum' hf45m hf45n ?_
                            intro x hx
                            exact ⟨(h.stackOk x hx).1, fun hwg h32z => hf45m ((h.stackOk x hx).2 hwg (by rwa [← h32']))⟩)
                          hexec hwrOk hflowOk (h2step t ⟨a, ha⟩)

theorem checkLightOrbs_sound {p : Program} (hok : checkLightOrbs p = true) :
    ∀ (names : NameMode) {s : State}, Reachable p {names} s → OrbInv s := by
  intro names s reach
  refine reachableIndFrom reach ?_ (fun hr step hs => orb_step hok hr step hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Store.read]
  · rfl
  · intro _ _ hc; cases hc
  · intro _ _ hc; cases hc
  · intro h1; simp [Store.read] at h1
  · intro h1; simp [Store.read] at h1
  · intro h1; simp [Store.read] at h1
  · rintro (hc | hc) <;> cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc

private theorem orbPending_cases (c : Option Cursor) :
    orbPending c = 0 ∨ orbPending c = 1 ∨
    (orbPending c = -1 ∧ (c = some ⟨6429, 151⟩ ∨ c = some ⟨6729, 114⟩)) := by
  rcases c with _ | ⟨sc, pc⟩
  · exact Or.inl rfl
  · unfold orbPending; dsimp only
    split
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · by_cases h : (pc == 151) = true
      · rw [if_pos h]; exact Or.inr (Or.inr ⟨rfl, Or.inl (by simp [eq_of_beq h])⟩)
      · rw [if_neg h]; exact Or.inl rfl
    · by_cases h : (pc == 114) = true
      · rw [if_pos h]; exact Or.inr (Or.inr ⟨rfl, Or.inr (by simp [eq_of_beq h])⟩)
      · rw [if_neg h]; exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    · exact Or.inl rfl

private theorem orbChunk0 :
    (Generated.program.sceneList.take 53).all checkSceneOrb = true := by
  decide +kernel

private theorem orbChunk1 :
    ((Generated.program.sceneList.drop 53).take 53).all checkSceneOrb = true := by
  decide +kernel

private theorem orbChunk2 :
    ((Generated.program.sceneList.drop 106).take 53).all checkSceneOrb = true := by
  decide +kernel

private theorem orbChunk3 :
    (Generated.program.sceneList.drop 159).all checkSceneOrb = true := by
  decide +kernel

theorem generated_checkLightOrbs : checkLightOrbs Generated.program = true := by
  unfold checkLightOrbs
  have h1 : checkMonotone Generated.program = true := generated_checkMonotone
  have h2 : (!isOrbSlot Generated.program.mode) = true := by decide
  have h3 : Generated.program.entries.all (fun e => !isOrbAnyGuarded e.scene 0) = true := by decide
  rw [h1, h2, h3]
  simp only [Bool.true_and]
  refine list_all_split 53 orbChunk0 (list_all_split 53 orbChunk1 ?_)
  rw [List.drop_drop]
  refine list_all_split 53 orbChunk2 ?_
  rw [List.drop_drop]
  exact orbChunk3

/-- Universal Light Orb bounds and Fuko wish laws across ALL reachable states of CLANNAD
(any name mode, arbitrary interrupts, arbitrary title re-entries):
`0 ≤ G[0] ≤ 13`, spending an orb (`G[32] = 1`) requires Fuko clear (`G[2] = 1`),
both After Story wish orbs (`G[33]`, `G[10]`) require `G[32] = 1`, and reaching
`G[0] = 13` forces `G[32] = 1` and all 14 orb flags set. -/
theorem lightOrbs_bounds {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    0 ≤ s.regs.read ⟨.g, 0⟩ ∧ s.regs.read ⟨.g, 0⟩ ≤ 13 ∧
    (s.regs.read ⟨.g, 32⟩ = 1 → s.regs.read ⟨.g, 2⟩ = 1) ∧
    (s.regs.read ⟨.g, 33⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1) ∧
    (s.regs.read ⟨.g, 10⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1) ∧
    (s.regs.read ⟨.g, 0⟩ = 13 → s.regs.read ⟨.g, 32⟩ = 1 ∧ orbPending s.cursor = 0) := by
  have hinv := checkLightOrbs_sound generated_checkLightOrbs names reach
  have hbin : ∀ f ∈ orbFlags, s.regs.read ⟨.g, f⟩ = 0 ∨ s.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => progress_binary reach (orbFlags_subset_monotone f hf)
  have hbin32 : s.regs.read ⟨.g, 32⟩ = 0 ∨ s.regs.read ⟨.g, 32⟩ = 1 :=
    progress_binary reach (by decide : isMonotoneSlot ⟨.g, 32⟩ = true)
  have hsum := flagSum_bounds hbin
  have hlen : Int.ofNat orbFlags.length = 14 := rfl
  rw [hlen] at hsum
  have hpendCases := orbPending_cases s.cursor
  have heq := hinv.eq
  have hle13 : s.regs.read ⟨.g, 0⟩ ≤ 13 ∧
      (s.regs.read ⟨.g, 0⟩ = 13 → s.regs.read ⟨.g, 32⟩ = 1 ∧ orbPending s.cursor = 0) := by
    rcases hpendCases with hp0 | hp1 | ⟨hpm1, hsubCur⟩
    · rw [hp0, Int.add_zero] at heq
      rcases hbin32 with h32z | h32o
      · have h33z : s.regs.read ⟨.g, 33⟩ = 0 := by
          rcases hbin 33 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish33ReqSpend ho; omega
        have h10z : s.regs.read ⟨.g, 10⟩ = 0 := by
          rcases hbin 10 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish10ReqSpend ho; omega
        have hle12 := flagSum_orbFlags_le_12 hbin h33z h10z
        exact ⟨by omega, fun h13 => by omega⟩
      · exact ⟨by omega, fun _ => ⟨h32o, hp0⟩⟩
    · rw [hp1] at heq
      rcases hbin32 with h32z | h32o
      · have h33z : s.regs.read ⟨.g, 33⟩ = 0 := by
          rcases hbin 33 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish33ReqSpend ho; omega
        have h10z : s.regs.read ⟨.g, 10⟩ = 0 := by
          rcases hbin 10 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish10ReqSpend ho; omega
        have hle12 := flagSum_orbFlags_le_12 hbin h33z h10z
        exact ⟨by omega, fun h13 => by omega⟩
      · exact ⟨by omega, fun h13 => by omega⟩
    · obtain ⟨h32o, h33z, h10z⟩ := hinv.atSpendSubNoWish hsubCur
      have hle12 := flagSum_orbFlags_le_12 hbin h33z h10z
      rw [hpm1] at heq
      exact ⟨by omega, fun h13 => by omega⟩
  exact ⟨hinv.nonneg, hle13.1, hinv.spendReqFuko, hinv.wish33ReqSpend, hinv.wish10ReqSpend, hle13.2⟩

/-- Universal Light Orb algebraic conservation law at every reachable title state
(`s.cursor = none`): `G[0]` equals the exact sum of the 14 orb source flags minus
the Fuko wish spend flag `G[32]`. -/
theorem lightOrbs_conservation {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) (atTitle : s.cursor = none) :
    s.regs.read ⟨.g, 0⟩ = flagSum orbFlags s.regs - s.regs.read ⟨.g, 32⟩ ∧
    0 ≤ s.regs.read ⟨.g, 0⟩ ∧ s.regs.read ⟨.g, 0⟩ ≤ 13 := by
  have hinv := checkLightOrbs_sound generated_checkLightOrbs names reach
  have hbd := lightOrbs_bounds reach
  have heq := hinv.eq
  have hp0 : orbPending s.cursor = 0 := by rw [atTitle]; rfl
  rw [hp0, Int.add_zero] at heq
  exact ⟨heq, hbd.1, hbd.2.1⟩

private theorem orbPending_step_zero_of_all_one {p : Program} {a b : State}
    (hok : checkLightOrbs p = true)
    (hinvA : OrbInv a)
    (hall1A : ∀ f ∈ orbFlags, a.regs.read ⟨.g, f⟩ = 1)
    (h32A : a.regs.read ⟨.g, 32⟩ = 1)
    (hpa : orbPending a.cursor = 0)
    (hstep : Step p a b) :
    orbPending b.cursor = 0 := by
  simp only [checkLightOrbs, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨_, _⟩, hentries⟩, hprog⟩ := hok
  obtain ⟨act, hact⟩ := hstep
  cases hca : a.cursor with
  | none =>
    simp only [transition, hca, enterTitle, Option.bind_eq_bind] at hact
    cases act <;> try contradiction
    rename_i idx
    cases he : p.entries[idx]? with
    | none => simp [he] at hact
    | some e =>
      simp only [he, Option.bind, guard, Option.pure_def] at hact
      by_cases hg : (e.guard.eval a.regs != 0) = true
      · simp only [hg, ↓reduceIte] at hact; cases hact
        have heOut := Array.all_eq_true_iff_forall_mem.mp hentries e (Array.mem_of_getElem? he)
        simp only [Bool.not_eq_true', isOrbAnyGuarded, isOrbStrictRegion, Bool.or_eq_false_iff] at heOut
        exact (not_orbInterior_implies heOut.1.1.1.1.1).1
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, failure] at hact; contradiction
  | some c =>
    cases hfa : p.fetch c with
    | none => simp [transition, hca, hfa] at hact
    | some ins =>
      have hop := checkSceneOrb_sound hprog hfa
      have hexec : execute p a c ins.op act = some b := by simpa [transition, hca, hfa] using hact
      rw [orbOpOk] at hop
      cases hgb : orbGainAt c.scene c.pc with
      | some blk =>
        obtain ⟨hbMem, hbSc, hbLo, hbHi, hflMem, hlen2, hpendMid, hpend0, hpend1, hpendEnd, hpendSkip, _⟩ := orbGainAt_spec hgb
        simp only [hgb] at hop
        by_cases h0 : c.pc = blk.testPc
        · simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
          rw [hop] at hexec; cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
          cases hexec
          split
          · have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨blk.scene, blk.testPc + 1⟩ :=
              cursor_eq hbSc.symm (by dsimp; omega)
            simp [hnext, hpend1]
          · have hnext : ({ c with pc := blk.skipTo } : Cursor) = ⟨blk.scene, blk.skipTo⟩ :=
              cursor_eq hbSc.symm rfl
            simp [hnext, hpendSkip]
        · by_cases h1 : c.pc = blk.testPc + 1
          · have hcur1 : a.cursor = some ⟨blk.scene, blk.testPc + 1⟩ := hca ▸ congrArg some (cursor_eq hbSc.symm h1)
            have hfl0 := hinvA.atGainSet blk hbMem hcur1
            have hfl1 := hall1A blk.flag hflMem
            omega
          · have hge2 : blk.testPc + 2 ≤ c.pc := by omega
            have hcurM : a.cursor = some ⟨blk.scene, c.pc⟩ := hca ▸ congrArg some (cursor_eq hbSc.symm rfl)
            have hp1 := hpendMid c.pc hge2 hbHi
            rw [hcurM] at hpa; omega
      | none =>
        simp only [hgb] at hop
        cases hsb : orbSpendAt c.scene c.pc with
        | some blk =>
          obtain ⟨hbMem, hbSc, hbLo, hbHi, hsub2, hpend0, hpend1, hpendSub, hpendEnd, hpendSkip, _⟩ := orbSpendAt_spec hsb
          simp only [hsb] at hop
          by_cases h0 : c.pc = blk.testPc
          · simp only [h0, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hop
            rw [hop] at hexec; cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
            cases hexec
            split
            · have hnext : ({ c with pc := c.pc + 1 } : Cursor) = ⟨blk.scene, blk.testPc + 1⟩ :=
                cursor_eq hbSc.symm (by dsimp; omega)
              simp [hnext, hpend1]
            · have hnext : ({ c with pc := blk.skipTo } : Cursor) = ⟨blk.scene, blk.skipTo⟩ :=
                cursor_eq hbSc.symm rfl
              simp [hnext, hpendSkip]
          · by_cases h1 : c.pc = blk.testPc + 1
            · have hcur1 : a.cursor = some ⟨blk.scene, blk.testPc + 1⟩ := hca ▸ congrArg some (cursor_eq hbSc.symm h1)
              have h32z := hinvA.atSpendSet blk hbMem hcur1
              omega
            · have hsub : c.pc = blk.subPc := by omega
              have hcurS : a.cursor = some ⟨blk.scene, blk.subPc⟩ := hca ▸ congrArg some (cursor_eq hbSc.symm hsub)
              rw [hcurS, hpendSub] at hpa; omega
        | none =>
          simp only [hsb] at hop
          have hcurB : match b.cursor with | none => true | some cb => isOrbInterior cb.scene cb.pc == false := by
            by_cases hgt :
                (c.scene == 6429 && c.pc == 117) || (c.scene == 6429 && c.pc == 144) ||
                (c.scene == 6729 && c.pc == 80) || (c.scene == 6729 && c.pc == 107) ||
                (c.scene == 6802 && c.pc == 2157) || (c.scene == 6802 && c.pc == 2158) ||
                (c.scene == 6802 && c.pc == 2620)
            · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hgt
              rcases hgt with ((((((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; generalize (Expr.eval a.regs _ != 0) = cond; cases cond <;> rfl
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; generalize (Expr.eval a.regs _ != 0) = cond; cases cond <;> rfl
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; generalize (Expr.eval a.regs _ != 0) = cond; cases cond <;> rfl
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; generalize (Expr.eval a.regs _ != 0) = cond; cases cond <;> rfl
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; generalize (Expr.eval a.regs _ != 0) = cond; cases cond <;> rfl
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; rfl
              · rcases c with ⟨sc, pc⟩; dsimp only at h1 h2; subst h1; subst h2
                simp [orbOpOutsideBlock] at hop; rw [hop] at hexec
                cases act <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
                cases hexec; generalize (Expr.eval a.regs _ != 0) = cond; cases cond <;> rfl
            · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hgt
              obtain ⟨⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩, hn7⟩ := hgt
              simp only [orbOpOutsideBlock, hn1, hn2, hn3, hn4, hn5, hn6, hn7, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true] at hop
              have hfl := hop.2
              refine execute_cases (motive := fun op _ u =>
                (match op with
                  | .go dst => orbEdgeAllowed c.scene c.pc c.scene dst
                  | .test _ dst => orbEdgeAllowed c.scene c.pc c.scene (c.pc + 1) && orbEdgeAllowed c.scene c.pc c.scene dst
                  | .jump tid tpc => orbEdgeAllowed c.scene c.pc tid tpc
                  | .call tid tpc => orbEdgeAllowed c.scene c.pc tid tpc && orbEdgeAllowed c.scene c.pc c.scene (c.pc + 1) && !isOrbStrictRegion c.scene (c.pc + 1)
                  | .ret | .returnmenu => true
                  | _ => orbEdgeAllowed c.scene c.pc c.scene (c.pc + 1)) = true →
                match u.cursor with | none => true | some cb => isOrbInterior cb.scene cb.pc == false)
                hexec
                (set := fun _ _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (test := fun e _ hf' => by
                  simp only [Bool.and_eq_true, orbEdgeAllowed, Bool.not_eq_true'] at hf'
                  generalize (e.eval a.regs != 0) = cond
                  cases cond <;> simp [hf'.1.1.1.1.1.1, hf'.2.1.1.1.1.1])
                (go := fun _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (jump := fun _ _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (call := fun _ _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1.1.1])
                (ret := fun _ => by
                  cases hstk : a.stack with
                  | nil => rfl
                  | cons dest rest =>
                    have hd := (hinvA.stackOk dest (hstk ▸ List.mem_cons_self _ _)).1
                    simp only [isOrbStrictRegion, Bool.or_eq_false_iff] at hd
                    simp [hd.1.1.1.1])
                (returnmenu := fun _ => rfl)
                (narInterrupt := fun _ _ _ => rfl)
                (menuInterrupt := fun _ _ _ _ => rfl)
                (menuChoose := fun _ _ _ _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (syscom := fun _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (narAdvance := fun _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (event := fun _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (dialog := fun _ _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                (nameCheck := fun _ _ _ _ _ hf' => by simp only [orbEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at hf'; simp [hf'.1.1.1.1.1])
                hfl
          cases hcb : b.cursor with
          | none => rfl
          | some cb =>
            simp only [hcb, beq_iff_eq] at hcurB
            exact (not_orbInterior_implies hcurB).1

private theorem lightOrbs_at_13_gen {p : Program} {names : NameMode} {s : State}
    (hok : checkLightOrbs p = true)
    (reach : Reachable p {names} s)
    (h13 : s.regs.read ⟨.g, 0⟩ = 13) :
    s.regs.read ⟨.g, 32⟩ = 1 ∧ orbPending s.cursor = 0 ∧ ∀ f ∈ orbFlags, s.regs.read ⟨.g, f⟩ = 1 := by
  have hmono : checkMonotone p = true := by
    simp only [checkLightOrbs, Bool.and_eq_true] at hok; exact hok.1.1.1
  have hinv := checkLightOrbs_sound hok names reach
  have hbin : ∀ f ∈ orbFlags, s.regs.read ⟨.g, f⟩ = 0 ∨ s.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => (checkMonotone_sound hmono).2 names reach ⟨.g, f⟩ (orbFlags_subset_monotone f hf)
  have hbin32 : s.regs.read ⟨.g, 32⟩ = 0 ∨ s.regs.read ⟨.g, 32⟩ = 1 :=
    (checkMonotone_sound hmono).2 names reach ⟨.g, 32⟩ (by decide)
  have hsum := flagSum_bounds hbin
  have hlen : Int.ofNat orbFlags.length = 14 := rfl
  have heq := hinv.eq
  have h32_pend : s.regs.read ⟨.g, 32⟩ = 1 ∧ orbPending s.cursor = 0 := by
    rcases orbPending_cases s.cursor with hp0 | hp1 | ⟨hpm1, hsubCur⟩
    · rw [hp0, Int.add_zero] at heq
      rcases hbin32 with h32z | h32o
      · have h33z : s.regs.read ⟨.g, 33⟩ = 0 := by
          rcases hbin 33 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish33ReqSpend ho; omega
        have h10z : s.regs.read ⟨.g, 10⟩ = 0 := by
          rcases hbin 10 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish10ReqSpend ho; omega
        have := flagSum_orbFlags_le_12 hbin h33z h10z; omega
      · exact ⟨h32o, hp0⟩
    · rw [hp1] at heq
      rcases hbin32 with h32z | h32o
      · have h33z : s.regs.read ⟨.g, 33⟩ = 0 := by
          rcases hbin 33 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish33ReqSpend ho; omega
        have h10z : s.regs.read ⟨.g, 10⟩ = 0 := by
          rcases hbin 10 (by decide) with hz | ho
          · exact hz
          · have := hinv.wish10ReqSpend ho; omega
        have := flagSum_orbFlags_le_12 hbin h33z h10z; omega
      · omega
    · obtain ⟨h32o, h33z, h10z⟩ := hinv.atSpendSubNoWish hsubCur
      have := flagSum_orbFlags_le_12 hbin h33z h10z
      rw [hpm1] at heq; omega
  rw [h32_pend.2, Int.add_zero, h13, h32_pend.1] at heq
  have hsumEq : flagSum orbFlags s.regs = Int.ofNat orbFlags.length := by omega
  exact ⟨h32_pend.1, h32_pend.2, flagSum_eq_length_imp_all_one hbin hsumEq⟩

theorem thirteen_orbs_permanent_gen {p : Program} {names : NameMode} {s t : State}
    (hok : checkLightOrbs p = true)
    (reachS : Reachable p {names} s)
    (reachST : Reachable p s t)
    (h13 : s.regs.read ⟨.g, 0⟩ = 13) :
    t.regs.read ⟨.g, 0⟩ = 13 := by
  have hmono : checkMonotone p = true := by
    simp only [checkLightOrbs, Bool.and_eq_true] at hok; exact hok.1.1.1
  obtain ⟨h32S, hp0S, hall1S⟩ := lightOrbs_at_13_gen hok reachS h13
  have hall1T : ∀ f ∈ orbFlags, t.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => (checkMonotone_sound hmono).1 reachST ⟨.g, f⟩ (orbFlags_subset_monotone f hf) (hall1S f hf)
  have h32T : t.regs.read ⟨.g, 32⟩ = 1 :=
    (checkMonotone_sound hmono).1 reachST ⟨.g, 32⟩ (by decide) h32S
  have hsumT : flagSum orbFlags t.regs = 14 := by
    have := flagSum_of_all_one hall1T
    have hlen : Int.ofNat orbFlags.length = 14 := rfl
    omega
  have reachT := reachableTrans reachS reachST
  have hinvT := checkLightOrbs_sound hok names reachT
  suffices hpend0T : orbPending t.cursor = 0 by
    have heqT := hinvT.eq
    rw [hpend0T, Int.add_zero, hsumT, h32T] at heqT
    omega
  refine reachableIndFrom (P := fun u => orbPending u.cursor = 0) reachST hp0S fun {a b} hra hstep hpa => ?_
  have reachA := reachableTrans reachS hra
  exact orbPending_step_zero_of_all_one hok
    (checkLightOrbs_sound hok names reachA)
    (fun f hf => (checkMonotone_sound hmono).1 hra ⟨.g, f⟩ (orbFlags_subset_monotone f hf) (hall1S f hf))
    ((checkMonotone_sound hmono).1 hra ⟨.g, 32⟩ (by decide) h32S)
    hpa hstep

/-- Permanence of 13 Light Orbs: once a player holds all 13 Light Orbs (`G[0] = 13`),
every future reachable state (across all routes, interrupts, and re-entries) still
holds all 13 Light Orbs. -/
theorem thirteen_orbs_permanent {names : NameMode} {s t : State}
    (reachS : Reachable Generated.program {names} s)
    (reachST : Reachable Generated.program s t)
    (h13 : s.regs.read ⟨.g, 0⟩ = 13) :
    t.regs.read ⟨.g, 0⟩ = 13 :=
  thirteen_orbs_permanent_gen generated_checkLightOrbs reachS reachST h13

/-! ## Layer 4: Endings, All-Lights, True End, and Title Mode Prerequisites

We prove across ALL reachable states of CLANNAD (any name mode, arbitrary legal interrupts,
arbitrary title re-entries):
- `allLights_requires_13_orbs`: `G[115] = 1 → G[0] = 13`
- `trueEnd_scene_requires_13_orbs`: `s.cursor = some ⟨6803, pc⟩ → G[0] = 13`
- `trueEnd_requires_13_orbs`: `G[116] = 1 → G[0] = 13`
- `trueEnd_flag_requires_clear`: `G[45] = 1 → G[0] = 13 ∧ G[43] = 1`
- `titleMode_prerequisites`: `0 ≤ G[1007] ≤ 3`, `2 ≤ G[1007]` forces all 12 School Life
  route clear flags = `1`, and `G[1007] = 3` forces `G[45] = 1 ∧ G[0] = 13`.
-/

/-- The 12 School Life clear flags required to unlock AFTER STORY (`G[1007] ≥ 2`). -/
def schoolClearFlags : List Nat := [1, 2, 3, 4, 5, 6, 9, 12, 13, 15, 30, 31]

def promo2Guard : Expr :=
  .bin .and (.bin .lt (.read ⟨.g, 1007⟩) (.lit 2))
    (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and (.bin .and
      (.bin .and (.bin .and (.bin .and
        (.bin .eq (.read ⟨.g, 1⟩) (.lit 1))
        (.bin .eq (.read ⟨.g, 2⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 3⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 4⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 5⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 6⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 9⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 12⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 13⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 15⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 30⟩) (.lit 1)))
        (.bin .eq (.read ⟨.g, 31⟩) (.lit 1)))

def promo3Guard : Expr :=
  .bin .and (.bin .ge (.read ⟨.g, 1007⟩) (.lit 2))
    (.bin .and (.bin .lt (.read ⟨.g, 1007⟩) (.lit 3))
      (.bin .eq (.read ⟨.g, 45⟩) (.lit 1)))

def isEndScene (sc : Nat) : Bool := sc == 6801 || sc == 6803 || sc == 9079

def inAllLights (sc pc : Nat) : Bool := sc == 9079 && 7 ≤ pc && pc ≤ 11
def inTrueEndGate (sc pc : Nat) : Bool := sc == 6801 && pc == 2105
def inTrueEndScene (sc : Nat) : Bool := sc == 6803
def inTrueEndPostClear (sc pc : Nat) : Bool := sc == 6803 && 88 ≤ pc

def endWriteAllowed (sc pc : Nat) (r : Slot) : Bool :=
  r != ⟨.g, 1007⟩ &&
  (r == ⟨.g, 115⟩ → inAllLights sc pc) &&
  (r == ⟨.g, 116⟩ → inTrueEndScene sc) &&
  (r == ⟨.g, 45⟩ → inTrueEndPostClear sc pc)

def endEdgeAllowed (sc pc tid tpc : Nat) : Bool :=
  (inAllLights tid tpc → inAllLights sc pc) &&
  !inTrueEndGate tid tpc &&
  (inTrueEndScene tid → inTrueEndScene sc) &&
  (inTrueEndPostClear tid tpc → inTrueEndPostClear sc pc)

def endOpNonEnd (op : Op) : Bool :=
  match op with
  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. =>
    r != ⟨.g, 1007⟩ && r != ⟨.g, 115⟩ && r != ⟨.g, 116⟩ && r != ⟨.g, 45⟩
  | .jump tid tpc | .call tid tpc =>
    !inAllLights tid tpc && !inTrueEndGate tid tpc && !inTrueEndScene tid
  | _ => true

def endOpOk (sc pc : Nat) (op : Op) : Bool :=
  if sc == 9079 && pc == 6 then
    op == .test (.bin .eq (.read ⟨.g, 0⟩) (.lit 13)) 12
  else if sc == 6801 && pc == 2104 then
    op == .test (.bin .eq (.read ⟨.g, 0⟩) (.lit 13)) 2106
  else if sc == 6801 && pc == 2105 then
    op == .jump 6803 0
  else if sc == 6803 && pc == 87 then
    op == .set ⟨.g, 43⟩ (.lit 1)
  else
    let wrOk := match op with
      | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => endWriteAllowed sc pc r
      | _ => true
    let flowOk := match op with
      | .go dst => endEdgeAllowed sc pc sc dst
      | .test _ dst => endEdgeAllowed sc pc sc (pc + 1) && endEdgeAllowed sc pc sc dst
      | .jump tid tpc => endEdgeAllowed sc pc tid tpc
      | .call tid tpc =>
        endEdgeAllowed sc pc tid tpc && endEdgeAllowed sc pc sc (pc + 1) &&
        !inAllLights sc (pc + 1) && !inTrueEndGate sc (pc + 1)
      | .ret | .returnmenu => true
      | _ => endEdgeAllowed sc pc sc (pc + 1)
    wrOk && flowOk

def endNarOk (sc base n : Nat) : Bool :=
  if !isEndScene sc || n == 0 then true
  else
    let hi := base + n - 1
    !(sc == 9079 && rangeOverlaps base hi 6 6) &&
    !(sc == 6801 && rangeOverlaps base hi 2104 2105) &&
    !(sc == 6803 && rangeOverlaps base hi 87 87)

def checkSceneEnd (sc : Scene) : Bool :=
  if isEndScene sc.id then
    checkCodeAt 0 (fun pc i => endOpOk sc.id pc i.op) (endNarOk sc.id) sc.stream
  else
    sc.stream.checkExplicit (fun i => endOpNonEnd i.op)

def endPromoOk (pr : Promotion) : Bool :=
  pr.mode == 0 || pr.mode == 1 ||
  (pr.mode == 2 && pr.guard == promo2Guard) ||
  (pr.mode == 3 && pr.guard == promo3Guard)

def checkEndings (p : Program) : Bool :=
  checkLightOrbs p &&
  (p.mode == ⟨.g, 1007⟩) &&
  p.promotions.all endPromoOk &&
  p.entries.all (fun e => !inAllLights e.scene 0 && !inTrueEndGate e.scene 0 && !inTrueEndScene e.scene) &&
  p.sceneList.all checkSceneEnd

private theorem schoolClearFlags_subset_monotone :
    ∀ f ∈ schoolClearFlags, isMonotoneSlot ⟨.g, f⟩ = true := by decide

private theorem eval_bin_and_ne_zero {r : Store} {e1 e2 : Expr}
    (h : ((Expr.bin .and e1 e2).eval r != 0) = true) :
    (e1.eval r != 0) = true ∧ (e2.eval r != 0) = true := by
  simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at h ⊢
  by_cases h1 : e1.eval r = 0
  · simp [h1] at h
  · by_cases h2 : e2.eval r = 0
    · simp [h1, h2] at h
    · exact ⟨h1, h2⟩

private theorem eval_bin_eq_lit_ne_zero {r : Store} {sl : Slot} {v : Int}
    (h : ((Expr.bin .eq (.read sl) (.lit v)).eval r != 0) = true) :
    r.read sl = v := by
  simp only [Expr.eval, truth, bne_iff_ne, ne_eq] at h
  exact Decidable.byContradiction fun hne => by
    have : (r.read sl == v) = false := beq_false_of_ne hne
    simp [this] at h

private theorem eval_bin_ge_lit_ne_zero {r : Store} {sl : Slot} {v : Int}
    (h : ((Expr.bin .ge (.read sl) (.lit v)).eval r != 0) = true) :
    v ≤ r.read sl := by
  simp only [Expr.eval, truth, ge_iff_le, bne_iff_ne, ne_eq] at h
  exact Decidable.byContradiction fun hlt => by simp [hlt] at h

private theorem promo2Guard_sound {r : Store} (h : (promo2Guard.eval r != 0) = true) :
    ∀ f ∈ schoolClearFlags, r.read ⟨.g, f⟩ = 1 := by
  unfold promo2Guard at h
  have h0 := (eval_bin_and_ne_zero h).2
  obtain ⟨h0, h31⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h30⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h15⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h13⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h12⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h9⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h6⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h5⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h4⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h0, h3⟩ := eval_bin_and_ne_zero h0
  obtain ⟨h1, h2⟩ := eval_bin_and_ne_zero h0
  intro f hf
  simp only [schoolClearFlags, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact eval_bin_eq_lit_ne_zero h1
  · exact eval_bin_eq_lit_ne_zero h2
  · exact eval_bin_eq_lit_ne_zero h3
  · exact eval_bin_eq_lit_ne_zero h4
  · exact eval_bin_eq_lit_ne_zero h5
  · exact eval_bin_eq_lit_ne_zero h6
  · exact eval_bin_eq_lit_ne_zero h9
  · exact eval_bin_eq_lit_ne_zero h12
  · exact eval_bin_eq_lit_ne_zero h13
  · exact eval_bin_eq_lit_ne_zero h15
  · exact eval_bin_eq_lit_ne_zero h30
  · exact eval_bin_eq_lit_ne_zero h31

private theorem promo3Guard_sound {r : Store} (h : (promo3Guard.eval r != 0) = true) :
    2 ≤ r.read ⟨.g, 1007⟩ ∧ r.read ⟨.g, 45⟩ = 1 := by
  unfold promo3Guard at h
  obtain ⟨hge, hrest⟩ := eval_bin_and_ne_zero h
  obtain ⟨_, h45⟩ := eval_bin_and_ne_zero hrest
  exact ⟨eval_bin_ge_lit_ne_zero hge, eval_bin_eq_lit_ne_zero h45⟩

private theorem endOpNonEnd_implies_endOpOk {sc pc : Nat} {op : Op}
    (hns : isEndScene sc = false) (hok : endOpNonEnd op = true) :
    endOpOk sc pc op = true := by
  simp only [isEndScene, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hns
  obtain ⟨⟨hne6801, hne6803⟩, hne9079⟩ := hns
  have hb1 : (sc == 9079) = false := beq_false_of_ne hne9079
  have hb2 : (sc == 6801) = false := beq_false_of_ne hne6801
  have hb3 : (sc == 6803) = false := beq_false_of_ne hne6803
  have hedgeLocal : ∀ dst, endEdgeAllowed sc pc sc dst = true := fun dst => by
    simp [endEdgeAllowed, inAllLights, inTrueEndGate, inTrueEndScene, inTrueEndPostClear, hb1, hb2, hb3]
  have hnl1 : inAllLights sc (pc + 1) = false := by simp [inAllLights, hb1]
  have hng1 : inTrueEndGate sc (pc + 1) = false := by simp [inTrueEndGate, hb2]
  simp only [endOpOk, hb1, hb2, hb3, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases op <;> simp only [endOpNonEnd] at hok
  · simp only [Bool.and_eq_true, bne_iff_ne] at hok
    simp [endWriteAllowed, hok.1.1.1, beq_false_of_ne hok.1.1.2, beq_false_of_ne hok.1.2,
      beq_false_of_ne hok.2, hedgeLocal]
  · simp [hedgeLocal]
  · simp [hedgeLocal]
  · rename_i tid tpc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hne : tid ≠ 6803 := by simpa [inTrueEndScene] using hok.2
    simp [endEdgeAllowed, hok.1.1, hok.1.2, inTrueEndScene, inTrueEndPostClear, beq_false_of_ne hne]
  · rename_i tid tpc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok
    have hne : tid ≠ 6803 := by simpa [inTrueEndScene] using hok.2
    simp [endEdgeAllowed, hok.1.1, hok.1.2, inTrueEndScene, inTrueEndPostClear, beq_false_of_ne hne,
      hedgeLocal, hnl1, hng1, hne6803]
  · rfl
  · rfl
  · simp [hedgeLocal]
  · simp only [Bool.and_eq_true, bne_iff_ne] at hok
    simp [endWriteAllowed, hok.1.1.1, beq_false_of_ne hok.1.1.2, beq_false_of_ne hok.1.2,
      beq_false_of_ne hok.2, hedgeLocal]
  · simp [hedgeLocal]
  · simp [hedgeLocal]
  · simp only [Bool.and_eq_true, bne_iff_ne] at hok
    simp [endWriteAllowed, hok.1.1.1, beq_false_of_ne hok.1.1.2, beq_false_of_ne hok.1.2,
      beq_false_of_ne hok.2, hedgeLocal]
  · simp only [Bool.and_eq_true, bne_iff_ne] at hok
    simp [endWriteAllowed, hok.1.1.1, beq_false_of_ne hok.1.1.2, beq_false_of_ne hok.1.2,
      beq_false_of_ne hok.2, hedgeLocal]

private theorem endNarOk_implies_opOk (sc b n q : Nat) (hnar : endNarOk sc b n = true)
    (hlo : b ≤ q) (hhi : q < b + n) (line serial : Nat) :
    endOpOk sc q (Instr.mk line (.nar (some serial))).op = true := by
  by_cases hsc : isEndScene sc = true
  · have hn0b : (n == 0) = false := beq_false_of_ne (by omega)
    simp only [endNarOk, hsc, Bool.not_true, hn0b, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      Bool.and_eq_true, Bool.not_eq_true', rangeOverlaps, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnar
    obtain ⟨⟨h9079, h6801⟩, h6803⟩ := hnar
    have hn1 : (sc == 9079 && q == 6) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases h9079 with h | h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    have hn2 : (sc == 6801 && q == 2104) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases h6801 with h | h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    have hn3 : (sc == 6801 && q == 2105) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases h6801 with h | h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    have hn4 : (sc == 6803 && q == 87) = false := by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases h6803 with h | h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    simp only [endOpOk, hn1, hn2, hn3, hn4, Bool.false_eq_true, ↓reduceIte, Bool.true_and,
      endEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨⟨⟨?_, ?_⟩, id⟩, ?_⟩
    · intro h
      simp only [inAllLights, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
      rcases h9079 with hne | hlt | hgt
      · exact False.elim (hne h.1.1)
      · exact ⟨⟨h.1.1, by omega⟩, by omega⟩
      · exact ⟨⟨h.1.1, by omega⟩, by omega⟩
    · simp only [inTrueEndGate, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      rcases h6801 with hne | hlt | hgt
      · exact Or.inl hne
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
    · intro h
      simp only [inTrueEndPostClear, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
      rcases h6803 with hne | hlt | hgt
      · exact False.elim (hne h.1)
      · exact ⟨h.1, by omega⟩
      · exact ⟨h.1, by omega⟩
  · simp only [Bool.not_eq_true] at hsc
    exact endOpNonEnd_implies_endOpOk (op := .nar (some serial)) hsc rfl

private theorem checkSceneEnd_sound {p : Program} {c : Cursor} {ins : Instr}
    (passed : p.sceneList.all checkSceneEnd = true) (fetched : p.fetch c = some ins) :
    endOpOk c.scene c.pc ins.op = true := by
  unfold Program.fetch at fetched
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at fetched
  | some sc =>
    have hmem := List.mem_of_find?_eq_some hs
    have hbeq := List.find?_some hs
    have hid : sc.id = c.scene := eq_of_beq hbeq
    have hsc := List.all_eq_true.mp passed sc hmem
    unfold checkSceneEnd at hsc
    split at hsc
    · have hres := checkCodeAt_sound hsc (endNarOk_implies_opOk sc.id) (by simpa [hs] using fetched)
      simpa [hid] using hres
    · rename_i hns
      simp only [Bool.not_eq_true] at hns
      have hres := Code.checkExplicit_sound hsc (fun _ _ => rfl) (by simpa [hs] using fetched)
      rw [← hid]
      exact endOpNonEnd_implies_endOpOk hns hres

/-- Inductive invariant for All-Lights (`G[115]`), True End (`scene 6803`, `G[116]`, `G[45]`),
and Title Mode (`G[1007]`) prerequisites. -/
structure EndInv (s : State) : Prop where
  allLightsReq13 : s.regs.read ⟨.g, 115⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13
  trueEndAchReq13 : s.regs.read ⟨.g, 116⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13
  trueEndFlagReq : s.regs.read ⟨.g, 45⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13 ∧ s.regs.read ⟨.g, 43⟩ = 1
  modeNonneg : 0 ≤ s.regs.read ⟨.g, 1007⟩
  modeLe3 : s.regs.read ⟨.g, 1007⟩ ≤ 3
  mode2Req : 2 ≤ s.regs.read ⟨.g, 1007⟩ → ∀ f ∈ schoolClearFlags, s.regs.read ⟨.g, f⟩ = 1
  mode3Req : s.regs.read ⟨.g, 1007⟩ = 3 → s.regs.read ⟨.g, 45⟩ = 1 ∧ s.regs.read ⟨.g, 0⟩ = 13
  inAllLightsOk : ∀ c, s.cursor = some c → inAllLights c.scene c.pc = true → s.regs.read ⟨.g, 0⟩ = 13
  inGate6801Ok : ∀ c, s.cursor = some c → inTrueEndGate c.scene c.pc = true → s.regs.read ⟨.g, 0⟩ = 13
  inScene6803Ok : ∀ c, s.cursor = some c → inTrueEndScene c.scene = true → s.regs.read ⟨.g, 0⟩ = 13
  inPostClear6803Ok : ∀ c, s.cursor = some c → inTrueEndPostClear c.scene c.pc = true → s.regs.read ⟨.g, 43⟩ = 1
  stackOk : ∀ c ∈ s.stack,
    inAllLights c.scene c.pc = false ∧
    inTrueEndGate c.scene c.pc = false ∧
    (inTrueEndScene c.scene = true → s.regs.read ⟨.g, 0⟩ = 13) ∧
    (inTrueEndPostClear c.scene c.pc = true → s.regs.read ⟨.g, 43⟩ = 1)

private theorem endInv_title {p : Program} {s : State}
    (hmode : p.mode = ⟨.g, 1007⟩)
    (hpromos : p.promotions.all endPromoOk = true)
    (h : EndInv s) : EndInv (title p s) := by
  -- Helper: foldl of promotions preserves mode invariants while leaving all other global slots unchanged!
  suffices hfold : ∀ (ps : List Promotion) (r : Store),
      (∀ pr ∈ ps, endPromoOk pr = true) →
      (r.read ⟨.g, 115⟩ = 1 → r.read ⟨.g, 0⟩ = 13) →
      (r.read ⟨.g, 116⟩ = 1 → r.read ⟨.g, 0⟩ = 13) →
      (r.read ⟨.g, 45⟩ = 1 → r.read ⟨.g, 0⟩ = 13 ∧ r.read ⟨.g, 43⟩ = 1) →
      0 ≤ r.read ⟨.g, 1007⟩ →
      r.read ⟨.g, 1007⟩ ≤ 3 →
      (2 ≤ r.read ⟨.g, 1007⟩ → ∀ f ∈ schoolClearFlags, r.read ⟨.g, f⟩ = 1) →
      (r.read ⟨.g, 1007⟩ = 3 → r.read ⟨.g, 45⟩ = 1 ∧ r.read ⟨.g, 0⟩ = 13) →
      let r' := ps.foldl (fun acc pr => if pr.guard.eval acc != 0 then acc.write ⟨.g, 1007⟩ pr.mode else acc) r
      (r'.read ⟨.g, 115⟩ = 1 → r'.read ⟨.g, 0⟩ = 13) ∧
      (r'.read ⟨.g, 116⟩ = 1 → r'.read ⟨.g, 0⟩ = 13) ∧
      (r'.read ⟨.g, 45⟩ = 1 → r'.read ⟨.g, 0⟩ = 13 ∧ r'.read ⟨.g, 43⟩ = 1) ∧
      0 ≤ r'.read ⟨.g, 1007⟩ ∧
      r'.read ⟨.g, 1007⟩ ≤ 3 ∧
      (2 ≤ r'.read ⟨.g, 1007⟩ → ∀ f ∈ schoolClearFlags, r'.read ⟨.g, f⟩ = 1) ∧
      (r'.read ⟨.g, 1007⟩ = 3 → r'.read ⟨.g, 45⟩ = 1 ∧ r'.read ⟨.g, 0⟩ = 13) by
    have hps : ∀ pr ∈ p.promotions.toList, endPromoOk pr = true :=
      fun pr hmem => Array.all_eq_true_iff_forall_mem.mp hpromos pr (Array.mem_def.mpr hmem)
    have hpers : ∀ k, Store.read (s.regs.filter (·.1.bank == .g)) ⟨.g, k⟩ = s.regs.read ⟨.g, k⟩ :=
      fun k => Store.read_persistent s.regs k
    have hres := hfold p.promotions.toList (s.regs.filter (·.1.bank == .g)) hps
      (by simpa [hpers] using h.allLightsReq13)
      (by simpa [hpers] using h.trueEndAchReq13)
      (by simpa [hpers] using h.trueEndFlagReq)
      (by simpa [hpers] using h.modeNonneg)
      (by simpa [hpers] using h.modeLe3)
      (by intro h2 f hf; rw [hpers]; exact h.mode2Req (by rwa [← hpers]) f hf)
      (by simpa [hpers] using h.mode3Req)
    have hregs : (title p s).regs = p.promotions.toList.foldl
        (fun (acc : Store) pr => if pr.guard.eval acc != 0 then acc.write ⟨.g, 1007⟩ pr.mode else acc)
        (s.regs.filter (·.1.bank == .g)) := by
      simp [title, titleUpdate, hmode, Array.foldl_toList]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hregs]; exact hres.1
    · rw [hregs]; exact hres.2.1
    · rw [hregs]; exact hres.2.2.1
    · rw [hregs]; exact hres.2.2.2.1
    · rw [hregs]; exact hres.2.2.2.2.1
    · rw [hregs]; exact hres.2.2.2.2.2.1
    · rw [hregs]; exact hres.2.2.2.2.2.2
    · intro _ hc; cases hc
    · intro _ hc; cases hc
    · intro _ hc; cases hc
    · intro _ hc; cases hc
    · intro _ hc; cases hc
  intro ps
  induction ps with
  | nil => intro r _ h1 h2 h3 h4 h5 h6 h7; exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  | cons pr rest ih =>
    intro r hok h1 h2 h3 h4 h5 h6 h7
    dsimp only [List.foldl]
    have hpr := hok pr (List.mem_cons_self _ _)
    have hrest : ∀ x ∈ rest, endPromoOk x = true := fun x hx => hok x (List.mem_cons_of_mem _ hx)
    by_cases hg : (pr.guard.eval r != 0) = true
    · rw [if_pos hg]
      have hne0 : (⟨.g, 0⟩ : Slot) ≠ ⟨.g, 1007⟩ := by decide
      have hne43 : (⟨.g, 43⟩ : Slot) ≠ ⟨.g, 1007⟩ := by decide
      have hne45 : (⟨.g, 45⟩ : Slot) ≠ ⟨.g, 1007⟩ := by decide
      have hne115 : (⟨.g, 115⟩ : Slot) ≠ ⟨.g, 1007⟩ := by decide
      have hne116 : (⟨.g, 116⟩ : Slot) ≠ ⟨.g, 1007⟩ := by decide
      have hneSc : ∀ f ∈ schoolClearFlags, (⟨.g, f⟩ : Slot) ≠ ⟨.g, 1007⟩ := by
        intro f hf e
        have hidx : f = 1007 := by injection e
        rw [hidx] at hf; exact absurd hf (by decide)
      have hpr' : pr.mode = 0 ∨ pr.mode = 1 ∨ (pr.mode = 2 ∧ pr.guard = promo2Guard) ∨
          (pr.mode = 3 ∧ pr.guard = promo3Guard) := by
        simp only [endPromoOk, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hpr
        rcases hpr with ((ht | ht) | h2') | h3'
        · exact Or.inl ht
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr (Or.inl h2'))
        · exact Or.inr (Or.inr (Or.inr h3'))
      refine ih _ hrest
        (by simpa [Store.read_write, hne115, hne0] using h1)
        (by simpa [Store.read_write, hne116, hne0] using h2)
        (by simpa [Store.read_write, hne45, hne0, hne43] using h3)
        ?_ ?_ ?_ ?_
      · rcases hpr' with ht | ht | ⟨ht, _⟩ | ⟨ht, _⟩ <;> (simp only [Store.read_write, ↓reduceIte, ht]; omega)
      · rcases hpr' with ht | ht | ⟨ht, _⟩ | ⟨ht, _⟩ <;> (simp only [Store.read_write, ↓reduceIte, ht]; omega)
      · intro hge f hf
        rw [Store.read_write, if_neg (hneSc f hf)]
        rcases hpr' with ht | ht | ⟨ht, hgd⟩ | ⟨ht, hgd⟩
        · simp only [Store.read_write, ↓reduceIte, ht] at hge; omega
        · simp only [Store.read_write, ↓reduceIte, ht] at hge; omega
        · exact promo2Guard_sound (by rwa [← hgd]) f hf
        · exact h6 (promo3Guard_sound (by rwa [← hgd])).1 f hf
      · intro heq3
        rw [Store.read_write, if_neg hne45, Store.read_write, if_neg hne0]
        rcases hpr' with ht | ht | ⟨ht, _⟩ | ⟨ht, hgd⟩
        · simp only [Store.read_write, ↓reduceIte, ht] at heq3; omega
        · simp only [Store.read_write, ↓reduceIte, ht] at heq3; omega
        · simp only [Store.read_write, ↓reduceIte, ht] at heq3; omega
        · have h45 := (promo3Guard_sound (by rwa [← hgd])).2
          exact ⟨h45, (h3 h45).1⟩
    · rw [if_neg hg]
      exact ih r hrest h1 h2 h3 h4 h5 h6 h7

private theorem end_step {p : Program} {names : NameMode} {s t : State}
    (hok : checkEndings p = true)
    (hreach : Reachable p {names} s)
    (step : Step p s t) (h : EndInv s) : EndInv t := by
  simp only [checkEndings, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨horb, hmode⟩, hpromos⟩, hentries⟩, hprog⟩ := hok
  have hmono : checkMonotone p = true := by
    simp only [checkLightOrbs, Bool.and_eq_true] at horb; exact horb.1.1.1
  have h13pres : s.regs.read ⟨.g, 0⟩ = 13 → t.regs.read ⟨.g, 0⟩ = 13 :=
    fun h13 => thirteen_orbs_permanent_gen horb hreach (.cons step (.refl _)) h13
  have h43pres : s.regs.read ⟨.g, 43⟩ = 1 → t.regs.read ⟨.g, 43⟩ = 1 :=
    fun h43 => (checkMonotone_sound hmono).1 (.cons step (.refl _)) ⟨.g, 43⟩ (by decide) h43
  have h45pres : s.regs.read ⟨.g, 45⟩ = 1 → t.regs.read ⟨.g, 45⟩ = 1 :=
    fun h45 => (checkMonotone_sound hmono).1 (.cons step (.refl _)) ⟨.g, 45⟩ (by decide) h45
  have hscPres : (∀ f ∈ schoolClearFlags, s.regs.read ⟨.g, f⟩ = 1) →
      (∀ f ∈ schoolClearFlags, t.regs.read ⟨.g, f⟩ = 1) :=
    fun hall f hf => (checkMonotone_sound hmono).1 (.cons step (.refl _)) ⟨.g, f⟩
      (schoolClearFlags_subset_monotone f hf) (hall f hf)
  obtain ⟨a, ha⟩ := step
  cases cur : s.cursor with
  | none =>
    simp only [transition, cur, enterTitle, Option.bind_eq_bind] at ha
    cases a <;> try contradiction
    rename_i i
    cases he : p.entries[i]? with
    | none => simp [he] at ha
    | some e =>
      simp only [he, Option.bind, guard, Option.pure_def] at ha
      by_cases hg : (e.guard.eval s.regs != 0) = true
      · simp only [hg, ↓reduceIte] at ha; cases ha
        have heOut := Array.all_eq_true_iff_forall_mem.mp hentries e (Array.mem_of_getElem? he)
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at heOut
        have hp : ∀ k, Store.read (s.regs.filter (·.1.bank == .g)) ⟨.g, k⟩ = s.regs.read ⟨.g, k⟩ :=
          fun k => Store.read_persistent s.regs k
        refine ⟨by simpa [hp] using h.allLightsReq13, by simpa [hp] using h.trueEndAchReq13,
          by simpa [hp] using h.trueEndFlagReq, by simpa [hp] using h.modeNonneg,
          by simpa [hp] using h.modeLe3,
          (fun h2 f hf => by rw [hp]; exact h.mode2Req (by rwa [← hp]) f hf),
          by simpa [hp] using h.mode3Req,
          (fun c hc hl => by cases hc; simp [heOut.1.1] at hl),
          (fun c hc hg' => by cases hc; simp [heOut.1.2] at hg'),
          (fun c hc hs' => by cases hc; simp [heOut.2] at hs'),
          (fun c hc hp' => by cases hc; simp only [inTrueEndPostClear, Bool.and_eq_true] at hp'; simp [inTrueEndScene] at heOut; simp [heOut.2] at hp'),
          (fun _ hc => by cases hc)⟩
      · simp only [hg, Bool.false_eq_true, ↓reduceIte, failure] at ha; contradiction
  | some c =>
    cases hf : p.fetch c with
    | none => simp [transition, cur, hf] at ha
    | some ins =>
      have hop := checkSceneEnd_sound hprog hf
      have hexec : execute p s c ins.op a = some t := by simpa [transition, cur, hf] using ha
      -- Handle the 4 explicit gate instructions first:
      by_cases hg1 : c.scene = 9079 ∧ c.pc = 6
      · obtain ⟨hsc, hpc⟩ := hg1
        simp only [endOpOk, hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
        rw [hop] at hexec
        cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
        cases hexec
        split
        · rename_i htrue
          have h13 : s.regs.read ⟨.g, 0⟩ = 13 := eval_bin_eq_lit_ne_zero htrue
          refine ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
            h.mode2Req, h.mode3Req, fun _ _ _ => h13,
            fun c' hc' hg' => by cases hc'; simp [inTrueEndGate, hsc] at hg',
            fun c' hc' hs' => by cases hc'; simp [inTrueEndScene, hsc] at hs',
            fun c' hc' hp' => by cases hc'; simp [inTrueEndPostClear, hsc] at hp',
            h.stackOk⟩
        · refine ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
            h.mode2Req, h.mode3Req,
            fun c' hc' hl => by cases hc'; simp [inAllLights, hsc] at hl,
            fun c' hc' hg' => by cases hc'; simp [inTrueEndGate, hsc] at hg',
            fun c' hc' hs' => by cases hc'; simp [inTrueEndScene, hsc] at hs',
            fun c' hc' hp' => by cases hc'; simp [inTrueEndPostClear, hsc] at hp',
            h.stackOk⟩
      · by_cases hg2 : c.scene = 6801 ∧ c.pc = 2104
        · obtain ⟨hsc, hpc⟩ := hg2
          have hne1 : (c.scene == 9079 && c.pc == 6) = false := by simp [hsc]
          simp only [endOpOk, hne1, Bool.false_eq_true, ↓reduceIte] at hop
          simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
          rw [hop] at hexec
          cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
          cases hexec
          split
          · rename_i htrue
            have h13 : s.regs.read ⟨.g, 0⟩ = 13 := eval_bin_eq_lit_ne_zero htrue
            refine ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
              h.mode2Req, h.mode3Req,
              fun c' hc' hl => by cases hc'; simp [inAllLights, hsc] at hl,
              fun _ _ _ => h13,
              fun c' hc' hs' => by cases hc'; simp [inTrueEndScene, hsc] at hs',
              fun c' hc' hp' => by cases hc'; simp [inTrueEndPostClear, hsc] at hp',
              h.stackOk⟩
          · refine ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
              h.mode2Req, h.mode3Req,
              fun c' hc' hl => by cases hc'; simp [inAllLights, hsc] at hl,
              fun c' hc' hg' => by cases hc'; simp [inTrueEndGate, hsc] at hg',
              fun c' hc' hs' => by cases hc'; simp [inTrueEndScene, hsc] at hs',
              fun c' hc' hp' => by cases hc'; simp [inTrueEndPostClear, hsc] at hp',
              h.stackOk⟩
        · by_cases hg3 : c.scene = 6801 ∧ c.pc = 2105
          · obtain ⟨hsc, hpc⟩ := hg3
            have hne1 : (c.scene == 9079 && c.pc == 6) = false := by simp [hsc]
            have hne2 : (c.scene == 6801 && c.pc == 2104) = false := by simp [hsc, hpc]
            simp only [endOpOk, hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hop
            simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
            rw [hop] at hexec
            cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
            cases hexec
            have h13 : s.regs.read ⟨.g, 0⟩ = 13 := h.inGate6801Ok c cur (by simp [inTrueEndGate, hsc, hpc])
            refine ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
              h.mode2Req, h.mode3Req,
              fun c' hc' hl => by cases hc'; simp [inAllLights] at hl,
              fun c' hc' hg' => by cases hc'; simp [inTrueEndGate] at hg',
              fun _ _ _ => h13,
              fun c' hc' hp' => by cases hc'; simp [inTrueEndPostClear] at hp',
              h.stackOk⟩
          · by_cases hg4 : c.scene = 6803 ∧ c.pc = 87
            · obtain ⟨hsc, hpc⟩ := hg4
              have hne1 : (c.scene == 9079 && c.pc == 6) = false := by simp [hsc]
              have hne2 : (c.scene == 6801 && c.pc == 2104) = false := by simp [hsc]
              have hne3 : (c.scene == 6801 && c.pc == 2105) = false := by simp [hsc]
              simp only [endOpOk, hne1, hne2, hne3, Bool.false_eq_true, ↓reduceIte] at hop
              simp only [hsc, hpc, beq_self_eq_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hop
              rw [hop] at hexec
              cases a <;> simp only [execute, Option.pure_def] at hexec <;> try contradiction
              cases hexec
              have h13 : s.regs.read ⟨.g, 0⟩ = 13 := h.inScene6803Ok c cur (by simp [inTrueEndScene, hsc])
              have hne0 : (⟨.g, 0⟩ : Slot) ≠ ⟨.g, 43⟩ := by decide
              have hne45 : (⟨.g, 45⟩ : Slot) ≠ ⟨.g, 43⟩ := by decide
              have hne115 : (⟨.g, 115⟩ : Slot) ≠ ⟨.g, 43⟩ := by decide
              have hne116 : (⟨.g, 116⟩ : Slot) ≠ ⟨.g, 43⟩ := by decide
              have hne1007 : (⟨.g, 1007⟩ : Slot) ≠ ⟨.g, 43⟩ := by decide
              refine ⟨by simpa [Expr.eval, Store.read_write, hne115, hne0] using h.allLightsReq13,
                by simpa [Expr.eval, Store.read_write, hne116, hne0] using h.trueEndAchReq13,
                fun _ => by simp [Expr.eval, Store.read_write, hne0, h13],
                by simpa [Expr.eval, Store.read_write, hne1007] using h.modeNonneg,
                by simpa [Expr.eval, Store.read_write, hne1007] using h.modeLe3,
                fun h2 f hf => by
                  have h2' : 2 ≤ s.regs.read ⟨.g, 1007⟩ := by simpa [Expr.eval, Store.read_write, hne1007] using h2
                  exact hscPres (h.mode2Req h2') f hf,
                by simpa [Expr.eval, Store.read_write, hne1007, hne45, hne0] using h.mode3Req,
                fun c' hc' hl => by cases hc'; simp [inAllLights, hsc] at hl,
                fun c' hc' hg' => by cases hc'; simp [inTrueEndGate, hsc] at hg',
                fun _ _ _ => by simp [Expr.eval, Store.read_write, hne0, h13],
                fun _ _ _ => by simp [Expr.eval, Store.read_write],
                fun x hx => ⟨(h.stackOk x hx).1, (h.stackOk x hx).2.1,
                  fun hs' => by simp [Expr.eval, Store.read_write, hne0, (h.stackOk x hx).2.2.1 hs'],
                  fun _ => by simp [Expr.eval, Store.read_write]⟩⟩
            · -- Generic non-gate instruction:
              have hnotG :
                  (c.scene == 9079 && c.pc == 6) = false ∧ (c.scene == 6801 && c.pc == 2104) = false ∧
                  (c.scene == 6801 && c.pc == 2105) = false ∧ (c.scene == 6803 && c.pc == 87) = false := by
                refine ⟨?_, ?_, ?_, ?_⟩
                · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_cases h1 : c.scene = 9079
                  · exact Or.inr (fun h2 => hg1 ⟨h1, h2⟩)
                  · exact Or.inl h1
                · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_cases h1 : c.scene = 6801
                  · exact Or.inr (fun h2 => hg2 ⟨h1, h2⟩)
                  · exact Or.inl h1
                · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_cases h1 : c.scene = 6801
                  · exact Or.inr (fun h2 => hg3 ⟨h1, h2⟩)
                  · exact Or.inl h1
                · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
                  by_cases h1 : c.scene = 6803
                  · exact Or.inr (fun h2 => hg4 ⟨h1, h2⟩)
                  · exact Or.inl h1
              simp only [endOpOk, hnotG.1, hnotG.2.1, hnotG.2.2.1, hnotG.2.2.2, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true] at hop
              obtain ⟨hwrOk, hflowOk⟩ := hop
              -- Helper for register-preserving or allowed-write transitions to a cursor satisfying endEdgeAllowed:
              have hbuild : ∀ (u : State),
                  (s.regs.read ⟨.g, 0⟩ = 13 → u.regs.read ⟨.g, 0⟩ = 13) →
                  (s.regs.read ⟨.g, 43⟩ = 1 → u.regs.read ⟨.g, 43⟩ = 1) →
                  (s.regs.read ⟨.g, 45⟩ = 1 → u.regs.read ⟨.g, 45⟩ = 1) →
                  ((∀ f ∈ schoolClearFlags, s.regs.read ⟨.g, f⟩ = 1) → ∀ f ∈ schoolClearFlags, u.regs.read ⟨.g, f⟩ = 1) →
                  (u.regs.read ⟨.g, 1007⟩ = s.regs.read ⟨.g, 1007⟩) →
                  (u.regs.read ⟨.g, 115⟩ = 1 → u.regs.read ⟨.g, 0⟩ = 13) →
                  (u.regs.read ⟨.g, 116⟩ = 1 → u.regs.read ⟨.g, 0⟩ = 13) →
                  (u.regs.read ⟨.g, 45⟩ = 1 → u.regs.read ⟨.g, 0⟩ = 13 ∧ u.regs.read ⟨.g, 43⟩ = 1) →
                  (∀ c', u.cursor = some c' → endEdgeAllowed c.scene c.pc c'.scene c'.pc = true) →
                  (∀ x ∈ u.stack,
                    inAllLights x.scene x.pc = false ∧ inTrueEndGate x.scene x.pc = false ∧
                    (inTrueEndScene x.scene = true → u.regs.read ⟨.g, 0⟩ = 13) ∧
                    (inTrueEndPostClear x.scene x.pc = true → u.regs.read ⟨.g, 43⟩ = 1)) →
                  EndInv u := by
                intro u h13p h43p h45p hscp h1007 h115 h116 h45 hedge hstk
                refine ⟨h115, h116, h45, by rw [h1007]; exact h.modeNonneg, by rw [h1007]; exact h.modeLe3,
                  fun h2 => hscp (h.mode2Req (by rwa [← h1007])),
                  fun h3 => ⟨h45p (h.mode3Req (by rwa [← h1007])).1, h13p (h.mode3Req (by rwa [← h1007])).2⟩,
                  ?_, ?_, ?_, ?_, hstk⟩
                · intro c' hc' hl
                  have he := hedge c' hc'; simp only [endEdgeAllowed, Bool.and_eq_true, decide_eq_true_eq] at he
                  exact h13p (h.inAllLightsOk c cur (he.1.1.1 hl))
                · intro c' hc' hg'
                  have he := hedge c' hc'; simp only [endEdgeAllowed, Bool.and_eq_true, Bool.not_eq_true'] at he
                  rw [he.1.1.2] at hg'; cases hg'
                · intro c' hc' hs'
                  have he := hedge c' hc'; simp only [endEdgeAllowed, Bool.and_eq_true, decide_eq_true_eq] at he
                  exact h13p (h.inScene6803Ok c cur (he.1.2 hs'))
                · intro c' hc' hp'
                  have he := hedge c' hc'; simp only [endEdgeAllowed, Bool.and_eq_true, decide_eq_true_eq] at he
                  exact h43p (h.inPostClear6803Ok c cur (he.2 hp'))
              have hwriteFacts : ∀ (dst : Slot) (v : Int),
                  endWriteAllowed c.scene c.pc dst = true →
                  (s.regs.read ⟨.g, 0⟩ = 13 → (s.regs.write dst v).read ⟨.g, 0⟩ = 13) →
                  (s.regs.read ⟨.g, 43⟩ = 1 → (s.regs.write dst v).read ⟨.g, 43⟩ = 1) →
                  ((s.regs.write dst v).read ⟨.g, 1007⟩ = s.regs.read ⟨.g, 1007⟩) ∧
                  ((s.regs.write dst v).read ⟨.g, 115⟩ = 1 → (s.regs.write dst v).read ⟨.g, 0⟩ = 13) ∧
                  ((s.regs.write dst v).read ⟨.g, 116⟩ = 1 → (s.regs.write dst v).read ⟨.g, 0⟩ = 13) ∧
                  ((s.regs.write dst v).read ⟨.g, 45⟩ = 1 →
                    (s.regs.write dst v).read ⟨.g, 0⟩ = 13 ∧ (s.regs.write dst v).read ⟨.g, 43⟩ = 1) := by
                intro dst v hwa h13p h43p
                simp only [endWriteAllowed, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hwa
                obtain ⟨⟨⟨hne1007, h115w⟩, h116w⟩, h45w⟩ := hwa
                refine ⟨by simp [Store.read_write, Ne.symm hne1007], ?_, ?_, ?_⟩
                · intro hw115
                  by_cases heq : dst = ⟨.g, 115⟩
                  · exact h13p (h.inAllLightsOk c cur (h115w heq))
                  · rw [Store.read_write, if_neg (Ne.symm heq)] at hw115
                    exact h13p (h.allLightsReq13 hw115)
                · intro hw116
                  by_cases heq : dst = ⟨.g, 116⟩
                  · exact h13p (h.inScene6803Ok c cur (h116w heq))
                  · rw [Store.read_write, if_neg (Ne.symm heq)] at hw116
                    exact h13p (h.trueEndAchReq13 hw116)
                · intro hw45
                  by_cases heq : dst = ⟨.g, 45⟩
                  · have hp := h45w heq
                    have hsc6803 : inTrueEndScene c.scene = true := by
                      simp only [inTrueEndPostClear, Bool.and_eq_true, beq_iff_eq] at hp
                      simp [inTrueEndScene, hp.1]
                    exact ⟨h13p (h.inScene6803Ok c cur hsc6803), h43p (h.inPostClear6803Ok c cur hp)⟩
                  · rw [Store.read_write, if_neg (Ne.symm heq)] at hw45
                    exact ⟨h13p (h.trueEndFlagReq hw45).1, h43p (h.trueEndFlagReq hw45).2⟩
              refine execute_cases (motive := fun op _ u =>
                (match op with
                  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => endWriteAllowed c.scene c.pc r
                  | _ => true) = true →
                (match op with
                  | .go dst => endEdgeAllowed c.scene c.pc c.scene dst
                  | .test _ dst => endEdgeAllowed c.scene c.pc c.scene (c.pc + 1) && endEdgeAllowed c.scene c.pc c.scene dst
                  | .jump tid tpc => endEdgeAllowed c.scene c.pc tid tpc
                  | .call tid tpc => endEdgeAllowed c.scene c.pc tid tpc && endEdgeAllowed c.scene c.pc c.scene (c.pc + 1) &&
                      !inAllLights c.scene (c.pc + 1) && !inTrueEndGate c.scene (c.pc + 1)
                  | .ret | .returnmenu => true
                  | _ => endEdgeAllowed c.scene c.pc c.scene (c.pc + 1)) = true →
                (s.regs.read ⟨.g, 0⟩ = 13 → u.regs.read ⟨.g, 0⟩ = 13) →
                (s.regs.read ⟨.g, 43⟩ = 1 → u.regs.read ⟨.g, 43⟩ = 1) →
                (s.regs.read ⟨.g, 45⟩ = 1 → u.regs.read ⟨.g, 45⟩ = 1) →
                ((∀ f ∈ schoolClearFlags, s.regs.read ⟨.g, f⟩ = 1) → ∀ f ∈ schoolClearFlags, u.regs.read ⟨.g, f⟩ = 1) →
                EndInv u)
                hexec
                (set := fun dst e hwa hfl h13p h43p h45p hscp => by
                  obtain ⟨h1007, h115, h116, h45⟩ := hwriteFacts dst (e.eval s.regs) hwa h13p h43p
                  exact hbuild _ h13p h43p h45p hscp h1007 h115 h116 h45
                    (fun c' hc' => by cases hc'; exact hfl)
                    (fun x hx => ⟨(h.stackOk x hx).1, (h.stackOk x hx).2.1,
                      fun hs' => h13p ((h.stackOk x hx).2.2.1 hs'),
                      fun hp' => h43p ((h.stackOk x hx).2.2.2 hp')⟩))
                (test := fun _ _ _ hfl _ _ _ _ => by
                  simp only [Bool.and_eq_true] at hfl
                  split
                  · exact hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                      (fun c' hc' => by cases hc'; exact hfl.1) h.stackOk
                  · exact hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                      (fun c' hc' => by cases hc'; exact hfl.2) h.stackOk)
                (go := fun _ _ hfl _ _ _ _ =>
                  hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                    (fun c' hc' => by cases hc'; exact hfl) h.stackOk)
                (jump := fun _ _ _ hfl _ _ _ _ =>
                  hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                    (fun c' hc' => by cases hc'; exact hfl) h.stackOk)
                (call := fun _ _ _ hfl _ _ _ _ => by
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hfl
                  obtain ⟨⟨⟨he1, he2⟩, hnl⟩, hng⟩ := hfl
                  refine hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                    (fun c' hc' => by cases hc'; exact he1) ?_
                  intro x hx
                  rcases List.mem_cons.mp hx with rfl | hmem
                  · simp only [endEdgeAllowed, Bool.and_eq_true, decide_eq_true_eq] at he2
                    exact ⟨hnl, hng, fun hs' => h.inScene6803Ok c cur (he2.1.2 hs'),
                      fun hp' => h.inPostClear6803Ok c cur (he2.2 hp')⟩
                  · exact h.stackOk x hmem)
                (ret := fun _ _ _ _ _ _ => by
                  cases hstk : s.stack with
                  | nil => exact endInv_title hmode hpromos h
                  | cons dest rest =>
                    have hd := h.stackOk dest (hstk ▸ List.mem_cons_self _ _)
                    have hr : ∀ x ∈ rest, _ := fun x hx => h.stackOk x (hstk ▸ List.mem_cons_of_mem _ hx)
                    exact ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
                      h.mode2Req, h.mode3Req,
                      (fun c' hc' hl => by cases hc'; rw [hd.1] at hl; cases hl),
                      (fun c' hc' hg' => by cases hc'; rw [hd.2.1] at hg'; cases hg'),
                      (fun c' hc' hs' => by cases hc'; exact hd.2.2.1 hs'),
                      (fun c' hc' hp' => by cases hc'; exact hd.2.2.2 hp'),
                      hr⟩)
                (returnmenu := fun _ _ _ _ _ _ => endInv_title hmode hpromos h)
                (narInterrupt := fun _ _ _ _ _ _ _ _ => endInv_title hmode hpromos h)
                (menuInterrupt := fun _ _ _ _ _ _ _ _ _ => endInv_title hmode hpromos h)
                (menuChoose := fun dst _ i _ hwa hfl h13p h43p h45p hscp => by
                  obtain ⟨h1007, h115, h116, h45⟩ := hwriteFacts dst i hwa h13p h43p
                  exact hbuild _ h13p h43p h45p hscp h1007 h115 h116 h45
                    (fun c' hc' => by cases hc'; exact hfl)
                    (fun x hx => ⟨(h.stackOk x hx).1, (h.stackOk x hx).2.1,
                      fun hs' => h13p ((h.stackOk x hx).2.2.1 hs'),
                      fun hp' => h43p ((h.stackOk x hx).2.2.2 hp')⟩))
                (syscom := fun _ _ hfl _ _ _ _ =>
                  hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                    (fun c' hc' => by cases hc'; exact hfl) h.stackOk)
                (narAdvance := fun _ _ hfl _ _ _ _ =>
                  hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                    (fun c' hc' => by cases hc'; exact hfl) h.stackOk)
                (event := fun _ _ hfl _ _ _ _ =>
                  hbuild _ id id id id rfl h.allLightsReq13 h.trueEndAchReq13 h.trueEndFlagReq
                    (fun c' hc' => by cases hc'; exact hfl) h.stackOk)
                (dialog := fun dst b hwa hfl h13p h43p h45p hscp => by
                  obtain ⟨h1007, h115, h116, h45⟩ := hwriteFacts dst (truth b) hwa h13p h43p
                  exact hbuild _ h13p h43p h45p hscp h1007 h115 h116 h45
                    (fun c' hc' => by cases hc'; exact hfl)
                    (fun x hx => ⟨(h.stackOk x hx).1, (h.stackOk x hx).2.1,
                      fun hs' => h13p ((h.stackOk x hx).2.2.1 hs'),
                      fun hp' => h43p ((h.stackOk x hx).2.2.2 hp')⟩))
                (nameCheck := fun dst _ _ b _ hwa hfl h13p h43p h45p hscp => by
                  obtain ⟨h1007, h115, h116, h45⟩ := hwriteFacts dst (truth b) hwa h13p h43p
                  exact hbuild _ h13p h43p h45p hscp h1007 h115 h116 h45
                    (fun c' hc' => by cases hc'; exact hfl)
                    (fun x hx => ⟨(h.stackOk x hx).1, (h.stackOk x hx).2.1,
                      fun hs' => h13p ((h.stackOk x hx).2.2.1 hs'),
                      fun hp' => h43p ((h.stackOk x hx).2.2.2 hp')⟩))
                hwrOk hflowOk h13pres h43pres h45pres hscPres

theorem checkEndings_sound {p : Program} (hok : checkEndings p = true) :
    ∀ (names : NameMode) {s : State}, Reachable p {names} s → EndInv s := by
  intro names s reach
  refine reachableIndFrom reach ?_ (fun hr step hs => end_step hok hr step hs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h1; simp [Store.read] at h1
  · intro h1; simp [Store.read] at h1
  · intro h1; simp [Store.read] at h1
  · simp [Store.read]
  · simp [Store.read]
  · intro h2; simp [Store.read] at h2
  · intro h3; simp [Store.read] at h3
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc
  · intro _ hc; cases hc

private theorem endChunk0 :
    (Generated.program.sceneList.take 53).all checkSceneEnd = true := by
  decide +kernel

private theorem endChunk1 :
    ((Generated.program.sceneList.drop 53).take 53).all checkSceneEnd = true := by
  decide +kernel

private theorem endChunk2 :
    ((Generated.program.sceneList.drop 106).take 53).all checkSceneEnd = true := by
  decide +kernel

private theorem endChunk3 :
    (Generated.program.sceneList.drop 159).all checkSceneEnd = true := by
  decide +kernel

theorem generated_checkEndings : checkEndings Generated.program = true := by
  unfold checkEndings
  have h1 : checkLightOrbs Generated.program = true := generated_checkLightOrbs
  have h2 : (Generated.program.mode == ⟨.g, 1007⟩) = true := by decide
  have h3 : Generated.program.promotions.all endPromoOk = true := by decide
  have h4 : Generated.program.entries.all
      (fun e => !inAllLights e.scene 0 && !inTrueEndGate e.scene 0 && !inTrueEndScene e.scene) = true := by
    decide
  rw [h1, h2, h3, h4]
  simp only [Bool.true_and]
  refine list_all_split 53 endChunk0 (list_all_split 53 endChunk1 ?_)
  rw [List.drop_drop]
  refine list_all_split 53 endChunk2 ?_
  rw [List.drop_drop]
  exact endChunk3

/-- Universal All-Lights prerequisite: earning the `ACH_ALL_LIGHTS` achievement (`G[115] = 1`)
requires holding all 13 Light Orbs (`G[0] = 13`) in EVERY reachable state. -/
theorem allLights_requires_13_orbs {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    s.regs.read ⟨.g, 115⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13 :=
  (checkEndings_sound generated_checkEndings names reach).allLightsReq13

/-- Universal True End scene gate: entering ANY instruction of True End scene `6803`
requires holding all 13 Light Orbs (`G[0] = 13`). -/
theorem trueEnd_scene_requires_13_orbs {names : NameMode} {s : State} {pc : Nat}
    (reach : Reachable Generated.program {names} s)
    (hcur : s.cursor = some ⟨6803, pc⟩) :
    s.regs.read ⟨.g, 0⟩ = 13 :=
  (checkEndings_sound generated_checkEndings names reach).inScene6803Ok ⟨6803, pc⟩ hcur rfl

/-- Universal True End achievement prerequisite: earning `ACH_TRUE_END` (`G[116] = 1`)
requires holding all 13 Light Orbs (`G[0] = 13`). -/
theorem trueEnd_requires_13_orbs {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    s.regs.read ⟨.g, 116⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13 :=
  (checkEndings_sound generated_checkEndings names reach).trueEndAchReq13

/-- Universal True End completion prerequisite: setting the True End clear flag `G[45] = 1`
requires both all 13 Light Orbs (`G[0] = 13`) and the After Story Nagisa clear flag (`G[43] = 1`). -/
theorem trueEnd_flag_requires_clear {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    s.regs.read ⟨.g, 45⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13 ∧ s.regs.read ⟨.g, 43⟩ = 1 :=
  (checkEndings_sound generated_checkEndings names reach).trueEndFlagReq

/-- Universal Title Mode prerequisites across ALL reachable states of CLANNAD:
`0 ≤ G[1007] ≤ 3`, unlocking AFTER STORY (`G[1007] ≥ 2`) requires all 12 School Life clear flags,
and unlocking the True End title screen (`G[1007] = 3`) requires both `G[45] = 1` and all 13 Light Orbs. -/
theorem titleMode_prerequisites {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    0 ≤ s.regs.read ⟨.g, 1007⟩ ∧ s.regs.read ⟨.g, 1007⟩ ≤ 3 ∧
    (2 ≤ s.regs.read ⟨.g, 1007⟩ → ∀ f ∈ schoolClearFlags, s.regs.read ⟨.g, f⟩ = 1) ∧
    (s.regs.read ⟨.g, 1007⟩ = 3 → s.regs.read ⟨.g, 45⟩ = 1 ∧ s.regs.read ⟨.g, 0⟩ = 13) := by
  have h := checkEndings_sound generated_checkEndings names reach
  exact ⟨h.modeNonneg, h.modeLe3, h.mode2Req, h.mode3Req⟩

end Clannad.GlobalInvariants
