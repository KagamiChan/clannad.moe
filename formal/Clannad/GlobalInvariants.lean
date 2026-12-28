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

/-- A structural fold over the flat leaf avoids reducing a well-founded
recursion proof at each instruction when the kernel checks the program. -/
private def scan (p : Nat → Instr → Bool) : Nat → List Instr → Bool
  | _, [] => true
  | i, a :: l => p i a && scan p (i+1) l

private theorem scan_sound {p : Nat → Instr → Bool} {i j : Nat} {xs : List Instr} {a : Instr}
    (h : scan p i xs = true) (get : xs[j]? = some a) : p (i+j) a = true := by
  induction xs generalizing i j <;> cases j <;> simp [scan] at h get ⊢
  · exact get ▸ h.1
  · rename_i ih n
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih h.2 get

def checkFlatAt (rows : Array Instr) (base : Nat) (opOk : Nat → Instr → Bool) (i : Nat := 0) : Bool :=
  scan opOk (base+i) (rows.toList.drop i)

theorem checkFlatAt_sound {rows : Array Instr} {base : Nat} {opOk : Nat → Instr → Bool}
    {i j : Nat} {ins : Instr}
    (ok : checkFlatAt rows base opOk i = true) (hle : i ≤ j) (hget : rows[j]? = some ins) :
    opOk (base + j) ins = true := by
  have get : (rows.toList.drop i)[j-i]? = some ins := by
    simpa [Nat.add_sub_of_le hle] using hget
  simpa [Nat.add_assoc, Nat.add_sub_of_le hle] using scan_sound ok get

def checkCodeAt (base : Nat) (opOk : Nat → Instr → Bool) (narOk : Nat → Nat → Bool) : Code → Bool
  | .flat rows => checkFlatAt rows base opOk
  | .narration n _ _ => narOk base n
  | .branch k l r => checkCodeAt base opOk narOk l && checkCodeAt (base + k) opOk narOk r

private theorem scan_and (p q : Nat → Instr → Bool) (i : Nat) (xs : List Instr) :
    scan (fun j a => p j a && q j a) i xs = (scan p i xs && scan q i xs) := by
  induction xs generalizing i <;> simp [scan, *, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

private theorem checkCodeAt_and (base : Nat) (p q : Nat → Instr → Bool)
    (u v : Nat → Nat → Bool) (code : Code) :
    checkCodeAt base (fun j a => p j a && q j a) (fun b n => u b n && v b n) code =
      (checkCodeAt base p u code && checkCodeAt base q v code) := by
  induction code generalizing base <;>
    simp [checkCodeAt, checkFlatAt, scan_and, *, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]

private theorem scan_const (p : Instr → Bool) (i : Nat) (xs : List Instr) :
    scan (fun _ => p) i xs = xs.all p := by
  induction xs generalizing i <;> simp [scan, *]

private theorem checkCodeAt_const (base : Nat) (p : Instr → Bool) (code : Code) :
    checkCodeAt base (fun _ => p) (fun _ _ => true) code = code.checkExplicit p := by
  induction code generalizing base <;>
    simp [checkCodeAt, checkFlatAt, Code.checkExplicit, scan_const, *]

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

/-- Title entry is the only step without an instruction. -/
private theorem splitStep {p : Program} {s t : State} (step : Step p s t) :
    (∃ e ∈ p.entries, s.cursor = none ∧ t = { names := s.names, cursor := some ⟨e.scene,0⟩, regs := s.regs.filter (·.1.bank == .g) }) ∨
    ∃ c i a, s.cursor = some c ∧ p.fetch c = some i ∧ execute p s c i.op a = some t := by
  obtain ⟨a,ha⟩ := step
  cases cur : s.cursor with
  | none =>
    simp only [transition,cur,enterTitle,Option.bind_eq_bind] at ha
    cases a <;> try contradiction
    rename_i i
    cases he : p.entries[i]? with
    | none => simp [he] at ha
    | some e =>
      simp only [he,Option.bind,guard,Option.pure_def] at ha
      split at ha
      · contradiction
      · exact .inl ⟨e,Array.mem_of_getElem? he,rfl,(Option.some.inj ha).symm⟩
  | some c =>
    cases hf : p.fetch c with
    | none => simp [transition,cur,hf] at ha
    | some i => exact .inr ⟨c,i,a,rfl,hf,by simpa [transition,cur,hf] using ha⟩

private abbrev WritePolicy := Slot → Option Expr → Bool
private abbrev EdgePolicy := Nat → Nat → Bool

private def writes (w : WritePolicy) : Op → Bool
  | .set r e => w r (some e)
  | .menu r _ | .dialog r | .nameCheck r .. => w r none
  | _ => true

private def edges (sc pc : Nat) (edge push : EdgePolicy) : Op → Bool
  | .go dst => edge sc dst
  | .test _ dst => edge sc (pc+1) && edge sc dst
  | .jump id dst => edge id dst
  | .call id dst => edge id dst && push sc (pc+1)
  | .ret | .returnmenu => true
  | _ => edge sc (pc+1)

/-- One local effect describes the register footprint, active successor
and every possible saved continuation of a checked instruction. -/
private inductive Effect (p : Program) (s : State) (w : WritePolicy)
    (edge push : EdgePolicy) : State → Prop
  | exit : Effect p s w edge push (title p s)
  | pop (d : Cursor) (rest : List Cursor) (stack : s.stack = d :: rest) :
      Effect p s w edge push {s with cursor := some d, stack := rest}
  | move (d : Cursor) (stk : List Cursor) (r : Store) (sys : Bool)
      (dst : edge d.scene d.pc = true)
      (stack : ∀ x ∈ stk, x ∈ s.stack ∨ push x.scene x.pc = true)
      (change : r = s.regs ∨ ∃ k v e, w k e = true ∧ (e = some (.lit 1) → v = 1) ∧
        r = s.regs.write k v) :
      Effect p s w edge push {s with cursor := some d, stack := stk, regs := r, syscomEnabled := sys}

private theorem transfer {p s c op a t} {w : WritePolicy} {edge push : EdgePolicy}
    (ex : execute p s c op a = some t) (wr : writes w op = true)
    (flow : edges c.scene c.pc edge push op = true) : Effect p s w edge push t := by
  have keep : ∀ x ∈ s.stack, x ∈ s.stack ∨ push x.scene x.pc = true := fun _ h => .inl h
  revert wr flow
  apply execute_cases ex
  · intro k e hw he
    exact .move _ _ _ _ he keep (.inr ⟨k,_,some e,hw,by rintro eq; cases eq; rfl,rfl⟩)
  · intro _ _ _ he
    simp only [edges,Bool.and_eq_true] at he
    split
    · exact .move _ _ _ _ he.1 keep (.inl rfl)
    · exact .move _ _ _ _ he.2 keep (.inl rfl)
  · intro _ _ he; exact .move _ _ _ _ he keep (.inl rfl)
  · intro _ _ _ he; exact .move _ _ _ _ he keep (.inl rfl)
  · intro _ _ _ he
    simp only [edges,Bool.and_eq_true] at he
    refine .move _ _ _ _ he.1 ?_ (.inl rfl)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact .inr he.2
    · exact .inl h
  · intro _ _
    cases h : s.stack with
    | nil => exact .exit
    | cons => exact .pop _ _ h
  · intros; exact .exit
  · intros; exact .exit
  · intros; exact .exit
  · intro k _ _ _ hw he; exact .move _ _ _ _ he keep (.inr ⟨k,_,none,hw,by simp,rfl⟩)
  · intro _ _ he; exact .move _ _ _ _ he keep (.inl rfl)
  · intro _ _ he; exact .move _ _ _ _ he keep (.inl rfl)
  · intro _ _ he; exact .move _ _ _ _ he keep (.inl rfl)
  · intro k _ hw he; exact .move _ _ _ _ he keep (.inr ⟨k,_,none,hw,by simp,rfl⟩)
  · intro k _ _ _ _ hw he; exact .move _ _ _ _ he keep (.inr ⟨k,_,none,hw,by simp,rfl⟩)

def opMonotone := writes fun r e => !isMonotoneSlot r || e == some (.lit 1)

private theorem tested {p s c e pc a t} (ex : execute p s c (.test e pc) a = some t) :
    t = if e.eval s.regs != 0 then {s with cursor := some {c with pc := c.pc+1}}
        else {s with cursor := some {c with pc}} := by
  cases a <;> simp only [execute,Option.pure_def] at ex <;> try contradiction
  exact (Option.some.inj ex).symm

private theorem assigned {p s c r e a t} (ex : execute p s c (.set r e) a = some t) :
    t = {s with cursor := some {c with pc := c.pc+1}, regs := s.regs.write r (e.eval s.regs)} := by
  cases a <;> simp only [execute,Option.pure_def] at ex <;> try contradiction
  exact (Option.some.inj ex).symm


def checkMonotone (p : Program) : Bool :=
  !isMonotoneSlot p.mode && p.checkExplicit (fun i => opMonotone i.op)

-- A title update is a fold of guarded writes. An invariant only needs to
-- handle enabled promotions, in the store produced by preceding rules.
private theorem title_induction {p : Program} {regs : Store} (P : Store → Prop)
    (init : P regs) (step : ∀ pr ∈ p.promotions, ∀ r, P r →
      (pr.guard.eval r != 0) = true → P (r.write p.mode pr.mode)) :
    P (titleUpdate p regs) := by
  unfold titleUpdate
  rw [← Array.foldl_toList]
  suffices ∀ ps : List Promotion, (∀ pr ∈ ps, pr ∈ p.promotions) → ∀ r, P r →
      P (ps.foldl (fun s rule => if rule.guard.eval s != 0 then s.write p.mode rule.mode else s) r) from
    this _ (fun _ h => Array.mem_def.mpr h) _ init
  intro ps
  induction ps with
  | nil => exact fun _ _ h => h
  | cons pr rest ih =>
    intro mem r h
    apply ih (fun x hx => mem x (List.mem_cons_of_mem _ hx))
    dsimp only
    split
    · exact step pr (mem _ (List.mem_cons_self _ _)) r h (by assumption)
    · exact h

theorem titleUpdate_read_ne {p : Program} {regs : Store} {r : Slot} (hne : r ≠ p.mode) :
    (titleUpdate p regs).read r = regs.read r :=
  title_induction (fun t => t.read r = regs.read r) rfl fun _ _ _ h _ => by
    simpa [Store.read_write,hne] using h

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
  rcases splitStep step with ⟨_,_,_,rfl⟩ | ⟨c,i,a,_,hf,ex⟩
  · cases r with | mk bank idx =>
      cases bank <;> try simp [isMonotoneSlot] at hr
      exact Or.inl (Store.read_persistent s.regs idx)
  have ok : opMonotone i.op = true := Program.checkExplicit_sound hexpl (fun _ _ => rfl) hf
  have flow : edges c.scene c.pc (fun _ _ => true) (fun _ _ => true) i.op = true := by
    cases i.op <;> rfl
  cases transfer ex ok flow with
  | exit => exact .inl (title_read_monotone hmode hr)
  | pop => exact .inl rfl
  | move _ _ _ _ _ _ change =>
    rcases change with rfl | ⟨k,v,e,hw,hv,rfl⟩
    · exact .inl rfl
    by_cases eq : r = k
    · subst k
      simp [hr] at hw
      exact .inr (by simp [Store.read_write,hv hw])
    · exact .inl (by simp [Store.read_write,eq])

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

private theorem outside_ne {region : Slot → Bool} {mode k : Slot}
    (out : region mode = false) (inside : region k = true) : mode ≠ k := by
  rintro rfl; rw [out] at inside; contradiction

private theorem title_frame {p : Program} {s : State} {region : Slot → Bool}
    (out : region p.mode = false) (f : Nat) (inside : region ⟨.g,f⟩ = true) :
    (title p s).regs.read ⟨.g,f⟩ = s.regs.read ⟨.g,f⟩ := by
  simp [title, titleUpdate_read_ne (outside_ne out inside).symm, Store.read_persistent]

private theorem title_sum {p : Program} {s : State} {region : Slot → Bool}
    (out : region p.mode = false) (fs : List Nat) (inside : ∀ f ∈ fs, region ⟨.g,f⟩ = true) :
    flagSum fs (title p s).regs = flagSum fs s.regs := by
  unfold title
  dsimp only
  rw [flagSum_titleUpdate (fun f hf => outside_ne out (inside f hf)),flagSum_persistent]

/-- A sparse P-invariant with counter weight +1, award weights -1 and an
optional expenditure of weight +1. The offset is the signed pending update. -/
structure LinearRow where
  counter : Nat
  awards : List Nat
  spend : Option Nat
  unique : awards.Nodup
  separate : counter ∉ awards
  disjoint : ∀ k ∈ spend, k ≠ counter ∧ k ∉ awards

namespace LinearRow
variable (w : LinearRow)

def total (r : Store) : Int :=
  match w.spend with
  | none => flagSum w.awards r
  | some k => flagSum w.awards r - r.read ⟨.g,k⟩

def Holds (r : Store) (δ : Int) : Prop := r.read ⟨.g,w.counter⟩ + δ = w.total r

/-- The guard is consumed at the actual flag write. A boundary (including
an interrupt or return) can only be crossed with zero outstanding debt. -/
inductive Transfer : Store → Int → Store → Int → Prop
  | award {r : Store} {f : Nat} (mem : f ∈ w.awards) (fresh : r.read ⟨.g,f⟩ = 0) :
      Transfer r 0 (r.write ⟨.g,f⟩ 1) 1
  | debit {r : Store} {f : Nat} (mem : f ∈ w.spend) (fresh : r.read ⟨.g,f⟩ = 0) :
      Transfer r 0 (r.write ⟨.g,f⟩ 1) (-1)
  | settle {r : Store} {δ : Int} :
      Transfer r δ (r.write ⟨.g,w.counter⟩ (r.read ⟨.g,w.counter⟩ + δ)) 0
  | boundary {r t : Store} (counter : t.read ⟨.g,w.counter⟩ = r.read ⟨.g,w.counter⟩)
      (total : w.total t = w.total r) : Transfer r 0 t 0

/-- Each allowed update has zero signed incidence after adding the change
in offset. In particular the same settlement law handles both signs. -/
theorem conserve {r t : Store} {δ ε : Int} (h : w.Holds r δ)
    (step : w.Transfer r δ t ε) : w.Holds t ε := by
  unfold Holds at *
  cases step with
  | @award f mem fresh =>
    have ne : w.counter ≠ f := fun e => w.separate (e ▸ mem)
    unfold total at *
    cases hs : w.spend with
    | none => simp [hs, Store.read_write, ne, flagSum_write_mem w.unique mem, fresh] at h ⊢; omega
    | some k =>
      have nk : k ≠ f := fun e => (w.disjoint k hs).2 (e ▸ mem)
      simp [hs, Store.read_write, ne, nk, flagSum_write_mem w.unique mem, fresh] at h ⊢
      omega
  | @debit f mem fresh =>
    obtain ⟨ne,out⟩ := w.disjoint f mem
    have eq : w.spend = some f := mem
    have sum : flagSum w.awards (r.write ⟨.g,f⟩ 1) = flagSum w.awards r :=
      flagSum_write_of_not_mem fun g hg e => by cases e; exact out hg
    simp [total, eq, sum, Store.read_write, Ne.symm ne, fresh] at h ⊢
    omega
  | settle =>
    have sum : flagSum w.awards (r.write ⟨.g,w.counter⟩ (r.read ⟨.g,w.counter⟩ + δ)) =
        flagSum w.awards r :=
      flagSum_write_of_not_mem fun g hg e => by cases e; exact w.separate hg
    simp only [Store.read_write, ↓reduceIte, Int.add_zero]
    apply h.trans
    unfold total
    cases hs : w.spend with
    | none => exact sum.symm
    | some k => simp [sum, Store.read_write, (w.disjoint k hs).1]
  | boundary c v => rwa [c, v]

end LinearRow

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

/-- Specialize each block table to its scene before scanning PCs. Filtering
preserves first-match order even when a scene contains multiple blocks. -/
private theorem findInterval {α : Type} (xs : List α) (p l h : α → Bool) :
    (xs.filter p).find? (fun b => l b && h b) =
      xs.find? (fun b => p b && l b && h b) := by
  simp [List.find?_filter, Bool.and_assoc]

def isAchInterior (sc pc : Nat) : Bool :=
  (achBlocks.filter (·.scene == sc)).any fun b => b.testPc + 1 ≤ pc && pc ≤ b.testPc + 4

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

def isAchScene (sc : Nat) : Bool := achBlocks.any (·.scene == sc)

def achBlockAtFast (sc pc : Nat) : Option AchBlock :=
  (achBlocks.filter (·.scene == sc)).find? fun b => b.testPc ≤ pc && pc ≤ b.testPc + 4

abbrev isAchInteriorFast := isAchInterior

def achOpNonAch (op : Op) : Bool :=
  match op with
  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => !isAchSlot r
  | .jump tid tpc | .call tid tpc => !isAchInteriorFast tid tpc
  | _ => true

def achNoWrite := writes fun r _ => !isAchSlot r
def achTargetsOk (sc pc : Nat) :=
  edges sc pc (fun i j => !isAchInterior i j) (fun i j => !isAchInterior i j)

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
    !((achBlocks.filter (·.scene == sc)).any fun b => base < b.testPc + 5 && b.testPc < base + n) &&
    !isAchInteriorFast sc (base + n)

/-- Only scenes containing guarded regions need PC-sensitive checks.
Elsewhere explicit instructions suffice, since narration stays local. -/
private def checkRegion (active : Nat → Bool) (ok : Nat → Nat → Op → Bool)
    (nar : Nat → Nat → Nat → Bool) (other : Op → Bool) (sc : Scene) : Bool :=
  if active sc.id then checkCodeAt 0 (fun pc i => ok sc.id pc i.op) (nar sc.id) sc.stream
  else sc.stream.checkExplicit (fun i => other i.op)

private theorem checkRegion_sound {p : Program} {c : Cursor} {ins : Instr}
    {active : Nat → Bool} {ok : Nat → Nat → Op → Bool}
    {nar : Nat → Nat → Nat → Bool} {other : Op → Bool}
    (run : ∀ sc b n q, nar sc b n = true → b ≤ q → q < b+n →
      ∀ (_line serial : Nat), ok sc q (.nar (some serial)) = true)
    (localOp : ∀ sc pc op, active sc = false → other op = true → ok sc pc op = true)
    (silent : ∀ serial, other (.nar (some serial)) = true)
    (passed : p.sceneList.all (checkRegion active ok nar other) = true)
    (fetched : p.fetch c = some ins) : ok c.scene c.pc ins.op = true := by
  unfold Program.fetch at fetched
  cases hs : p.sceneList.find? (·.id == c.scene) with
  | none => simp [hs] at fetched
  | some sc =>
    have found := List.find?_some hs
    have hid : sc.id = c.scene := eq_of_beq found
    have code : sc.stream.fetch c.pc = some ins := by simpa [hs] using fetched
    have passedSc := List.all_eq_true.mp passed sc (List.mem_of_find?_eq_some hs)
    rw [← hid]
    unfold checkRegion at passedSc
    split at passedSc
    · simpa using checkCodeAt_sound passedSc (run sc.id) code
    · rename_i off
      exact localOp _ _ _ (by simpa using off)
        (Code.checkExplicit_sound passedSc (fun _ => silent) code)

def checkSceneAch := checkRegion isAchScene achOpOk achNarOk achOpNonAch

def checkAchievements (p : Program) : Bool :=
  checkMonotone p &&
  !isAchSlot p.mode &&
  p.entries.all (fun e => !isAchInteriorFast e.scene 0) &&
  p.sceneList.all checkSceneAch

private def achRow : LinearRow :=
  ⟨123, ach21Flags, none, by decide, by decide, by decide⟩

private theorem ach21Flags_subset_monotone :
    ∀ f ∈ ach21Flags, isMonotoneSlot ⟨.g, f⟩ = true := by decide

private theorem achBlocks_flags_mem :
    ∀ b ∈ achBlocks, b.flag ∈ ach21Flags := by decide

private theorem achBlocks_disjoint :
    ∀ b₁ ∈ achBlocks, ∀ b₂ ∈ achBlocks, b₁ ≠ b₂ →
      b₁.scene ≠ b₂.scene ∨ b₁.testPc + 5 < b₂.testPc ∨ b₂.testPc + 5 < b₁.testPc := by
  decide

private theorem not_interior_implies_not_pending {sc pc : Nat} (h : isAchInterior sc pc = false) :
    isAchPending (some ⟨sc, pc⟩) = false ∧ isPlatPending (some ⟨sc, pc⟩) = false ∧
    (∀ b ∈ achBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 1⟩) ∧
    (∀ b ∈ achBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 4⟩) := by
  simp only [isAchInterior, List.any_filter, ← Bool.and_assoc, List.any_eq_false,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and] at h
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
    isAchInteriorFast sc pc = isAchInterior sc pc := rfl

private theorem achBlockAtFast_some {sc pc : Nat} {b : AchBlock}
    (h : achBlockAtFast sc pc = some b) :
    b ∈ achBlocks ∧ b.scene = sc ∧ b.testPc ≤ pc ∧ pc ≤ b.testPc + 4 := by
  rw [achBlockAtFast, findInterval] at h
  have range := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at range
  exact ⟨List.mem_of_find?_eq_some h, range.1.1, range.1.2, range.2⟩

private theorem achBlockAtFast_none_not_interior {sc pc : Nat} (h : achBlockAtFast sc pc = none) :
    isAchInterior sc pc = false := by
  rw [achBlockAtFast, findInterval] at h
  simp only [List.find?_eq_none, isAchInterior, List.any_filter, ← Bool.and_assoc, List.any_eq_false,
    Bool.and_eq_true, decide_eq_true_eq] at *
  exact fun b hb ⟨⟨he,lo⟩,hi⟩ => h b hb ⟨⟨he,by omega⟩,hi⟩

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
  have hn : achBlockAtFast sc pc = none := achBlockAtFast_none_of_disj fun b hb he =>
    False.elim ((List.any_eq_false.mp h b hb) (beq_iff_eq.mpr he))
  exact ⟨hn, achBlockAtFast_none_not_interior hn⟩

private theorem achOpNonAch_implies_achOpOk {sc pc : Nat} {op : Op}
    (hns : isAchScene sc = false) (hok : achOpNonAch op = true) :
    achOpOk sc pc op = true := by
  have h0 := not_isAchScene_bounds hns pc
  have h1 := not_isAchScene_bounds hns (pc + 1)
  simp only [achOpOk, h0.1, achNoWrite, achTargetsOk, writes, edges, h1.2, Bool.not_false]
  cases op <;> simp only [achOpNonAch] at hok <;>
    simp [hok, (not_isAchScene_bounds hns _).2]

private theorem achNarOk_implies_opOk (sc b n q : Nat) (hnar : achNarOk sc b n = true)
    (hlo : b ≤ q) (hhi : q < b + n) (line serial : Nat) :
    achOpOk sc q (Instr.mk line (.nar (some serial))).op = true := by
  by_cases hsc : isAchScene sc = true
  · simp only [achNarOk, List.any_filter, ← Bool.and_assoc, hsc, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
      decide_eq_true_eq, beq_iff_eq, not_and] at hnar
    obtain ⟨hdisj, hnextEnd⟩ := hnar
    have hnone : achBlockAtFast sc q = none :=
      achBlockAtFast_none_of_disj fun blk hblk hscene ⟨hqlo, hqhi⟩ =>
        hdisj blk hblk ⟨hscene, by omega⟩ (by omega)
    have hnext : isAchInterior sc (q + 1) = false := by
      by_cases hlast : q + 1 = b + n
      · rw [hlast, ← isAchInteriorFast_eq]; exact hnextEnd
      · simp only [isAchInterior, List.any_filter, ← Bool.and_assoc, List.any_eq_false,
          Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, not_and]
        intro blk hblk ⟨hscene, hlo'⟩ hhi'
        exact hdisj blk hblk ⟨hscene, by omega⟩ (by omega)
    simp [achOpOk, achNoWrite, achTargetsOk, writes, edges, isAchInteriorFast_eq, hnone, hnext]
  · simp only [Bool.not_eq_true] at hsc
    exact achOpNonAch_implies_achOpOk (op := .nar (some serial)) hsc rfl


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
  have h123 := title_frame (s := s) hmode 123 (by decide)
  have h102 := title_frame (s := s) hmode 102 (by decide)
  have hsum := title_sum (s := s) hmode ach21Flags (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h123]; exact h.nonneg
  · have heq := h.eq
    simp only [hpend, Bool.false_eq_true, ↓reduceIte] at heq
    exact achRow.conserve (r := s.regs) (δ := 0) heq (.boundary h123 hsum)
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
    simp only [hprevOut.1, hp1, Bool.false_eq_true, ↓reduceIte] at heq ⊢
    exact achRow.conserve (r := s.regs) (δ := 0) heq (.boundary h123 hsum)
  · intro b hb hc; cases hc; exact False.elim (hne1 b hb rfl)
  · intro b hb hc; cases hc; exact False.elim (hne4 b hb rfl)
  · intro h1; rw [h123]; exact h.platImp (by rwa [← h102])
  · intro _ _ h21; rw [h102]; exact h.platComplete hprevOut.1 hprevOut.2 (by rwa [← h123])

-- Equality tests are shared by the achievement, gain and spend protocols.
private theorem testedEq {p s c k v pc a t}
    (ex : execute p s c (.test (.bin .eq (.read k) (.lit v)) pc) a = some t) :
    t = if s.regs.read k = v then {s with cursor := some {c with pc := c.pc+1}}
        else {s with cursor := some {c with pc}} := by
  rw [tested ex]
  by_cases eq : s.regs.read k = v <;> simp [Expr.eval, truth, eq]

-- One position in the five-instruction protocol (including the exit).
-- Only offset 2 owes a count. Offsets 3 and 4 defer the platinum implication.
private theorem achPhase : ∀ b ∈ achBlocks, ∀ k ∈ List.range 6,
    isAchPending (some ⟨b.scene,b.testPc+k⟩) = (k == 2) ∧
    isPlatPending (some ⟨b.scene,b.testPc+k⟩) = (k == 3 || k == 4) := by
  decide +kernel

private theorem achAt {s : State} {b : AchBlock} (hb : b ∈ achBlocks) (k : Nat) (hk : k < 6)
    {r : Store} (h : AchInv s)
    (nonneg : 0 ≤ r.read ⟨.g,123⟩)
    (row : achRow.Holds r (if k == 2 then 1 else 0))
    (fresh : k = 1 → r.read ⟨.g,b.flag⟩ = 0)
    (plat : k = 4 → r.read ⟨.g,123⟩ = 21)
    (imp : r.read ⟨.g,102⟩ = 1 → r.read ⟨.g,123⟩ = 21)
    (complete : (k == 2) = false → (k == 3 || k == 4) = false →
      r.read ⟨.g,123⟩ = 21 → r.read ⟨.g,102⟩ = 1) :
    AchInv {s with cursor := some ⟨b.scene,b.testPc+k⟩, regs := r} := by
  have same (d : AchBlock) (hd : d ∈ achBlocks) (j : Nat) (hj : j ≤ 4)
      (e : some (Cursor.mk b.scene (b.testPc+k)) = some ⟨d.scene,d.testPc+j⟩) :
      b = d ∧ k = j := by
    simp only [Option.some.injEq, Cursor.mk.injEq] at e
    by_cases eq : b = d
    · subst d; exact ⟨rfl, by omega⟩
    · have := achBlocks_disjoint b hb d hd eq
      omega
  obtain ⟨a,p⟩ := achPhase b hb k (List.mem_range.mpr hk)
  refine ⟨nonneg, ?_, ?_, ?_, imp, ?_, h.stackOut⟩
  · rw [a]; exact row
  · intro d hd e
    obtain ⟨rfl,eq⟩ := same d hd 1 (by decide) e
    exact fresh eq
  · exact fun d hd e => plat (same d hd 4 (by decide) e).2
  · rw [a,p]; exact complete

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
  rcases splitStep step with ⟨e,he,cur,rfl⟩ | ⟨c,ins,a,cur,hf,hexec⟩
  · have heOut : isAchInterior e.scene 0 = false := by
      have hall := Array.all_eq_true_iff_forall_mem.mp hentries e he
      rw [← isAchInteriorFast_eq]; simpa using hall
    exact achInv_unchanged_cursor heOut (by simp [cur, isAchPending, isPlatPending])
      (Store.read_persistent s.regs 123) (Store.read_persistent s.regs 102)
      (flagSum_persistent ach21Flags s.regs) (fun _ hc => by cases hc) h
  · have hop : achOpOk c.scene c.pc ins.op = true :=
      checkRegion_sound achNarOk_implies_opOk @achOpNonAch_implies_achOpOk (fun _ => rfl) hprog hf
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
        have slots : ∀ f ∈ ach21Flags, isAchSlot ⟨.g,f⟩ = true := by decide
        exact ⟨by simp [Store.read_write,(outside_ne hno (k := ⟨.g,123⟩) (by decide)).symm],
          by simp [Store.read_write,(outside_ne hno (k := ⟨.g,102⟩) (by decide)).symm],
          flagSum_write_of_not_mem fun f hf => outside_ne hno (slots f hf)⟩
      cases transfer hexec hnowr htgt with
      | exit => exact achInv_title hmode hprevOut.1 hprevOut.2 h
      | pop d rest hs =>
        have out := h.stackOut
        rw [hs,List.forall_mem_cons] at out
        exact achInv_unchanged_cursor out.1 hprevOut rfl rfl rfl out.2 h
      | move d stk r sys dst stack change =>
        have outside : ∀ x ∈ stk, isAchInterior x.scene x.pc = false :=
          fun x hx => (stack x hx).elim (h.stackOut x) (fun h => by simpa using h)
        have clear : isAchInterior d.scene d.pc = false := by simpa using dst
        rcases change with rfl | ⟨k,v,_,hw,_,rfl⟩
        · exact achInv_unchanged_cursor clear hprevOut rfl rfl rfl outside h
        obtain ⟨h1,h2,h3⟩ := hwriteUnchanged k v ((fun h => by simpa using h) hw)
        exact achInv_unchanged_cursor clear hprevOut h1 h2 h3 outside h
    | some b =>
      obtain ⟨hb,sc,lo,hi⟩ := achBlockAtFast_some hblk
      simp only [hblk, beq_iff_eq] at hop
      obtain ⟨scene,pc⟩ := c
      change b.scene = scene at sc
      subst scene
      have phase (k : Nat) (lt : k < 6) (e : pc = b.testPc+k) :
          isAchPending s.cursor = (k == 2) ∧ isPlatPending s.cursor = (k == 3 || k == 4) := by
        rw [cur,e]; exact achPhase b hb k (List.mem_range.mpr lt)
      have row (k : Nat) (lt : k < 6) (e : pc = b.testPc+k) :
          achRow.Holds s.regs (if k == 2 then 1 else 0) := by
        have eq := h.eq
        rw [(phase k lt e).1] at eq
        exact eq
      dsimp only at hop lo hi
      split at hop
      · rename_i e
        have eq := row 0 (by decide) e
        obtain ⟨a,p⟩ := phase 0 (by decide) e
        subst pc
        rw [eq_of_beq hop] at hexec
        rw [testedEq hexec]
        split
        · rename_i fresh
          exact achAt hb 1 (by decide) h h.nonneg eq (fun _ => fresh) (by simp) h.platImp
            (fun _ _ => h.platComplete a p)
        · exact achAt hb 3 (by decide) h h.nonneg eq (by simp) (by simp) h.platImp (by simp)
      split at hop
      · rename_i _ e
        have eq := row 1 (by decide) e
        subst pc
        rw [eq_of_beq hop] at hexec
        rw [assigned hexec]
        have mem := achBlocks_flags_mem b hb
        have ne : ∀ f ∈ ach21Flags, (⟨.g,123⟩ : Slot) ≠ ⟨.g,f⟩ ∧
            (⟨.g,102⟩ : Slot) ≠ ⟨.g,f⟩ := by decide
        obtain ⟨n,m⟩ := ne _ mem
        refine achAt hb 2 (by decide) h ?_ (achRow.conserve eq (.award mem (h.atSet b hb cur)))
          (by simp) (by simp) ?_ (by simp)
        · simpa only [Store.read_write,n,↓reduceIte] using h.nonneg
        · simpa only [Store.read_write,n,m,↓reduceIte] using h.platImp
      split at hop
      · rename_i e
        have eq := row 2 (by decide) e
        subst pc
        rw [eq_of_beq hop] at hexec
        rw [assigned hexec]
        refine achAt hb 3 (by decide) h ?_ (achRow.conserve eq .settle)
          (by simp) (by simp) ?_ (by simp)
        · simp [Expr.eval, Store.read_write]; have := h.nonneg; omega
        · simp [Expr.eval, Store.read_write]
          intro plat
          have := h.platImp plat
          change s.regs.read ⟨.g,123⟩ + 1 = flagSum ach21Flags s.regs at eq
          omega
      split at hop
      · rename_i e
        have eq := row 3 (by decide) e
        subst pc
        rw [eq_of_beq hop] at hexec
        rw [testedEq hexec]
        split
        · rename_i full
          exact achAt hb 4 (by decide) h h.nonneg eq (by simp) (fun _ => full) h.platImp (by simp)
        · rename_i ne
          exact achAt hb 5 (by decide) h h.nonneg eq (by simp) (by simp) h.platImp
            (fun _ _ full => (ne full).elim)
      have e : pc = b.testPc+4 := by omega
      have eq := row 4 (by decide) e
      subst pc
      rw [eq_of_beq hop] at hexec
      rw [assigned hexec]
      have same : (s.regs.write ⟨.g,102⟩ 1).read ⟨.g,123⟩ = s.regs.read ⟨.g,123⟩ := by
        simp [Store.read_write]
      have sum : flagSum ach21Flags (s.regs.write ⟨.g,102⟩ 1) = flagSum ach21Flags s.regs :=
        flagSum_write_of_not_mem fun _ mem e => by cases e; exact absurd mem (by decide)
      exact achAt hb 5 (by decide) h (same.symm ▸ h.nonneg) (achRow.conserve eq (.boundary same sum))
        (by simp) (by simp) (fun _ => same.trans (h.atPlat b hb cur)) (by simp [Expr.eval, Store.read_write])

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
  (orbGainBlocks.filter (·.scene == sc)).find? fun b => b.testPc ≤ pc && pc ≤ b.addPc

def orbSpendAt (sc pc : Nat) : Option OrbSpendBlock :=
  (orbSpendBlocks.filter (·.scene == sc)).find? fun b => b.testPc ≤ pc && pc ≤ b.subPc

def isOrbInterior (sc pc : Nat) : Bool :=
  (orbGainAt sc pc).any (fun b => b.testPc < pc) ||
  (orbSpendAt sc pc).any (fun b => b.testPc < pc)

def orbPending (c : Option Cursor) : Int :=
  match c with
  | none => 0
  | some ⟨sc,pc⟩ =>
    if !isOrbInterior sc pc then 0
    else if (orbGainAt sc pc).any (fun b => b.testPc + 2 ≤ pc) then 1
    else if (orbSpendAt sc pc).any (fun b => b.subPc == pc) then -1 else 0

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
    writes (orbWriteAllowed sc pc) op &&
    edges sc pc (orbEdgeAllowed sc pc)
      (fun i j => orbEdgeAllowed sc pc i j && !isOrbStrictRegion i j) op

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
      !((orbGainBlocks.filter (·.scene == sc)).any fun b => rangeOverlaps base hi b.testPc b.addPc) &&
      !((orbSpendBlocks.filter (·.scene == sc)).any fun b => rangeOverlaps base hi b.testPc b.subPc)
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

def checkSceneOrb := checkRegion isOrbScene orbOpOk orbNarOk orbOpNonOrb

def checkLightOrbs (p : Program) : Bool :=
  checkMonotone p &&
  !isOrbSlot p.mode &&
  p.entries.all (fun e => !isOrbAnyGuarded e.scene 0) &&
  p.sceneList.all checkSceneOrb

private def orbRow : LinearRow :=
  ⟨0, orbFlags, some 32, by decide, by decide, by decide⟩

private theorem orbFlags_subset_monotone :
    ∀ f ∈ orbFlags, isMonotoneSlot ⟨.g, f⟩ = true := by decide

private theorem cursor_eq {c : Cursor} {sc pc : Nat} (h1 : c.scene = sc) (h2 : c.pc = pc) :
    c = ⟨sc, pc⟩ := by
  cases c; cases h1; cases h2; rfl

/-- A binary row is bounded by the size of any support containing its nonzero flags. -/
private theorem flagSum_support {fs : List Nat} {r : Store} (p : Nat → Bool)
    (hbin : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1)
    (support : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 1 → p f = true) :
    flagSum fs r ≤ ((fs.filter p).length : Int) := by
  induction fs with
  | nil => simp [flagSum]
  | cons f xs ih =>
    have bound := ih (fun i hi => hbin i (List.mem_cons_of_mem _ hi))
      (fun i hi => support i (List.mem_cons_of_mem _ hi))
    have head := support f (by simp)
    rcases hbin f (by simp) with hz | ho <;> cases hp : p f <;> simp [flagSum, hp] at head ⊢ <;> omega

private theorem flagSum_eq_length_imp_all_one {fs : List Nat} {r : Store}
    (hbin : ∀ f ∈ fs, r.read ⟨.g, f⟩ = 0 ∨ r.read ⟨.g, f⟩ = 1)
    (heq : flagSum fs r = Int.ofNat fs.length) :
    ∀ f ∈ fs, r.read ⟨.g, f⟩ = 1 := by
  have bound := flagSum_support (fun i => r.read ⟨.g,i⟩ == 1) hbin (fun _ _ h => beq_iff_eq.mpr h)
  intro f hf
  refine beq_iff_eq.mp (Decidable.byContradiction fun h => ?_)
  have lt :=
    (List.length_filter_lt_length_iff_exists (l := fs) (p := fun i => r.read ⟨.g,i⟩ == 1)).mpr ⟨f,hf,h⟩
  rw [heq] at bound
  exact Nat.not_le_of_lt lt (Int.ofNat_le.mp bound)

theorem flagSum_of_all_one {fs : List Nat} {r : Store}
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
  refine flagSum_support (fun i => i != 33 && i != 10) hbin ?_
  intro i _ one
  simp only [Bool.and_eq_true, bne_iff_ne]
  exact ⟨fun e => by subst i; omega, fun e => by subst i; omega⟩

section
-- Decide closed interval obligations directly on the finite block table.
-- The truncated length also covers empty intervals.
local instance (lo hi : Nat) (p : Nat → Prop) [DecidablePred p] :
    Decidable (∀ i, lo ≤ i → i ≤ hi → p i) :=
  @decidable_of_iff _ (∀ i ∈ List.range' lo (hi+1-lo), p i) (by
    simp only [List.mem_range'_1, and_imp]
    exact ⟨fun h i l u => h i l (by omega), fun h i l u => h i l (by omega)⟩)
    (List.decidableBAll p _)

-- A gain can enter a flag write only at its own first successor. The
-- three wish windows at any destination are inherited from the block.
private abbrev GainDest (b : OrbGainBlock) (x : Nat) (δ : Int) (fresh : Bool) :=
  orbPending (some ⟨b.scene,x⟩) = δ ∧
  (∀ d ∈ orbGainBlocks, (⟨b.scene,x⟩ : Cursor) = ⟨d.scene,d.testPc+1⟩ → fresh = true ∧ b = d) ∧
  (inWish33 b.scene x = true → inWish33 b.scene b.testPc = true) ∧
  (inWishGuard b.scene x = true → inWishGuard b.scene b.testPc = true) ∧
  (inWish10 b.scene x = true → inWish10 b.scene b.testPc = true)

local instance (b x δ fresh) : Decidable (GainDest b x δ fresh) := by
  unfold GainDest
  infer_instance

private theorem orbGainAt_spec {sc pc : Nat} {b : OrbGainBlock} (h : orbGainAt sc pc = some b) :
    b ∈ orbGainBlocks ∧ b.scene = sc ∧ b.testPc ≤ pc ∧ pc ≤ b.addPc ∧ b.flag ∈ orbFlags ∧
    b.testPc + 2 ≤ b.addPc ∧
    (∀ x, b.testPc + 2 ≤ x → x ≤ b.addPc → GainDest b x 1 false) ∧
    orbPending (some ⟨b.scene,b.testPc⟩) = 0 ∧
    GainDest b (b.testPc+1) 0 true ∧ GainDest b (b.addPc+1) 0 false ∧ GainDest b b.skipTo 0 false ∧
    (b.scene ≠ 6429 ∧ b.scene ≠ 6729) ∧
    (∀ x, b.testPc ≤ x → x ≤ b.addPc →
      (b.flag = 33 → inWish33 b.scene x = true) ∧
      (b.flag = 10 → inWish10 b.scene x = true ∧ inWishGuard b.scene x = true) ∧
      (inWish33 b.scene b.testPc = true → inWish33 b.scene x = true) ∧
      (inWishGuard b.scene b.testPc = true → inWishGuard b.scene x = true) ∧
      (inWish10 b.scene b.testPc = true → inWish10 b.scene x = true)) := by
  rw [orbGainAt, findInterval] at h
  have hm := List.mem_of_find?_eq_some h
  have hr := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  obtain ⟨⟨rfl,lo⟩,hi⟩ := hr
  refine ⟨hm,rfl,lo,hi,?_⟩
  clear h lo hi
  revert b
  decide +kernel

end

-- Spending has two guarded successors and two exits. The exits carry
-- neither a live positivity requirement nor a pending subtraction.
private abbrev SpendDest (b : OrbSpendBlock) (x : Nat) (δ : Int) (fresh sub live : Bool) :=
  orbPending (some ⟨b.scene,x⟩) = δ ∧
  (∀ d ∈ orbSpendBlocks, (⟨b.scene,x⟩ : Cursor) = ⟨d.scene,d.testPc+1⟩ → fresh = true) ∧
  (((⟨b.scene,x⟩ : Cursor) = ⟨6429,151⟩ ∨ (⟨b.scene,x⟩ : Cursor) = ⟨6729,114⟩) → sub = true) ∧
  inSpendFuko b.scene x = live ∧ inSpendPos b.scene x = live

private theorem orbSpendAt_spec {sc pc : Nat} {b : OrbSpendBlock} (h : orbSpendAt sc pc = some b) :
    b ∈ orbSpendBlocks ∧ b.scene = sc ∧ b.testPc ≤ pc ∧ pc ≤ b.subPc ∧
    b.subPc = b.testPc + 2 ∧
    orbPending (some ⟨b.scene,b.testPc⟩) = 0 ∧
    SpendDest b (b.testPc+1) 0 true false true ∧
    SpendDest b b.subPc (-1) false true true ∧
    SpendDest b (b.subPc+1) 0 false false false ∧
    SpendDest b b.skipTo 0 false false false ∧
    inSpendFuko b.scene b.testPc = true ∧ inSpendPos b.scene b.testPc = true ∧
    b.scene ≠ 6802 ∧ (∀ d ∈ orbGainBlocks, b.scene ≠ d.scene) := by
  rw [orbSpendAt, findInterval] at h
  have hm := List.mem_of_find?_eq_some h
  have hr := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr
  refine ⟨hm,hr.1.1,hr.1.2,hr.2,?_⟩
  clear h hr
  revert b
  decide +kernel

private theorem not_orbInterior_implies {sc pc : Nat} (h : isOrbInterior sc pc = false) :
    orbPending (some ⟨sc, pc⟩) = 0 ∧
    (∀ b ∈ orbGainBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 1⟩) ∧
    (∀ b ∈ orbSpendBlocks, (⟨sc, pc⟩ : Cursor) ≠ ⟨b.scene, b.testPc + 1⟩) ∧
    (⟨sc, pc⟩ : Cursor) ≠ ⟨6429, 151⟩ ∧ (⟨sc, pc⟩ : Cursor) ≠ ⟨6729, 114⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [orbPending, h]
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
  simp [isOrbInterior, hg, hs]

private theorem not_isOrbScene_bounds {sc : Nat} (h : isOrbScene sc = false) :
    ∀ pc, orbGainAt sc pc = none ∧ orbSpendAt sc pc = none ∧ isOrbAnyGuarded sc pc = false := by
  intro pc
  have hne6429 : sc ≠ 6429 := fun e => by subst e; exact absurd h (by decide)
  have hne6729 : sc ≠ 6729 := fun e => by subst e; exact absurd h (by decide)
  have hne6802 : sc ≠ 6802 := fun e => by subst e; exact absurd h (by decide)
  have hg : orbGainAt sc pc = none := by
    rw [orbGainAt, findInterval]
    apply List.find?_eq_none.mpr
    intro b hb he
    have all : ∀ x ∈ orbGainBlocks, isOrbScene x.scene = true := by decide
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact Bool.noConfusion ((all b hb).symm.trans (he.1.1 ▸ h : isOrbScene b.scene = false))
  have hs : orbSpendAt sc pc = none := by
    rw [orbSpendAt, findInterval]
    apply List.find?_eq_none.mpr
    intro b hb he
    have all : ∀ x ∈ orbSpendBlocks, isOrbScene x.scene = true := by decide
    simp only [Bool.and_eq_true, beq_iff_eq] at he
    exact Bool.noConfusion ((all b hb).symm.trans (he.1.1 ▸ h : isOrbScene b.scene = false))
  refine ⟨hg,hs,?_⟩
  · have hni := orbNone_implies_not_interior hg hs
    simp [isOrbAnyGuarded, isOrbStrictRegion, hni, inSpendFuko, inSpendPos, inWish33,
      inWishGuard, inWish10, hne6429, hne6729, hne6802]

private theorem orbOpNonOrb_implies_orbOpOk {sc pc : Nat} {op : Op}
    (hns : isOrbScene sc = false) (hok : orbOpNonOrb op = true) :
    orbOpOk sc pc op = true := by
  have h0 := not_isOrbScene_bounds hns pc
  have h1 := not_isOrbScene_bounds hns (pc + 1)
  have free (i j : Nat) (h : isOrbAnyGuarded i j = false) : orbEdgeAllowed sc pc i j = true := by
    simp only [isOrbAnyGuarded, isOrbStrictRegion, Bool.or_eq_false_iff] at h
    obtain ⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩ := h
    simp [orbEdgeAllowed, a,b,d,e,f,g]
  have localEdge (j : Nat) := free sc j (not_isOrbScene_bounds hns j).2.2
  have strict := (Bool.or_eq_false_iff.mp h1.2.2).1
  have wish := (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h0.2.2).1).2
  have off : sc ≠ 6429 ∧ sc ≠ 6729 ∧ sc ≠ 6802 := by
    refine ⟨?_,?_,?_⟩ <;> (intro e; subst e; exact absurd hns (by decide))
  simp only [orbOpOk, h0.1, h0.2.1]
  cases op <;>
    simp [orbOpNonOrb, orbOpOutsideBlock, off.1, off.2.1, off.2.2, writes, edges,
      orbWriteAllowed, wish, localEdge, strict] at hok ⊢
  all_goals first | exact hok | exact free _ _ hok

private theorem orbNarOk_implies_opOk (sc b n q : Nat) (hnar : orbNarOk sc b n = true)
    (hlo : b ≤ q) (hhi : q < b + n) (line serial : Nat) :
    orbOpOk sc q (Instr.mk line (.nar (some serial))).op = true := by
  by_cases hsc : isOrbScene sc = true
  · have hn0b : (n == 0) = false := beq_false_of_ne (by omega)
    simp only [orbNarOk, List.any_filter, hsc, Bool.not_true, hn0b, Bool.or_self, Bool.false_eq_true,
      ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, rangeOverlaps,
      decide_eq_true_eq, beq_iff_eq, not_and] at hnar
    obtain ⟨⟨⟨hnoGain, hnoSpend⟩, ⟨⟨hng1, hng2⟩, hng3⟩⟩,
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hniEnd, hsfEnd⟩, hspEnd⟩, hw33End⟩, hwgEnd⟩, hw10End⟩,
        h6429a⟩, h6429b⟩, h6729a⟩, h6729b⟩, h6802a⟩, h6802b⟩, h6802c⟩⟩ := hnar
    have outside (x : Nat) (l : b ≤ x) (u : x < b+n) :
        orbGainAt sc x = none ∧ orbSpendAt sc x = none := by
      constructor
      · cases hg : orbGainAt sc x with
        | none => rfl
        | some blk =>
          obtain ⟨mem,scene,lo,hi,_⟩ := orbGainAt_spec hg
          exact (hnoGain blk mem scene (by omega) (by omega)).elim
      · cases hs : orbSpendAt sc x with
        | none => rfl
        | some blk =>
          obtain ⟨mem,scene,lo,hi,_⟩ := orbSpendAt_spec hs
          exact (hnoSpend blk mem scene (by omega) (by omega)).elim
    obtain ⟨hgainNone,hspendNone⟩ := outside q hlo hhi
    simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hng1 hng2 hng3 h6429a h6429b h6729a h6729b h6802a h6802b h6802c
    have hnotGate :
        !(sc == 6429 && q == 117) ∧ !(sc == 6429 && q == 144) ∧
        !(sc == 6729 && q == 80) ∧ !(sc == 6729 && q == 107) ∧
        !(sc == 6802 && q == 2157) ∧ !(sc == 6802 && q == 2158) ∧
        !(sc == 6802 && q == 2620) := by
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      clear h6429a h6429b h6729a h6729b h6802a h6802b h6802c
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
    have hnotIntNext : isOrbInterior sc (q + 1) = false := by
      by_cases hlast : q + 1 = b + n
      · rwa [hlast]
      · obtain ⟨hg,hs⟩ := outside (q+1) (by omega) (by omega)
        exact orbNone_implies_not_interior hg hs
    have hedge : orbEdgeAllowed sc q sc (q + 1) = true := by
      simp only [orbEdgeAllowed, hnotIntNext, Bool.not_false, Bool.true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      -- At the last edge use the endpoint contract. In the interior, a
      -- window can only be entered at its left endpoint, excluded by noEnter.
      by_cases last : q + 1 = b + n
      · rw [← last, Nat.add_sub_cancel] at hsfEnd hspEnd hw33End hwgEnd hw10End
        exact ⟨⟨⟨⟨hsfEnd, hspEnd⟩, hw33End⟩, hwgEnd⟩, hw10End⟩
      clear hng1 hng2 hng3 hnotGate
      simp only [inSpendFuko, inSpendPos, inWish33, inWishGuard, inWish10,
        Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · clear h6429b h6729b h6802a h6802b h6802c
        intro h; omega
      · clear h6429a h6729a h6802a h6802b h6802c
        intro h; omega
      all_goals clear h6429a h6429b h6729a h6729b
      all_goals intro h; omega
    simp only [orbOpOk, hgainNone, hspendNone, orbOpOutsideBlock]
    simp only [Bool.not_eq_true'] at hnotGate
    simp only [writes, edges, hnotGate.1, hnotGate.2.1, hnotGate.2.2.1, hnotGate.2.2.2.1, hnotGate.2.2.2.2.1,
      hnotGate.2.2.2.2.2.1, hnotGate.2.2.2.2.2.2, Bool.false_eq_true, ↓reduceIte, hedge, Bool.true_and]
  · simp only [Bool.not_eq_true] at hsc
    exact orbOpNonOrb_implies_orbOpOk (op := .nar (some serial)) hsc rfl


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
  have h0 := title_frame (s := s) hmode 0 (by decide)
  have h32 := title_frame (s := s) hmode 32 (by decide)
  have h33 := title_frame (s := s) hmode 33 (by decide)
  have h10 := title_frame (s := s) hmode 10 (by decide)
  have h2 : (title p s).regs.read ⟨.g, 2⟩ = s.regs.read ⟨.g, 2⟩ := by
    simp [title, titleUpdate_read_ne (Ne.symm hmode2), Store.read_persistent]
  have hsum := title_sum (s := s) hmode orbFlags (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]; exact h.nonneg
  · have heq := h.eq; rw [hpend] at heq
    exact orbRow.conserve (r := s.regs) (δ := 0) heq
      (.boundary h0 (by simp only [LinearRow.total, orbRow]; rw [hsum, h32]))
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
    (h2 : s.regs.read ⟨.g, 2⟩ = 1 → regs.read ⟨.g, 2⟩ = 1)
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
  · have heq := h.eq; rw [hprevPend] at heq
    simp only [hpend0]
    exact orbRow.conserve (r := s.regs) (δ := 0) heq
      (.boundary h0 (by simp only [LinearRow.total, orbRow]; rw [hsum, h32]))
  · intro b hb hc; simp only [Option.some.injEq] at hc; exact False.elim (hneG b hb hc)
  · intro b hb hc; simp only [Option.some.injEq] at hc; exact False.elim (hneS b hb hc)
  · intro h1; apply h2; exact h.spendReqFuko (by rwa [← h32])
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
  rcases splitStep step with ⟨e,he,cur,rfl⟩ | ⟨c,ins,a,cur,hf,hexec⟩
  · have heOut : isOrbAnyGuarded e.scene 0 = false := by
      have hall := Array.all_eq_true_iff_forall_mem.mp hentries e he
      simpa using hall
    simp only [isOrbAnyGuarded, isOrbStrictRegion, Bool.or_eq_false_iff] at heOut
    exact orbInv_outside_step heOut.1.1.1.1.1 (by rw [cur]; rfl)
      (Store.read_persistent s.regs 0) (Store.read_persistent s.regs 32)
      (Store.read_persistent s.regs 33) (Store.read_persistent s.regs 10)
      (fun h2 => (Store.read_persistent s.regs 2).trans h2) (flagSum_persistent orbFlags s.regs)
      (by simp [heOut.1.1.1.1.2]) (by simp [heOut.1.1.1.2]) (by simp [heOut.1.1.2])
      (by simp [heOut.2]) (by simp [heOut.1.2]) (fun _ hc => by cases hc) h
  · have hop : orbOpOk c.scene c.pc ins.op = true :=
      checkRegion_sound orbNarOk_implies_opOk @orbOpNonOrb_implies_orbOpOk (fun _ => rfl) hprog hf
    rw [orbOpOk] at hop
    cases hgb : orbGainAt c.scene c.pc with
    | some b =>
      obtain ⟨hb,sc,lo,hi,mem,len,mid,start,first,finish,skip,away,windows⟩ := orbGainAt_spec hgb
      simp only [hgb,beq_iff_eq] at hop
      obtain ⟨scene,pc⟩ := c
      change b.scene = scene at sc
      subst scene
      dsimp only at hop lo hi
      obtain ⟨w33,w10,i33,ig,i10⟩ := windows pc lo hi
      -- Reuse the source guards and stack for every gain successor. Only
      -- a flag write can introduce a new wish implication.
      have gain {x δ fresh} (dest : GainDest b x δ fresh) (r : Store)
          (nn : 0 ≤ r.read ⟨.g,0⟩) (row : orbRow.Holds r δ)
          (zero : fresh = true → r.read ⟨.g,b.flag⟩ = 0)
          (g32 : r.read ⟨.g,32⟩ = s.regs.read ⟨.g,32⟩)
          (f45 : r.read ⟨.f,45⟩ = s.regs.read ⟨.f,45⟩)
          (keep : s.regs.read ⟨.g,2⟩ = 1 → r.read ⟨.g,2⟩ = 1)
          (req33 : r.read ⟨.g,33⟩ = 1 → s.regs.read ⟨.g,32⟩ = 1)
          (req10 : r.read ⟨.g,10⟩ = 1 → s.regs.read ⟨.g,32⟩ = 1) :
          OrbInv {s with cursor := some ⟨b.scene,x⟩, regs := r} := by
        obtain ⟨pending,set,d33,dg,d10⟩ := dest
        refine ⟨nn,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
        · rw [pending]; exact row
        · intro d hd e
          obtain ⟨yes,rfl⟩ := set d hd (Option.some.inj e)
          exact zero yes
        · simp [orbSpendBlocks,away.1,away.2]
        · rw [g32]; exact fun one => keep (h.spendReqFuko one)
        · rw [g32]; exact req33
        · rw [g32]; exact req10
        · simp [away.1,away.2]
        · simp [inSpendFuko,away.1,away.2]
        · simp [inSpendPos,away.1,away.2]
        · intro d e w; cases e; exact g32.trans (h.inWish33Ok _ cur (i33 (d33 w)))
        · intro d e w; cases e; rw [g32,f45]; exact h.inWishGuardOk _ cur (ig (dg w))
        · intro d e w; cases e; rw [f45]; exact h.inWish10Ok _ cur (i10 (d10 w))
        · rw [g32,f45]; exact h.stackOk
      have eq := h.eq
      rw [cur] at eq
      split at hop
      · subst pc
        rw [start] at eq
        rw [eq_of_beq hop] at hexec
        rw [testedEq hexec]
        split
        · rename_i zero
          exact gain first _ h.nonneg eq (fun _ => zero) rfl rfl id h.wish33ReqSpend h.wish10ReqSpend
        · exact gain skip _ h.nonneg eq (by simp) rfl rfl id h.wish33ReqSpend h.wish10ReqSpend
      split at hop
      · subst pc
        rw [first.1] at eq
        rw [eq_of_beq hop] at hexec
        rw [assigned hexec]
        have ne : ∀ f ∈ orbFlags, (⟨.g,0⟩ : Slot) ≠ ⟨.g,f⟩ ∧
            (⟨.g,32⟩ : Slot) ≠ ⟨.g,f⟩ ∧ (⟨.g,2⟩ : Slot) ≠ ⟨.g,f⟩ := by decide
        obtain ⟨n0,n32,n2⟩ := ne _ mem
        refine gain (mid _ (Nat.le_refl _) len) _ ?_
          (orbRow.conserve (r := s.regs) (δ := 0) eq (.award mem (h.atGainSet b hb cur)))
          (by simp) ?_ ?_ ?_ ?_ ?_
        · simpa only [Store.read_write,n0,↓reduceIte] using h.nonneg
        · simp [Store.read_write,n32]
        · simp [Store.read_write]
        · simp [Store.read_write,n2]
        · by_cases e : b.flag = 33
          · exact fun _ => h.inWish33Ok _ cur (w33 e)
          · simpa [Store.read_write,Ne.symm e] using h.wish33ReqSpend
        · by_cases e : b.flag = 10
          · obtain ⟨inside,guarded⟩ := w10 e
            exact fun _ => hbin32.resolve_left fun z =>
              h.inWish10Ok _ cur inside (h.inWishGuardOk _ cur guarded z)
          · simpa [Store.read_write,Ne.symm e] using h.wish10ReqSpend
      have lower : b.testPc+2 ≤ pc := by omega
      rw [(mid pc lower hi).1] at eq
      split at hop
      · -- Nested achievement instructions may only write disjoint slots
        -- or branch within the same pending interval.
        have middle (x : Nat) (l : b.testPc+2 ≤ x) (u : x ≤ b.addPc) (r : Store)
            (read : ∀ k, isOrbSlot k = true → r.read k = s.regs.read k)
            (sum : flagSum orbFlags r = flagSum orbFlags s.regs)
            (f45 : r.read ⟨.f,45⟩ = s.regs.read ⟨.f,45⟩)
            (keep : s.regs.read ⟨.g,2⟩ = 1 → r.read ⟨.g,2⟩ = 1) :
            OrbInv {s with cursor := some ⟨b.scene,x⟩, regs := r} := by
          refine gain (mid x l u) r ?_ ?_ (by simp) (read _ (by decide)) f45 keep ?_ ?_
          · rw [read _ (by decide)]; exact h.nonneg
          · simp only [LinearRow.Holds,LinearRow.total,orbRow,sum]
            rw [read ⟨.g,0⟩ (by decide),read ⟨.g,32⟩ (by decide)]; exact eq
          · rw [read _ (by decide)]; exact h.wish33ReqSpend
          · rw [read _ (by decide)]; exact h.wish10ReqSpend
        cases op : ins.op <;> simp only [op] at hop <;> try contradiction
        · rename_i k e
          rw [op] at hexec
          obtain rfl := assigned hexec
          simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at hop
          have ne : ∀ x, isOrbSlot x = true → k ≠ x := by
            rintro _ hx rfl; simp [hx] at hop
          have slots : ∀ f ∈ orbFlags, isOrbSlot ⟨.g,f⟩ = true := by decide
          exact middle (pc+1) (by omega) (by omega) _
            (fun x hx => by simp [Store.read_write,Ne.symm (ne x hx)])
            (flagSum_write_of_not_mem fun f hf => ne _ (slots f hf))
            (by simp [Store.read_write,Ne.symm hop.2])
            ((checkMonotone_sound hmono).1 (.cons step (.refl _)) ⟨.g,2⟩ (by decide))
        · rw [op] at hexec
          obtain rfl := tested hexec
          simp only [Bool.and_eq_true,decide_eq_true_eq] at hop
          split
          · exact middle (pc+1) (by omega) (by omega) _ (fun _ _ => rfl) rfl rfl id
          · exact middle _ hop.1 hop.2 _ (fun _ _ => rfl) rfl rfl id
      · have e : pc = b.addPc := by omega
        subst pc
        rw [eq_of_beq hop] at hexec
        rw [assigned hexec]
        refine gain finish _ ?_ (orbRow.conserve (r := s.regs) (δ := 1) eq .settle)
          (by simp) ?_ ?_ ?_ ?_ ?_ <;> simp [Expr.eval, Store.read_write]
        · have := h.nonneg; omega
        · exact h.wish33ReqSpend
        · exact h.wish10ReqSpend
    | none =>
      simp only [hgb] at hop
      cases hsb : orbSpendAt c.scene c.pc with
      | some b =>
        obtain ⟨hb,sc,lo,hi,len,start,first,sub,finish,skip,sf,sp,away,noGain⟩ := orbSpendAt_spec hsb
        simp only [hsb,beq_iff_eq] at hop
        obtain ⟨scene,pc⟩ := c
        change b.scene = scene at sc
        subst scene
        dsimp only at hop lo hi
        have spend {x δ fresh debit live} (dest : SpendDest b x δ fresh debit live) (r : Store)
            (nn : 0 ≤ r.read ⟨.g,0⟩) (row : orbRow.Holds r δ)
            (zero : fresh = true → r.read ⟨.g,32⟩ = 0)
            (once : debit = true → r.read ⟨.g,32⟩ = 1 ∧ r.read ⟨.g,33⟩ = 0 ∧ r.read ⟨.g,10⟩ = 0)
            (inside : live = true → r.read ⟨.g,2⟩ = 1 ∧ 0 < r.read ⟨.g,0⟩)
            (keep : r.read ⟨.g,32⟩ = 1 → r.read ⟨.g,2⟩ = 1)
            (req33 : r.read ⟨.g,33⟩ = 1 → r.read ⟨.g,32⟩ = 1)
            (req10 : r.read ⟨.g,10⟩ = 1 → r.read ⟨.g,32⟩ = 1)
            (guarded : r.read ⟨.g,32⟩ = 0 → s.regs.read ⟨.g,32⟩ = 0)
            (f45 : r.read ⟨.f,45⟩ = s.regs.read ⟨.f,45⟩) :
            OrbInv {s with cursor := some ⟨b.scene,x⟩, regs := r} := by
          obtain ⟨pending,set,dec,fuko,pos⟩ := dest
          refine ⟨nn,?_,?_,?_,keep,req33,req10,?_,?_,?_,?_,?_,?_,?_⟩
          · rw [pending]; exact row
          · intro d hd e; exact (noGain d hd (congrArg Cursor.scene (Option.some.inj e))).elim
          · exact fun d hd e => zero (set d hd (Option.some.inj e))
          · intro e; exact once (dec (e.imp Option.some.inj Option.some.inj))
          · intro d e u; cases e; exact (inside (fuko.symm.trans u)).1
          · intro d e u; cases e; exact (inside (pos.symm.trans u)).2
          · simp [inWish33,away]
          · simp [inWishGuard,away]
          · simp [inWish10,away]
          · rw [f45]
            exact fun d hd => ⟨(h.stackOk d hd).1,fun w z => (h.stackOk d hd).2 w (guarded z)⟩
        have eq := h.eq
        rw [cur] at eq
        split at hop
        · subst pc
          rw [start] at eq
          rw [eq_of_beq hop] at hexec
          rw [testedEq hexec]
          split
          · rename_i z
            exact spend first _ h.nonneg eq (fun _ => z) (by simp)
              (fun _ => ⟨h.inSpendFukoOk _ cur sf,h.inSpendPosOk _ cur sp⟩)
              h.spendReqFuko h.wish33ReqSpend h.wish10ReqSpend id rfl
          · exact spend skip _ h.nonneg eq (by simp) (by simp) (by simp)
              h.spendReqFuko h.wish33ReqSpend h.wish10ReqSpend id rfl
        split at hop
        · subst pc
          rw [first.1] at eq
          rw [eq_of_beq hop] at hexec
          rw [assigned hexec]
          have z := h.atSpendSet b hb cur
          have two := h.inSpendFukoOk _ cur first.2.2.2.1
          have pos := h.inSpendPosOk _ cur first.2.2.2.2
          have off (i : Nat) (m : isMonotoneSlot ⟨.g,i⟩ = true)
              (req : s.regs.read ⟨.g,i⟩ = 1 → s.regs.read ⟨.g,32⟩ = 1) :
              s.regs.read ⟨.g,i⟩ = 0 :=
            ((checkMonotone_sound hmono).2 names hreach _ m).resolve_right fun one => by
              have := req one; omega
          have clear33 := off 33 (by decide) h.wish33ReqSpend
          have clear10 := off 10 (by decide) h.wish10ReqSpend
          rw [← len]
          refine spend sub _ ?_ (orbRow.conserve (r := s.regs) (δ := 0) eq (.debit (f := 32) rfl z))
            (by simp) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
            simp [Expr.eval,Store.read_write,h.nonneg,two,pos,clear33,clear10]
        have e : pc = b.subPc := by omega
        subst pc
        rw [sub.1] at eq
        have pos := h.inSpendPosOk _ cur sub.2.2.2.2
        rw [eq_of_beq hop] at hexec
        rw [assigned hexec]
        dsimp only [Expr.eval]
        rw [Int.sub_eq_add_neg]
        refine spend finish _ ?_ (orbRow.conserve (r := s.regs) (δ := -1) eq .settle)
          (by simp) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ <;> simp [Store.read_write]
        · omega
        · exact h.spendReqFuko
        · exact h.wish33ReqSpend
        · exact h.wish10ReqSpend
      | none =>
        -- Outside any orb gain/spend block: orbOpOutsideBlock c.scene c.pc ins.op = true
        simp only [hsb] at hop
        have hcOut : isOrbInterior c.scene c.pc = false := orbNone_implies_not_interior hgb hsb
        have hprevPend : orbPending s.cursor = 0 := by rw [cur]; exact (not_orbInterior_implies hcOut).1
        unfold orbOpOutsideBlock at hop
        repeat' split at hop
        all_goals try
          rw [eq_of_beq hop] at hexec
          have result := tested hexec
          rename_i site
          simp only [Bool.and_eq_true, beq_iff_eq] at site
          obtain ⟨sc,pc⟩ := site
          obtain rfl := result
          split <;> rename_i branch <;>
            refine orbInv_outside_step (by simp only [sc,pc]; decide) hprevPend
              rfl rfl rfl rfl id rfl ?_ ?_ ?_ ?_ ?_ h.stackOk h
          all_goals
            simp [sc,pc,inSpendFuko,inSpendPos,inWish33,inWishGuard,inWish10] <;>
            first
            | apply h.inSpendFukoOk c cur; rw [sc,pc]; decide
            | apply h.inWishGuardOk c cur; rw [sc,pc]; decide
            | simp [Expr.eval,truth] at branch; first | exact branch | exact branch.1 | omega
        · rename_i site
          simp only [Bool.and_eq_true, beq_iff_eq] at site
          obtain ⟨sc,pc⟩ := site
          rw [eq_of_beq hop] at hexec
          obtain rfl := assigned hexec
          refine orbInv_outside_step (by simp only [sc,pc]; decide) hprevPend
            ?_ ?_ ?_ ?_ ?_ (flagSum_write_of_not_mem fun _ _ e => by cases e)
            ?_ ?_ ?_ ?_ ?_ (fun x hx => ⟨(h.stackOk x hx).1, ?_⟩) h <;>
            simp [sc,pc,inSpendFuko,inSpendPos,inWish33,inWish10,Expr.eval,Store.read_write]
        · obtain ⟨wr,flow⟩ := Bool.and_eq_true_iff.mp hop
          have keep2 := (checkMonotone_sound hmono).1 (.cons step (.refl _)) ⟨.g,2⟩ (by decide)
          cases transfer hexec wr flow with
          | exit => exact orbInv_title hmode hmode2 hprevPend h
          | pop d rest hs =>
            have out := h.stackOk
            rw [hs,List.forall_mem_cons] at out
            have ds := out.1.1
            simp only [isOrbStrictRegion,Bool.or_eq_false_iff] at ds
            exact orbInv_outside_step ds.1.1.1.1 hprevPend rfl rfl rfl rfl id rfl
              (by simp [ds.1.1.1.2]) (by simp [ds.1.1.2]) (by simp [ds.1.2])
              out.1.2 (by simp [ds.2]) out.2 h
          | move d stk r sys dst stack change =>
            have facts : (∀ k, isOrbSlot k = true → r.read k = s.regs.read k) ∧
                flagSum orbFlags r = flagSum orbFlags s.regs ∧
                (s.regs.read ⟨.f,45⟩ = 1 → r.read ⟨.f,45⟩ = 1) ∧
                (inWish10 c.scene c.pc = true → r.read ⟨.f,45⟩ = s.regs.read ⟨.f,45⟩) := by
              rcases change with rfl | ⟨k,v,e,hw,hv,rfl⟩
              · exact ⟨fun _ _ => rfl,rfl,id,fun _ => rfl⟩
              simp only [orbWriteAllowed,Bool.and_eq_true,Bool.not_eq_true'] at hw
              have ne : ∀ x, isOrbSlot x = true → k ≠ x := by
                rintro _ hk rfl; simp [hk] at hw
              have slots : ∀ f ∈ orbFlags, isOrbSlot ⟨.g,f⟩ = true := by decide
              refine ⟨fun x hx => by simp [Store.read_write,Ne.symm (ne x hx)],
                flagSum_write_of_not_mem fun f hf => ne _ (slots f hf), ?_⟩
              by_cases eq : k = ⟨.f,45⟩
              · subst k
                simp only [beq_self_eq_true,↓reduceIte,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at hw
                simp [Store.read_write,hv hw.2.1,hw.2.2]
              · simp [Store.read_write,Ne.symm eq]
            obtain ⟨read,sum,f45,f10⟩ := facts
            simp only [orbEdgeAllowed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at dst
            obtain ⟨⟨⟨⟨⟨out,sf⟩,sp⟩,w33⟩,wg⟩,w10⟩ := dst
            have same := read ⟨.g,32⟩ (by decide)
            refine orbInv_outside_step out hprevPend (read _ (by decide)) same
              (read _ (by decide)) (read _ (by decide)) keep2 sum
              (fun z => keep2 (h.inSpendFukoOk c cur (sf z)))
              (fun z => by rw [read _ (by decide)]; exact h.inSpendPosOk c cur (sp z))
              (fun z => same.trans (h.inWish33Ok c cur (w33 z)))
              (fun z hz => f45 (h.inWishGuardOk c cur (wg z) (same.symm.trans hz)))
              (fun z => by rw [f10 (w10 z)]; exact h.inWish10Ok c cur (w10 z)) ?_ h
            intro x hx
            rcases stack x hx with old | pushed
            · exact ⟨(h.stackOk x old).1, fun z hz => f45 ((h.stackOk x old).2 z (same.symm.trans hz))⟩
            simp only [orbEdgeAllowed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at pushed
            exact ⟨pushed.2,fun z hz => f45 (h.inWishGuardOk c cur (pushed.1.1.2 z) (same.symm.trans hz))⟩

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
  · simp only [orbPending]
    split
    · exact .inl rfl
    split
    · exact .inr (.inl rfl)
    split
    · rename_i hs
      generalize hb : orbSpendAt sc pc = opt at hs
      cases opt with
      | none => contradiction
      | some b =>
        have he : (b.subPc == pc) = true := hs
        rw [orbSpendAt, findInterval] at hb
        have mem := List.mem_of_find?_eq_some hb
        have hr := List.find?_some hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hr he
        have sites : ∀ b ∈ orbSpendBlocks,
          (b.scene = 6429 ∧ b.subPc = 151) ∨ (b.scene = 6729 ∧ b.subPc = 114) := by decide
        exact .inr (.inr ⟨rfl, by rw [← hr.1.1, ← he]; simpa using sites b mem⟩)
    · exact .inl rfl

/-- Universal Light Orb bounds and Fuko wish laws across ALL reachable states of CLANNAD
(any name mode, arbitrary interrupts, arbitrary title re-entries):
`0 ≤ G[0] ≤ 13`, spending an orb (`G[32] = 1`) requires Fuko clear (`G[2] = 1`),
both After Story wish orbs (`G[33]`, `G[10]`) require `G[32] = 1`, and reaching
`G[0] = 13` forces `G[32] = 1` and all 14 orb flags set. -/
theorem lightOrbs_bounds_gen {p : Program} (ok : checkLightOrbs p = true)
    {names : NameMode} {s : State}
    (reach : Reachable p {names} s) :
    0 ≤ s.regs.read ⟨.g, 0⟩ ∧ s.regs.read ⟨.g, 0⟩ ≤ 13 ∧
    (s.regs.read ⟨.g, 32⟩ = 1 → s.regs.read ⟨.g, 2⟩ = 1) ∧
    (s.regs.read ⟨.g, 33⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1) ∧
    (s.regs.read ⟨.g, 10⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1) ∧
    (s.regs.read ⟨.g, 0⟩ = 13 → s.regs.read ⟨.g, 32⟩ = 1 ∧ orbPending s.cursor = 0) := by
  have mono : checkMonotone p = true := by
    simp only [checkLightOrbs, Bool.and_eq_true] at ok
    exact ok.1.1.1
  have hinv := checkLightOrbs_sound ok names reach
  have hbin : ∀ f ∈ orbFlags, s.regs.read ⟨.g, f⟩ = 0 ∨ s.regs.read ⟨.g, f⟩ = 1 :=
    fun f hf => (checkMonotone_sound mono).2 names reach _ (orbFlags_subset_monotone f hf)
  have hbin32 : s.regs.read ⟨.g, 32⟩ = 0 ∨ s.regs.read ⟨.g, 32⟩ = 1 :=
    (checkMonotone_sound mono).2 names reach _ (by decide : isMonotoneSlot ⟨.g, 32⟩ = true)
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

/-- An orb counter write can only discharge an outstanding signed offset. -/
private theorem orbCounterFrame {c : Cursor} {op : Op}
    (ok : orbOpOk c.scene c.pc op = true) (zero : orbPending (some c) = 0) :
    writes (fun k _ => k != ⟨.g,0⟩) op = true := by
  unfold orbOpOk at ok
  split at ok
  · rename_i b hb
    obtain ⟨_,sc,_,hi,mem,len,mid,_⟩ := orbGainAt_spec hb
    split at ok
    · rw [eq_of_beq ok]; rfl
    · split at ok
      · have pos : ∀ f ∈ orbFlags, f ≠ 0 := by decide
        rw [eq_of_beq ok]; simp [writes,pos _ mem]
      · split at ok
        · cases op <;> simp [writes] at ok ⊢
          rintro rfl; simp [isOrbSlot] at ok
        · have e := cursor_eq sc.symm (show c.pc = b.addPc by omega)
          rw [e,(mid _ len (Nat.le_refl _)).1] at zero; contradiction
  · split at ok
    · rename_i b hb
      obtain ⟨_,sc,lo,hi,len,_,_,subPc,_⟩ := orbSpendAt_spec hb
      simp only [beq_iff_eq] at ok
      split at ok
      · rw [eq_of_beq ok]; rfl
      · split at ok
        · rw [eq_of_beq ok]; rfl
        · rw [cursor_eq sc.symm (show c.pc = b.subPc by omega),subPc.1] at zero; contradiction
    · unfold orbOpOutsideBlock at ok
      repeat' split at ok
      all_goals try rw [eq_of_beq ok]; rfl
      have wr := (Bool.and_eq_true_iff.mp ok).1
      cases op <;> simp [writes,orbWriteAllowed] at wr ⊢ <;>
        rintro rfl <;> simp [isOrbSlot] at wr

theorem lightOrbs_at_13_gen {p : Program} {names : NameMode} {s : State}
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
  refine reachableIndFrom (P := fun u => u.regs.read ⟨.g,0⟩ = 13) reachST h13
    fun {a b} ha step full => ?_
  have zero := (lightOrbs_at_13_gen hok (reachableTrans reachS ha) full).2.1
  simp only [checkLightOrbs,Bool.and_eq_true,Bool.not_eq_true'] at hok
  rcases splitStep step with ⟨_,_,_,rfl⟩ | ⟨c,i,_,cur,hf,ex⟩
  · exact (Store.read_persistent a.regs 0).trans full
  rw [cur] at zero
  have wr := orbCounterFrame (checkRegion_sound orbNarOk_implies_opOk @orbOpNonOrb_implies_orbOpOk (fun _ => rfl) hok.2 hf) zero
  have flow : edges c.scene c.pc (fun _ _ => true) (fun _ _ => true) i.op = true := by
    cases i.op <;> rfl
  cases transfer ex wr flow with
  | exit =>
    have ne : (⟨.g,0⟩ : Slot) ≠ p.mode := by intro e; rw [← e] at hok; simp [isOrbSlot] at hok
    simp [title,titleUpdate_read_ne ne,Store.read_persistent,full]
  | pop => exact full
  | move _ _ _ _ _ _ change =>
    rcases change with rfl | ⟨k,v,_,hw,_,rfl⟩
    · exact full
    simp [Store.read_write,Ne.symm (bne_iff_ne.mp hw),full]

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
    writes (fun r _ => endWriteAllowed sc pc r) op &&
    edges sc pc (endEdgeAllowed sc pc)
      (fun i j => endEdgeAllowed sc pc i j && !inAllLights i j && !inTrueEndGate i j) op

def endNarOk (sc base n : Nat) : Bool :=
  if !isEndScene sc || n == 0 then true
  else
    let hi := base + n - 1
    !(sc == 9079 && rangeOverlaps base hi 6 6) &&
    !(sc == 6801 && rangeOverlaps base hi 2104 2105) &&
    !(sc == 6803 && rangeOverlaps base hi 87 87)

def checkSceneEnd := checkRegion isEndScene endOpOk endNarOk endOpNonEnd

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
  simp [isEndScene] at hns
  obtain ⟨⟨a,b⟩,c⟩ := hns
  cases op <;>
    simp [endOpNonEnd, endOpOk, writes, edges, endWriteAllowed, endEdgeAllowed,
      inAllLights, inTrueEndGate, inTrueEndScene, inTrueEndPostClear, a, b, c,
      or_assoc, Bool.and_eq_false_iff] at hok ⊢
  all_goals first | exact hok | exact ⟨hok, .inl hok.2⟩

private theorem endNarOk_implies_opOk (sc b n q : Nat) (hnar : endNarOk sc b n = true)
    (hlo : b ≤ q) (hhi : q < b + n) (line serial : Nat) :
    endOpOk sc q (Instr.mk line (.nar (some serial))).op = true := by
  by_cases hn : n = 0
  · omega
  simp [endNarOk, isEndScene, hn, rangeOverlaps, Bool.and_eq_false_iff, Bool.or_eq_true] at hnar
  simp [endOpOk, writes, edges, endEdgeAllowed, inAllLights, inTrueEndGate, inTrueEndPostClear,
    Bool.and_eq_false_iff]
  omega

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

private theorem endInv_persistent {s : State} (h : EndInv s) :
    EndInv {names := s.names, regs := s.regs.filter (·.1.bank == .g)} := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Store.read_persistent] using h.allLightsReq13
  · simpa [Store.read_persistent] using h.trueEndAchReq13
  · simpa [Store.read_persistent] using h.trueEndFlagReq
  · simpa [Store.read_persistent] using h.modeNonneg
  · simpa [Store.read_persistent] using h.modeLe3
  · simpa [Store.read_persistent] using h.mode2Req
  · simpa [Store.read_persistent] using h.mode3Req
  all_goals intro _ hc; cases hc

private theorem endInv_title {p : Program} {s : State}
    (hmode : p.mode = ⟨.g, 1007⟩)
    (hpromos : p.promotions.all endPromoOk = true)
    (h : EndInv s) : EndInv (title p s) := by
  apply title_induction (p := p) (regs := s.regs.filter (·.1.bank == .g))
    (fun r => EndInv {names := s.names, regs := r})
  · exact endInv_persistent h
  intro pr mem r prev enabled
  have ok := Array.all_eq_true_iff_forall_mem.mp hpromos pr mem
  simp only [endPromoOk,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  have bounds : 0 ≤ pr.mode ∧ pr.mode ≤ 3 := by omega
  have school : 2 ≤ pr.mode → ∀ f ∈ schoolClearFlags, r.read ⟨.g,f⟩ = 1 := by
    intro high
    rcases ok with ((e | e) | ⟨_,guard⟩) | ⟨_,guard⟩
    · omega
    · omega
    · exact promo2Guard_sound (by rwa [← guard])
    · exact prev.mode2Req (promo3Guard_sound (by rwa [← guard])).1
  have full : pr.mode = 3 → r.read ⟨.g,45⟩ = 1 ∧ r.read ⟨.g,0⟩ = 13 := by
    intro high
    have guard : pr.guard = promo3Guard := by
      rcases ok with small | large
      · omega
      · exact large.2
    have done45 := (promo3Guard_sound (r := r) (by rwa [← guard])).2
    exact ⟨done45,(prev.trueEndFlagReq done45).1⟩
  rw [hmode]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [Store.read_write] using prev.allLightsReq13
  · simpa [Store.read_write] using prev.trueEndAchReq13
  · simpa [Store.read_write] using prev.trueEndFlagReq
  · simpa [Store.read_write] using bounds.1
  · simpa [Store.read_write] using bounds.2
  · intro ge f hf
    have ne : ∀ i ∈ schoolClearFlags, i ≠ 1007 := by decide
    simpa [Store.read_write,ne f hf] using school (by simpa [Store.read_write] using ge) f hf
  · simpa [Store.read_write] using full
  all_goals intro _ hc; cases hc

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
  rcases splitStep step with ⟨e,he,cur,rfl⟩ | ⟨c,ins,a,cur,hf,hexec⟩
  · have heOut := Array.all_eq_true_iff_forall_mem.mp hentries e he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at heOut
    have kept := endInv_persistent h
    refine ⟨kept.allLightsReq13, kept.trueEndAchReq13, kept.trueEndFlagReq,
      kept.modeNonneg, kept.modeLe3, kept.mode2Req, kept.mode3Req,
      (fun c hc hl => by cases hc; simp [heOut.1.1] at hl),
      (fun c hc hg' => by cases hc; simp [heOut.1.2] at hg'),
      (fun c hc hs' => by cases hc; simp [heOut.2] at hs'),
      (fun c hc hp' => by cases hc; simp only [inTrueEndPostClear, Bool.and_eq_true] at hp'; simp [inTrueEndScene] at heOut; simp [heOut.2] at hp'),
      (fun _ hc => by cases hc)⟩
  · have hop := checkRegion_sound endNarOk_implies_opOk @endOpNonEnd_implies_endOpOk (fun _ => rfl) hprog hf
    unfold endOpOk at hop
    repeat' split at hop
    all_goals try
      rw [eq_of_beq hop] at hexec
      have result := testedEq hexec
      rename_i site
      simp only [Bool.and_eq_true,beq_iff_eq] at site
      obtain ⟨sc,pc⟩ := site
      obtain rfl := result
      split <;> rename_i branch <;>
        refine ⟨h.allLightsReq13,h.trueEndAchReq13,h.trueEndFlagReq,h.modeNonneg,h.modeLe3,
          h.mode2Req,h.mode3Req,?_,?_,?_,?_,h.stackOk⟩ <;>
        simp [sc,pc,inAllLights,inTrueEndGate,inTrueEndScene,inTrueEndPostClear] <;>
        exact branch
    · rename_i site
      simp only [Bool.and_eq_true,beq_iff_eq] at site
      obtain ⟨hsc,hpc⟩ := site
      rw [eq_of_beq hop] at hexec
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
    · rename_i site
      simp only [Bool.and_eq_true,beq_iff_eq] at site
      obtain ⟨hsc,hpc⟩ := site
      rw [eq_of_beq hop] at hexec
      obtain rfl := assigned hexec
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
    · obtain ⟨wr,flow⟩ := Bool.and_eq_true_iff.mp hop
      cases transfer hexec wr flow with
      | exit => exact endInv_title hmode hpromos h
      | pop dest rest hstk =>
        have hd := h.stackOk dest (hstk ▸ List.mem_cons_self _ _)
        have hr : ∀ x ∈ rest, _ := fun x hx => h.stackOk x (hstk ▸ List.mem_cons_of_mem _ hx)
        exact ⟨h.allLightsReq13, h.trueEndAchReq13, h.trueEndFlagReq, h.modeNonneg, h.modeLe3,
          h.mode2Req, h.mode3Req,
          (fun c' hc' hl => by cases hc'; rw [hd.1] at hl; cases hl),
          (fun c' hc' hg' => by cases hc'; rw [hd.2.1] at hg'; cases hg'),
          (fun c' hc' hs' => by cases hc'; exact hd.2.2.1 hs'),
          (fun c' hc' hp' => by cases hc'; exact hd.2.2.2 hp'),
          hr⟩
      | move d stk r sys dst stack change =>
        have frame : ∀ k, r.read k = s.regs.read k ∨ endWriteAllowed c.scene c.pc k = true := by
          intro k
          rcases change with rfl | ⟨x,v,_,hw,_,rfl⟩
          · exact .inl rfl
          by_cases eq : k = x
          · exact .inr (eq.symm ▸ hw)
          · exact .inl (by simp [Store.read_write,eq])
        simp only [endWriteAllowed,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at frame
        have mode : r.read ⟨.g,1007⟩ = s.regs.read ⟨.g,1007⟩ :=
          (frame _).resolve_right (fun f => f.1.1.1 rfl)
        simp only [endEdgeAllowed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at dst
        refine ⟨?_,?_,?_,mode.symm ▸ h.modeNonneg,mode.symm ▸ h.modeLe3,
          fun h2 => hscPres (h.mode2Req (mode ▸ h2)),fun h3 => ?_,?_,?_,?_,?_,?_⟩
        · intro h1; apply h13pres
          exact (frame ⟨.g,115⟩).elim (fun e => h.allLightsReq13 (e.symm.trans h1))
            (fun f => h.inAllLightsOk c cur (f.1.1.2 rfl))
        · intro h1; apply h13pres
          exact (frame ⟨.g,116⟩).elim (fun e => h.trueEndAchReq13 (e.symm.trans h1))
            (fun f => h.inScene6803Ok c cur (f.1.2 rfl))
        · intro h1
          rcases frame ⟨.g,45⟩ with e | f
          · have pair := h.trueEndFlagReq (e.symm.trans h1)
            exact ⟨h13pres pair.1,h43pres pair.2⟩
          · have post := f.2 rfl
            exact ⟨h13pres (h.inScene6803Ok c cur (Bool.and_eq_true_iff.mp post).1),
              h43pres (h.inPostClear6803Ok c cur post)⟩
        · have pair := h.mode3Req (mode.symm.trans h3)
          exact ⟨h45pres pair.1,h13pres pair.2⟩
        · rintro _ hc z; cases hc; exact h13pres (h.inAllLightsOk c cur (dst.1.1.1 z))
        · rintro _ hc z; cases hc; simp [dst.1.1.2] at z
        · rintro _ hc z; cases hc; exact h13pres (h.inScene6803Ok c cur (dst.1.2 z))
        · rintro _ hc z; cases hc; exact h43pres (h.inPostClear6803Ok c cur (dst.2 z))
        · intro x hx
          rcases stack x hx with old | pushed
          · obtain ⟨a,b,hs,hp⟩ := h.stackOk x old
            exact ⟨a,b,fun z => h13pres (hs z),fun z => h43pres (hp z)⟩
          simp only [endEdgeAllowed,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at pushed
          exact ⟨pushed.1.2,pushed.2,
            fun z => h13pres (h.inScene6803Ok c cur (pushed.1.1.1.2 z)),
            fun z => h43pres (h.inPostClear6803Ok c cur (pushed.1.1.2 z))⟩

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

/-! ## Light Orb achievement settlement

The balance settles before the achievements. Track the outstanding grant across
the caller's final local write and call, then through the two guards in 9079.
A saved return address must always be outside this interval. -/

private def earning (sc pc : Nat) : Bool :=
  isOrbScene sc && (orbGainBlocks.filter (·.scene == sc)).any fun b =>
    b.testPc + 2 ≤ pc && pc ≤ b.addPc + 2

private def handler (sc pc : Nat) : Bool := sc == 9079 && pc ≤ 8

private def settled (sc pc : Nat) : Bool := !handler sc pc && !earning sc pc

private def HasSource (r : Store) : Prop := ∃ f ∈ orbFlags, r.read ⟨.g,f⟩ = 1

private def Paid (r : Store) : Prop :=
  (r.read ⟨.g,114⟩ = 1 ↔ HasSource r) ∧ (r.read ⟨.g,0⟩ = 13 → r.read ⟨.g,115⟩ = 1)

private def GrantAt (r : Store) (sc pc : Nat) : Prop :=
  if handler sc pc then HasSource r ∧ (3 ≤ pc → r.read ⟨.g,114⟩ = 1)
  else if earning sc pc then HasSource r else Paid r

private def GrantInv (s : State) : Prop :=
  (match s.cursor with
   | none => Paid s.regs
   | some c => GrantAt s.regs c.scene c.pc) ∧
  ∀ c ∈ s.stack, settled c.scene c.pc = true

private theorem source_frame {r t : Store}
    (eq : ∀ f ∈ orbFlags, t.read ⟨.g,f⟩ = r.read ⟨.g,f⟩) : HasSource t ↔ HasSource r :=
  exists_congr fun f => and_congr_right fun mem => by rw [eq f mem]

private theorem source_write {r : Store} {k : Slot} {v : Int}
    (h : HasSource r) (ne : ∀ f ∈ orbFlags, (⟨.g,f⟩ : Slot) ≠ k) : HasSource (r.write k v) :=
  (source_frame (r := r) (t := r.write k v) fun f m => by simp [Store.read_write, ne f m]).2 h

private def grantOp : Nat → Op
  | 0 => .syscom false
  | 1 => .test (.bin .eq (.read ⟨.g,114⟩) (.lit 0)) 4
  | 2 => .set ⟨.g,114⟩ (.lit 1)
  | 3 => .set ⟨.g,123⟩ (.bin .add (.read ⟨.g,123⟩) (.lit 1))
  | 4 => .test (.bin .eq (.read ⟨.g,123⟩) (.lit 21)) 6
  | 5 => .set ⟨.g,102⟩ (.lit 1)
  | 6 => .test (.bin .eq (.read ⟨.g,0⟩) (.lit 13)) 12
  | 7 => .test (.bin .eq (.read ⟨.g,115⟩) (.lit 0)) 10
  | _ => .set ⟨.g,115⟩ (.lit 1)

private theorem grant_handler {p : Program} {s t : State} {pc : Nat} {a : Action}
    (ex : execute p s ⟨9079,pc⟩ (grantOp pc) a = some t) (le : pc ≤ 8)
    (bin : ∀ i ∈ [114,115], s.regs.read ⟨.g,i⟩ = 0 ∨ s.regs.read ⟨.g,i⟩ = 1)
    (src : HasSource s.regs) (first : 3 ≤ pc → s.regs.read ⟨.g,114⟩ = 1)
    (stk : ∀ c ∈ s.stack, settled c.scene c.pc = true) : GrantInv t := by
  rcases pc with _|_|_|_|_|_|_|_|_|pc <;> try omega
  all_goals cases a <;> simp [grantOp,execute,Expr.eval,truth] at ex
  all_goals subst t <;> try split
  all_goals refine ⟨?_,stk⟩ <;> simp [GrantAt,handler,show earning 9079 = fun _ => false from rfl,
    Paid,src,Store.read_write] at first ⊢
  all_goals try simp [first]
  all_goals try exact source_write src (by decide)
  all_goals have := bin 114 (by decide); have := bin 115 (by decide); omega

private def frameSlot (k : Slot) (_ : Option Expr) : Bool :=
  (!isOrbSlot k || k == ⟨.g,32⟩) && k != ⟨.g,114⟩ && k != ⟨.g,115⟩

private def pendingAt (sc pc : Nat) := !handler sc pc && earning sc pc

private def debit := Op.set ⟨.g,0⟩ (.bin .sub (.read ⟨.g,0⟩) (.lit 1))

private def grantOk (sc pc : Nat) (op : Op) : Bool :=
  if handler sc pc then op == grantOp pc
  else if earning sc pc then
    match op with
    | .set .. => pendingAt sc (pc+1)
    | .test _ dst => pendingAt sc (pc+1) && pendingAt sc dst && pc < dst
    | .call .. => op == .call 9079 0 && settled sc (pc+1)
    | _ => false
  else if pendingAt sc (pc+1) then
    match op with
    | .set ⟨.g,f⟩ e => orbFlags.contains f && e == .lit 1
    | _ => false
  else
    (if op == debit then settled sc (pc+1)
     else writes frameSlot op && edges sc pc settled settled op)

private def grantNar (sc b n : Nat) : Bool :=
  !(sc == 9079 && b ≤ 8) &&
    (!isOrbScene sc || !((orbGainBlocks.filter (·.scene == sc)).any fun g =>
      rangeOverlaps b (b+n) (g.testPc+2) (g.addPc+2)))

def checkSceneGrant (s : Scene) :=
  checkCodeAt 0 (fun pc i => grantOk s.id pc i.op) (grantNar s.id) s.stream

/-- Require the calls to exist as well as checking all fetched instructions.
A truncated caller cannot pass just because it has no outgoing step. -/
private def orbCalls (p : Program) : Bool :=
  orbGainBlocks.all (fun b => (p.fetch ⟨b.scene,b.addPc+2⟩).any (·.op == .call 9079 0)) &&
  orbSpendBlocks.all (fun b => (p.fetch ⟨b.scene,b.subPc+1⟩).any (·.op == .call 9079 14))

def checkGrants (p : Program) : Bool :=
  orbCalls p &&
  p.entries.all (fun e => settled e.scene 0) && p.sceneList.all checkSceneGrant

private theorem grantNar_sound (sc b n q : Nat) (ok : grantNar sc b n = true)
    (lo : b ≤ q) (hi : q < b+n) (_line serial : Nat) :
    grantOk sc q (.nar (some serial)) = true := by
  simp only [grantNar,List.any_filter,List.any_eq_true, Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,rangeOverlaps,decide_eq_true_eq] at ok

  have free (x : Nat) (l : b ≤ x) (u : x ≤ b+n) : settled sc x = true := by
    simp only [settled,handler,earning,List.any_filter,Bool.and_eq_true,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,List.any_eq_true,decide_eq_true_eq] at ok ⊢
    exact ⟨fun h => ok.1 ⟨h.1,Nat.le_trans l h.2⟩, fun ⟨active,g,m,s,a,d⟩ =>
      ok.2.resolve_left (fun off => off active) ⟨g,m,s,Nat.le_trans l d,Nat.le_trans a u⟩⟩
  have now := free q lo (by omega)
  have next := free (q+1) (by omega) hi
  simp only [settled,Bool.and_eq_true,Bool.not_eq_true'] at now next
  simp [grantOk,now.1,now.2,pendingAt,next.1,next.2,debit,writes,edges,settled]

private theorem paid_frame {r t : Store} (paid : Paid r)
    (eq : ∀ i, frameSlot ⟨.g,i⟩ none = false → t.read ⟨.g,i⟩ = r.read ⟨.g,i⟩) : Paid t := by
  have src : ∀ f ∈ orbFlags, frameSlot ⟨.g,f⟩ none = false := by decide
  simpa only [Paid,eq 114 (by decide),eq 115 (by decide),eq 0 (by decide),
    source_frame (r := r) (t := t) (fun f m => eq f (src f m))] using paid

private theorem at_settled {sc pc : Nat} {r : Store} (h : settled sc pc = true)
    (paid : Paid r) : GrantAt r sc pc := by
  simp only [settled,Bool.and_eq_true,Bool.not_eq_true'] at h
  simpa [GrantAt,h.1,h.2] using paid

private theorem grant_step {p : Program} {names : NameMode} {s t : State}
    (orbs : checkLightOrbs p = true) (mode : p.mode = ⟨.g,1007⟩)
    (ok : checkGrants p = true) (reach : Reachable p {names} s)
    (step : Step p s t) (inv : GrantInv s) : GrantInv t := by
  have mono : checkMonotone p = true := by
    simp only [checkLightOrbs,Bool.and_eq_true] at orbs
    exact orbs.1.1.1
  obtain ⟨here,stk⟩ := inv
  simp only [checkGrants,Bool.and_eq_true] at ok
  rcases splitStep step with ⟨e,m,cur,rfl⟩ | ⟨⟨sc,pc⟩,i,a,cur,hf,ex⟩ <;> rw [cur] at here
  · exact ⟨at_settled (Array.all_eq_true_iff_forall_mem.mp ok.1.2 e m)
      (paid_frame here fun j _ => Store.read_persistent s.regs j), by simp⟩
  have hop : grantOk sc pc i.op = true :=
    checkProgramAt_sound (opOk := fun x y ins => grantOk x y ins.op) (narOk := grantNar)
      ok.2 grantNar_sound hf
  change GrantAt s.regs sc pc at here
  unfold grantOk at hop
  unfold GrantAt at here
  split at hop <;> rename_i stage <;> simp only [stage,Bool.false_eq_true,if_true,if_false] at here
  · simp only [handler,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at stage
    obtain ⟨rfl,le⟩ := stage
    rw [eq_of_beq hop] at ex
    exact grant_handler ex le (fun j m => (checkMonotone_sound mono).2 names reach _
      ((show ∀ k ∈ [114,115], isMonotoneSlot ⟨.g,k⟩ = true by decide) j m)) here.1 here.2 stk
  split at hop <;> rename_i gain <;> simp only [gain,Bool.false_eq_true,if_true,if_false] at here
  · have src : HasSource t.regs := by
      obtain ⟨f,m,h⟩ := here
      exact ⟨f,m,(checkMonotone_sound mono).1 (.cons step (.refl _)) _
        (orbFlags_subset_monotone f m) h⟩
    have move (x : Nat) (h : pendingAt sc x = true)
        (dst : t.cursor = some ⟨sc,x⟩) (stack : t.stack = s.stack) : GrantInv t := by
      simp only [pendingAt,Bool.and_eq_true,Bool.not_eq_true'] at h
      simpa [GrantInv,dst,stack,GrantAt,h.1,h.2,src] using stk
    cases op : i.op <;> rw [op] at hop ex <;> try contradiction
    · exact move _ hop (by rw [assigned ex]) (by rw [assigned ex])
    · simp only [Bool.and_eq_true] at hop
      have result := tested ex
      split at result
      · exact move _ hop.1.1 (by rw [result]) (by rw [result])
      · exact move _ hop.1.2 (by rw [result]) (by rw [result])
    · simp only [Bool.and_eq_true,beq_iff_eq,Op.call.injEq] at hop
      obtain ⟨⟨rfl,rfl⟩,ret⟩ := hop
      cases a <;> simp [execute] at ex
      subst t
      exact ⟨⟨src,by simp⟩,List.forall_mem_cons.mpr ⟨ret,stk⟩⟩
  split at hop
  · rename_i start
    simp only [pendingAt,Bool.and_eq_true,Bool.not_eq_true'] at start
    split at hop <;> try contradiction
    rename_i f e op
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at hop
    rw [op,hop.2] at ex
    rw [assigned ex]
    refine ⟨?_,stk⟩
    simp only [GrantAt,start.1,start.2,Bool.false_eq_true,if_false,if_true]
    exact ⟨f,hop.1,by simp [Store.read_write,Expr.eval]⟩
  split at hop
  · rename_i sub
    rw [eq_of_beq sub] at ex
    rw [assigned ex]
    refine ⟨at_settled hop ⟨?_,?_⟩,stk⟩
    · have nz : ∀ f ∈ orbFlags, f ≠ 0 := by decide
      rw [source_frame (r := s.regs) (fun f m => by simp [Store.read_write,nz f m])]
      simpa [Store.read_write] using here.1
    · have := (lightOrbs_bounds_gen orbs reach).2.1
      simp [Store.read_write,Expr.eval]
      omega
  simp only [Bool.and_eq_true] at hop
  cases transfer ex hop.1 hop.2
  · refine ⟨paid_frame here ?_, by simp [title]⟩
    intro j hj
    have ne : (⟨.g,j⟩ : Slot) ≠ p.mode := by
      rw [mode]
      rintro eq
      cases eq
      contradiction
    simp [title,titleUpdate_read_ne ne,Store.read_persistent]
  · rename_i d rest stack
    rw [stack,List.forall_mem_cons] at stk
    exact ⟨at_settled stk.1 here,stk.2⟩
  · rename_i d stack r sys dst push change
    refine ⟨at_settled dst (paid_frame here ?_),fun x m =>
      (push x m).elim (stk x) id⟩
    intro j hj
    rcases change with rfl | ⟨k,v,e,hw,_,rfl⟩
    · rfl
    have ne : (⟨.g,j⟩ : Slot) ≠ k := by
      rintro rfl
      exact Bool.noConfusion (hj.symm.trans hw)
    simp [Store.read_write,ne]

private theorem grants_paid {p : Program} {names : NameMode} {s : State}
    (orbs : checkLightOrbs p = true) (mode : p.mode = ⟨.g,1007⟩)
    (ok : checkGrants p = true) (reach : Reachable p {names} s)
    (title : s.cursor = none) : Paid s.regs := by
  have inv : GrantInv s := reachableIndFrom reach
    (by simp [GrantInv,Paid,HasSource,Store.read]) (fun hr => grant_step orbs mode ok hr)
  simpa only [title] using inv.1

/-! ## Joint certification of the generated program -/

private theorem checkRegion_eq (active : Nat → Bool) (ok : Nat → Nat → Op → Bool)
    (nar : Nat → Nat → Nat → Bool) (other : Op → Bool) (sc : Scene) :
    checkCodeAt 0 (fun pc i => if active sc.id then ok sc.id pc i.op else other i.op)
      (fun b n => if active sc.id then nar sc.id b n else true) sc.stream =
      checkRegion active ok nar other sc := by
  cases h : active sc.id <;> simp [checkRegion, h, checkCodeAt_const]

-- Use primitive recursion in the kernel certificate to avoid building
-- course-of-values recursion tables for every branch and leaf.
private noncomputable def certify (op : Nat → Instr → Bool) (nar : Nat → Nat → Bool) :
    Code → Nat → Bool :=
  Code.rec (motive := fun _ => Nat → Bool)
    (fun rows => List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun i _ rest pc => op pc i && rest (Nat.succ pc)) rows.toList)
    (fun n _ _ pc => nar pc n)
    (fun k _ _ l r pc => l pc && r (Nat.add pc k))

private theorem certify_eq (op : Nat → Instr → Bool) (nar : Nat → Nat → Bool)
    (code : Code) (pc : Nat) : certify op nar code pc = checkCodeAt pc op nar code := by
  induction code generalizing pc with
  | narration => rfl
  | branch k l r ihl ihr =>
    change (certify op nar l pc && certify op nar r (pc+k)) = _
    rw [ihl,ihr,checkCodeAt]
  | flat rows =>
    change List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun i _ rest j => op j i && rest (Nat.succ j)) rows.toList pc = scan op pc rows.toList
    generalize rows.toList = xs
    induction xs generalizing pc with
    | nil => rfl
    | cons i is ih => exact congrArg (op pc i && ·) (ih (pc+1))

/-- Check all five policies in one traversal. Each region keeps its own
activation predicate, including for packed narration. -/
private noncomputable def joint (s : Scene) : Bool :=
  certify (fun pc i => opMonotone i.op &&
    (if isAchScene s.id then achOpOk s.id pc i.op else achOpNonAch i.op) &&
    (if isOrbScene s.id then orbOpOk s.id pc i.op else orbOpNonOrb i.op) &&
    (if isEndScene s.id then endOpOk s.id pc i.op else endOpNonEnd i.op) && grantOk s.id pc i.op)
    (fun b n => true &&
      (if isAchScene s.id then achNarOk s.id b n else true) &&
      (if isOrbScene s.id then orbNarOk s.id b n else true) &&
      (if isEndScene s.id then endNarOk s.id b n else true) && grantNar s.id b n) s.stream 0

private theorem joint_eq (s : Scene) :
    joint s = (s.stream.checkExplicit (fun i => opMonotone i.op) &&
      checkSceneAch s && checkSceneOrb s && checkSceneEnd s && checkSceneGrant s) := by
  simp only [joint, certify_eq, checkCodeAt_and, checkCodeAt_const, checkRegion_eq, checkSceneAch,
    checkSceneOrb, checkSceneEnd, checkSceneGrant]

private theorem joint_at {sc : Scene} (h : joint sc = true) :
    sc.stream.checkExplicit (fun i => opMonotone i.op) = true ∧
    checkSceneAch sc = true ∧ checkSceneOrb sc = true ∧ checkSceneEnd sc = true ∧
    checkSceneGrant sc = true := by
  simpa only [joint_eq, Bool.and_eq_true, and_assoc] using h

private theorem jointChunk0 :
    (Generated.program.sceneList.take 53).all joint = true := by
  decide +kernel

private theorem jointChunk1 :
    ((Generated.program.sceneList.drop 53).take 53).all joint = true := by
  decide +kernel

private theorem jointChunk2 :
    ((Generated.program.sceneList.drop 106).take 53).all joint = true := by
  decide +kernel

private theorem jointChunk3 :
    (Generated.program.sceneList.drop 159).all joint = true := by
  decide +kernel

private theorem generated_joint : Generated.program.sceneList.all joint = true := by
  refine list_all_split 53 jointChunk0 (list_all_split 53 jointChunk1 ?_)
  rw [List.drop_drop]
  refine list_all_split 53 jointChunk2 ?_
  rw [List.drop_drop]
  exact jointChunk3

theorem generated_checkMonotone : checkMonotone Generated.program = true := by
  unfold checkMonotone Program.checkExplicit
  have hmode : (!isMonotoneSlot Generated.program.mode) = true := by decide
  rw [hmode, Bool.true_and]
  exact List.all_eq_true.mpr fun sc hs =>
    (joint_at (List.all_eq_true.mp generated_joint sc hs)).1

theorem generated_checkAchievements : checkAchievements Generated.program = true := by
  unfold checkAchievements
  have h1 : checkMonotone Generated.program = true := generated_checkMonotone
  have h2 : (!isAchSlot Generated.program.mode) = true := by decide
  have h3 : Generated.program.entries.all (fun e => !isAchInteriorFast e.scene 0) = true := by decide
  rw [h1, h2, h3]
  simp only [Bool.true_and]
  exact List.all_eq_true.mpr fun sc hs =>
    (joint_at (List.all_eq_true.mp generated_joint sc hs)).2.1

theorem generated_checkLightOrbs : checkLightOrbs Generated.program = true := by
  unfold checkLightOrbs
  have h1 : checkMonotone Generated.program = true := generated_checkMonotone
  have h2 : (!isOrbSlot Generated.program.mode) = true := by decide
  have h3 : Generated.program.entries.all (fun e => !isOrbAnyGuarded e.scene 0) = true := by decide
  rw [h1, h2, h3]
  simp only [Bool.true_and]
  exact List.all_eq_true.mpr fun sc hs =>
    (joint_at (List.all_eq_true.mp generated_joint sc hs)).2.2.1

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
  exact List.all_eq_true.mpr fun sc hs =>
    (joint_at (List.all_eq_true.mp generated_joint sc hs)).2.2.2.1

theorem generated_checkGrants : checkGrants Generated.program = true := by
  simp only [checkGrants,Bool.and_eq_true]
  refine ⟨⟨?_,by decide⟩,List.all_eq_true.mpr fun sc hs =>
    (joint_at (List.all_eq_true.mp generated_joint sc hs)).2.2.2.2⟩
  decide +kernel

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

theorem lightOrbs_bounds {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    0 ≤ s.regs.read ⟨.g, 0⟩ ∧ s.regs.read ⟨.g, 0⟩ ≤ 13 ∧
    (s.regs.read ⟨.g, 32⟩ = 1 → s.regs.read ⟨.g, 2⟩ = 1) ∧
    (s.regs.read ⟨.g, 33⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1) ∧
    (s.regs.read ⟨.g, 10⟩ = 1 → s.regs.read ⟨.g, 32⟩ = 1) ∧
    (s.regs.read ⟨.g, 0⟩ = 13 → s.regs.read ⟨.g, 32⟩ = 1 ∧ orbPending s.cursor = 0) :=
  lightOrbs_bounds_gen generated_checkLightOrbs reach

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

/-- Permanence of 13 Light Orbs: once a player holds all 13 Light Orbs (`G[0] = 13`),
every future reachable state (across all routes, interrupts, and re-entries) still
holds all 13 Light Orbs. -/
theorem thirteen_orbs_permanent {names : NameMode} {s t : State}
    (reachS : Reachable Generated.program {names} s)
    (reachST : Reachable Generated.program s t)
    (h13 : s.regs.read ⟨.g, 0⟩ = 13) :
    t.regs.read ⟨.g, 0⟩ = 13 :=
  thirteen_orbs_permanent_gen generated_checkLightOrbs reachS reachST h13

/-- Universal All-Lights prerequisite: earning the `ACH_ALL_LIGHTS` achievement (`G[115] = 1`)
requires holding all 13 Light Orbs (`G[0] = 13`) in EVERY reachable state. -/
theorem allLights_requires_13_orbs {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) :
    s.regs.read ⟨.g, 115⟩ = 1 → s.regs.read ⟨.g, 0⟩ = 13 :=
  (checkEndings_sound generated_checkEndings names reach).allLightsReq13

/-- At every reachable title, including legal interruptions, the first Light Orb
achievement records acquisition even if the only orb has since been spent. -/
theorem firstLight_iff_any_source {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) (atTitle : s.cursor = none) :
    s.regs.read ⟨.g,114⟩ = 1 ↔ ∃ f ∈ orbFlags, s.regs.read ⟨.g,f⟩ = 1 :=
  (grants_paid generated_checkLightOrbs rfl generated_checkGrants reach atTitle).1

/-- The converse needs settlement: the increment precedes the G[115] write. -/
theorem allLights_iff_13_orbs {names : NameMode} {s : State}
    (reach : Reachable Generated.program {names} s) (atTitle : s.cursor = none) :
    s.regs.read ⟨.g,115⟩ = 1 ↔ s.regs.read ⟨.g,0⟩ = 13 :=
  ⟨allLights_requires_13_orbs reach,
   (grants_paid generated_checkLightOrbs rfl generated_checkGrants reach atTitle).2⟩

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
