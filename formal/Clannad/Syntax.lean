import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Basic

namespace Clannad

inductive Reg where
  | f | g | a | address
  deriving DecidableEq, Repr, Inhabited, Hashable

structure Slot where
  bank : Reg
  index : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

inductive Bin where
  | add | sub | mul | eq | ne | lt | le | gt | ge | and | or
  deriving Repr, Inhabited, DecidableEq, Hashable

inductive Expr where
  | lit (n : Int)
  | read (slot : Slot)
  | bin (op : Bin) (lhs rhs : Expr)
  deriving Repr, Inhabited, DecidableEq, Hashable

inductive Cue where
  | credits | movie | epilogue | creditArt (asset : Nat) | background (asset : Nat)
  /-- A centered text object keyed by its message serial. -/
  | centered (serial : Nat)
  deriving Repr, Inhabited, DecidableEq

structure Choice where
  line : Nat
  serial : Option Nat
  deriving Repr, Inhabited, DecidableEq

inductive Op where
  | set (dst : Slot) (value : Expr)
  | test (cond : Expr) (onFalse : Nat)
  | go (pc : Nat)
  | jump (scene pc : Nat)
  | call (scene pc : Nat)
  | ret | returnmenu
  | nar (serial : Option Nat)
  | menu (dst : Slot) (choices : Array Choice)
  | syscom (enabled : Bool)
  | event (cue : Cue)
  | dialog (dst : Slot)
  | nameCheck (dst : Slot) (predicateId : Nat) (defaultValue : Bool)
  deriving Repr, Inhabited, DecidableEq

def Op.destination : Op → Option Slot
  | .set r _ | .menu r _ | .dialog r | .nameCheck r .. => some r
  | _ => none

structure Instr where
  line : Nat
  op : Op
  deriving Repr, Inhabited, DecidableEq

structure SceneEntry where
  number : Nat
  line : Nat
  pc : Nat
  deriving Inhabited, Repr, DecidableEq

/-- Indexed scene code. Consecutive numbered narration is packed into 32-bit
source-line and serial lanes. Branch offsets are relative to their subtree. -/
inductive Code where
  | flat (rows : Array Instr)
  | narration (count lines serials : Nat)
  | branch (split : Nat) (left right : Code)
  deriving Inhabited, DecidableEq

def Code.fetch : Code → Nat → Option Instr
  | .flat rows, pc => rows[pc]?
  | .narration count lines serials, pc =>
    if pc < count then
      some ⟨(lines >>> (32*pc)) % 2^32, .nar (some ((serials >>> (32*pc)) % 2^32))⟩
    else none
  | .branch split l r, pc => if pc < split then l.fetch pc else r.fetch (pc-split)

def Code.narrations : Code → Nat → Nat
  | .flat _, _ => 0
  | .narration n .., pc => n-pc
  | .branch k l r, pc => if pc < k then min (k-pc) (l.narrations pc) else r.narrations (pc-k)

def Code.extent : Code → Nat
  | .flat rows => rows.size
  | .narration count _ _ => count
  | .branch split _ r => split + r.extent

def Code.isDense : Code → Bool
  | .flat _ => true
  | .narration _ _ _ => true
  | .branch split l r => l.isDense && l.extent == split && r.isDense

private def Code.pushNarration (lines serials count : Nat) (acc : Array Instr) : Array Instr :=
  let rec go (i : Nat) (a : Array Instr) : Array Instr :=
    if i < count then
      go (i + 1) (a.push ⟨(lines >>> (32 * i)) % 2 ^ 32, .nar (some ((serials >>> (32 * i)) % 2 ^ 32))⟩)
    else a
  termination_by count - i
  go 0 acc

private theorem Code.pushNarration_go_size (lines serials count i : Nat) (a : Array Instr) (hi : i ≤ count) :
    (Code.pushNarration.go lines serials count i a).size = a.size + (count - i) := by
  unfold Code.pushNarration.go
  split
  · rename_i hlt
    rw [Code.pushNarration_go_size lines serials count (i + 1) _ (by omega), Array.size_push]
    omega
  · omega
termination_by count - i

private theorem Code.pushNarration_go_getElem? (lines serials count i : Nat) (a : Array Instr)
    (hi : i ≤ count) (k : Nat) :
    (Code.pushNarration.go lines serials count i a)[k]? =
      if k < a.size then a[k]?
      else if k - a.size < count - i then
        let idx := i + (k - a.size)
        some ⟨(lines >>> (32 * idx)) % 2 ^ 32, .nar (some ((serials >>> (32 * idx)) % 2 ^ 32))⟩
      else none := by
  unfold Code.pushNarration.go
  split
  · rename_i hlt
    rw [Code.pushNarration_go_getElem? lines serials count (i + 1) _ (by omega) k, Array.size_push]
    by_cases hk : k < a.size
    · have hk1 : k < a.size + 1 := by omega
      have hne : k ≠ a.size := by omega
      simp only [hk, hk1, ↓reduceIte, Array.getElem?_push, hne]
    · by_cases hkeq : k = a.size
      · subst hkeq
        have hk1 : a.size < a.size + 1 := by omega
        have hzero : 0 < count - i := by omega
        simp only [hk, hk1, hzero, ↓reduceIte, Array.getElem?_push, Nat.lt_irrefl,
          Nat.sub_self, Nat.add_zero]
      · have hk1 : ¬ (k < a.size + 1) := by omega
        have hsub : k - (a.size + 1) < count - (i + 1) ↔ k - a.size < count - i := by omega
        have hidx : i + 1 + (k - (a.size + 1)) = i + (k - a.size) := by omega
        simp only [hk, hk1, ↓reduceIte, hsub, hidx]
  · have hge : count - i = 0 := by omega
    by_cases hk : k < a.size
    · simp only [hk, ↓reduceIte]
    · simp only [hk, hge, Nat.not_lt_zero, ↓reduceIte]
      exact Array.getElem?_eq_none (by omega)
termination_by count - i

def Code.collectFlat (acc : Array Instr) : Code → Array Instr
  | .flat rows => acc ++ rows
  | .narration count lines serials => Code.pushNarration lines serials count acc
  | .branch _ l r => r.collectFlat (l.collectFlat acc)

private theorem Code.collectFlat_size (code : Code) (hd : code.isDense = true) (acc : Array Instr) :
    (code.collectFlat acc).size = acc.size + code.extent := by
  induction code generalizing acc with
  | flat rows => simp [Code.collectFlat, Code.extent, Array.size_append]
  | narration count lines serials =>
    simpa [Code.collectFlat, Code.pushNarration, Code.extent] using
      Code.pushNarration_go_size lines serials count 0 acc (Nat.zero_le _)
  | branch split l r il ir =>
    simp only [Code.isDense, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨hl, hsp⟩, hr⟩ := hd
    simp only [Code.collectFlat, Code.extent]
    rw [ir hr, il hl, hsp, Nat.add_assoc]

private theorem Code.collectFlat_getElem? (code : Code) (hd : code.isDense = true)
    (acc : Array Instr) (k : Nat) :
    (code.collectFlat acc)[k]? =
      if k < acc.size then acc[k]? else code.fetch (k - acc.size) := by
  induction code generalizing acc k with
  | flat rows =>
    simp only [Code.collectFlat, Code.fetch, Array.getElem?_append]
  | narration count lines serials =>
    have h := Code.pushNarration_go_getElem? lines serials count 0 acc (Nat.zero_le _) k
    simpa [Code.collectFlat, Code.pushNarration, Code.fetch] using h
  | branch split l r il ir =>
    simp only [Code.isDense, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨hl, hsp⟩, hr⟩ := hd
    simp only [Code.collectFlat]
    rw [ir hr, Code.collectFlat_size l hl acc, hsp]
    by_cases hk : k < acc.size
    · have hk2 : k < acc.size + split := by omega
      rw [if_pos hk2, il hl, if_pos hk, if_pos hk]
    · rw [if_neg hk]
      simp only [Code.fetch]
      by_cases hlt : k - acc.size < split
      · have hk2 : k < acc.size + split := by omega
        rw [if_pos hk2, if_pos hlt, il hl, if_neg hk]
      · have hk2 : ¬ (k < acc.size + split) := by omega
        rw [if_neg hk2, if_neg hlt]
        congr 1
        omega

theorem Code.collectFlat_fetch_eq (code : Code) (hd : code.isDense = true) (pc : Nat) :
    (code.collectFlat #[])[pc]? = code.fetch pc := by
  rw [Code.collectFlat_getElem? code hd #[] pc]
  simp

private def Code.pushNarCounts (count : Nat) (acc : Array Nat) : Array Nat :=
  let rec go (i : Nat) (a : Array Nat) : Array Nat :=
    if i < count then go (i + 1) (a.push (count - i)) else a
  termination_by count - i
  go 0 acc

private theorem Code.pushNarCounts_go_size (count i : Nat) (a : Array Nat) (hi : i ≤ count) :
    (Code.pushNarCounts.go count i a).size = a.size + (count - i) := by
  unfold Code.pushNarCounts.go
  split
  · rw [Code.pushNarCounts_go_size count (i + 1) _ (by omega), Array.size_push]
    omega
  · omega
termination_by count - i

private theorem Code.pushNarCounts_go_getElem? (count i : Nat) (a : Array Nat) (hi : i ≤ count) (k : Nat) :
    (Code.pushNarCounts.go count i a)[k]? =
      if k < a.size then a[k]?
      else if k - a.size < count - i then some (count - (i + (k - a.size)))
      else none := by
  unfold Code.pushNarCounts.go
  split
  · rw [Code.pushNarCounts_go_getElem? count (i + 1) _ (by omega) k, Array.size_push]
    by_cases hk : k < a.size
    · have hk1 : k < a.size + 1 := by omega
      have hne : k ≠ a.size := by omega
      simp only [hk, hk1, ↓reduceIte, Array.getElem?_push, hne]
    · by_cases hkeq : k = a.size
      · subst hkeq
        have hk1 : a.size < a.size + 1 := by omega
        have hzero : 0 < count - i := by omega
        simp only [hk, hk1, hzero, ↓reduceIte, Array.getElem?_push, Nat.lt_irrefl,
          Nat.sub_self, Nat.add_zero]
      · have hk1 : ¬ (k < a.size + 1) := by omega
        have hsub : k - (a.size + 1) < count - (i + 1) ↔ k - a.size < count - i := by omega
        have hidx : i + 1 + (k - (a.size + 1)) = i + (k - a.size) := by omega
        simp only [hk, hk1, ↓reduceIte, hsub, hidx]
  · have hge : count - i = 0 := by omega
    by_cases hk : k < a.size
    · simp only [hk, ↓reduceIte]
    · simp only [hk, hge, Nat.not_lt_zero, ↓reduceIte]
      exact Array.getElem?_eq_none (by omega)
termination_by count - i

def Code.collectNarrations (acc : Array Nat) : Code → Array Nat
  | .flat rows => acc ++ Array.mkArray rows.size 0
  | .narration count _ _ => Code.pushNarCounts count acc
  | .branch _ l r => r.collectNarrations (l.collectNarrations acc)

private theorem Code.narrations_le_extent (code : Code) (pc : Nat) :
    code.narrations pc ≤ code.extent - pc := by
  induction code generalizing pc with
  | flat _ => simp [Code.narrations]
  | narration count _ _ => simp [Code.narrations, Code.extent]
  | branch split l r il ir =>
    simp only [Code.narrations, Code.extent]
    split
    · omega
    · have := ir (pc - split); omega

private theorem Code.collectNarrations_size (code : Code) (hd : code.isDense = true) (acc : Array Nat) :
    (code.collectNarrations acc).size = acc.size + code.extent := by
  induction code generalizing acc with
  | flat rows => simp [Code.collectNarrations, Code.extent, Array.size_append, Array.size_mkArray]
  | narration count _ _ =>
    simpa [Code.collectNarrations, Code.pushNarCounts, Code.extent] using
      Code.pushNarCounts_go_size count 0 acc (Nat.zero_le _)
  | branch split l r il ir =>
    simp only [Code.isDense, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨hl, hsp⟩, hr⟩ := hd
    simp only [Code.collectNarrations, Code.extent]
    rw [ir hr, il hl, hsp, Nat.add_assoc]

private theorem Code.collectNarrations_getElem? (code : Code) (hd : code.isDense = true)
    (acc : Array Nat) (k : Nat) :
    ((code.collectNarrations acc)[k]?).getD 0 =
      if k < acc.size then (acc[k]?).getD 0 else code.narrations (k - acc.size) := by
  induction code generalizing acc k with
  | flat rows =>
    simp only [Code.collectNarrations, Code.narrations, Array.getElem?_append]
    split
    · rfl
    · by_cases hlt : k - acc.size < rows.size
      · simp [Array.getElem?_mkArray, hlt]
      · simp [Array.getElem?_mkArray, hlt]
  | narration count _ _ =>
    have h := Code.pushNarCounts_go_getElem? count 0 acc (Nat.zero_le _) k
    simp only [Code.collectNarrations, Code.pushNarCounts, h, Code.narrations]
    split
    · rfl
    · split
      · simp
      · simp only [Option.getD_none]; omega
  | branch split l r il ir =>
    simp only [Code.isDense, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨hl, hsp⟩, hr⟩ := hd
    simp only [Code.collectNarrations]
    rw [ir hr, Code.collectNarrations_size l hl acc, hsp]
    by_cases hk : k < acc.size
    · have hk2 : k < acc.size + split := by omega
      rw [if_pos hk2, il hl, if_pos hk, if_pos hk]
    · rw [if_neg hk]
      simp only [Code.narrations]
      by_cases hlt : k - acc.size < split
      · have hk2 : k < acc.size + split := by omega
        rw [if_pos hk2, if_pos hlt, il hl, if_neg hk]
        have hle := Code.narrations_le_extent l (k - acc.size)
        omega
      · have hk2 : ¬ (k < acc.size + split) := by omega
        rw [if_neg hk2, if_neg hlt]
        congr 1
        omega

theorem Code.collectNarrations_eq (code : Code) (hd : code.isDense = true) (pc : Nat) :
    ((code.collectNarrations #[])[pc]?).getD 0 = code.narrations pc := by
  rw [Code.collectNarrations_getElem? code hd #[] pc]
  simp

def Code.collect (acc : Array Instr) : Code → Array Instr
  | .flat rows => acc ++ rows
  | block@(.narration count ..) => (Array.range count).foldl (fun a i => a.push (block.fetch i).get!) acc
  | .branch _ l r => r.collect (l.collect acc)

structure Scene where
  id : Nat
  entries : Array SceneEntry
  stream : Code
  deriving Inhabited, DecidableEq

def Scene.code (s : Scene) := s.stream.collect #[]

/-- Pre-indexed flat representation of a scene's code and narration run lengths. -/
structure FlatScene where
  scene : Scene
  code : Array Instr
  narrations : Array Nat
  dense : Bool
  fetch_eq : ∀ pc, (if dense then code[pc]? else scene.stream.fetch pc) = scene.stream.fetch pc
  narrations_eq : ∀ pc, (if dense then (narrations[pc]?).getD 0 else scene.stream.narrations pc) = scene.stream.narrations pc

def FlatScene.ofScene (sc : Scene) : FlatScene :=
  if h : sc.stream.isDense = true then
    { scene := sc
      code := sc.stream.collectFlat #[]
      narrations := sc.stream.collectNarrations #[]
      dense := true
      fetch_eq := fun pc => by simpa using Code.collectFlat_fetch_eq sc.stream h pc
      narrations_eq := fun pc => by simpa using Code.collectNarrations_eq sc.stream h pc }
  else
    { scene := sc
      code := #[]
      narrations := #[]
      dense := false
      fetch_eq := fun _ => rfl
      narrations_eq := fun _ => rfl }

@[inline] def FlatScene.fetch (fs : FlatScene) (pc : Nat) : Option Instr :=
  if fs.dense then fs.code[pc]? else fs.scene.stream.fetch pc

@[inline] def FlatScene.narrationAt (fs : FlatScene) (pc : Nat) : Nat :=
  if fs.dense then (fs.narrations[pc]?).getD 0 else fs.scene.stream.narrations pc

@[inline] def slotCode (r : Slot) : Nat :=
  4 * r.index + match r.bank with | .f => 0 | .g => 1 | .a => 2 | .address => 3

theorem slotCode_inj {a b : Slot} (h : slotCode a = slotCode b) : a = b := by
  obtain ⟨ba, ia⟩ := a
  obtain ⟨bb, ib⟩ := b
  cases ba <;> cases bb <;> simp only [slotCode] at h <;> congr <;> omega

/-- 6-word (384-bit) value-type register bitset with a `Nat` fallback for synthetic
programs with more than 384 slots. In CLANNAD (347 active slots), `extra` stays 0. -/
structure RegMask where
  w0 : UInt64 := 0
  w1 : UInt64 := 0
  w2 : UInt64 := 0
  w3 : UInt64 := 0
  w4 : UInt64 := 0
  w5 : UInt64 := 0
  extra : Nat := 0
  deriving BEq, Inhabited, Repr

instance : Hashable RegMask where
  hash m :=
    mixHash m.w0 <| mixHash m.w1 <| mixHash m.w2 <|
      mixHash m.w3 <| mixHash m.w4 <| mixHash m.w5 <|
        if m.extra == 0 then 0 else hash m.extra

@[inline] private def u64TestBit (w : UInt64) (k : Nat) : Bool :=
  ((w >>> k.toUInt64) &&& 1) != 0

@[inline] private def u64SetBit (w : UInt64) (k : Nat) : UInt64 :=
  w ||| ((1 : UInt64) <<< k.toUInt64)

@[inline] private def u64ClearBit (w : UInt64) (k : Nat) : UInt64 :=
  w &&& (~~~((1 : UInt64) <<< k.toUInt64))

private theorem u64TestBit_eq (w : UInt64) (k : Nat) (hk : k < 64) :
    u64TestBit w k = w.toBitVec.getLsbD k := by
  unfold u64TestBit
  have hkMod : k.toUInt64.toNat % 64 = k := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat]
    have hlt : k < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hk]
  have hsr : (w >>> k.toUInt64).toNat = w.toNat >>> k := by
    rw [UInt64.toNat_shiftRight, hkMod]
  have hand : ((w >>> k.toUInt64) &&& 1).toNat = (w.toNat >>> k) &&& 1 := by
    rw [UInt64.toNat_and, hsr]
    rfl
  have h1 : (((w >>> k.toUInt64) &&& 1) != 0) = (((w >>> k.toUInt64) &&& 1).toNat != 0) := by
    cases h : ((w >>> k.toUInt64) &&& 1 == 0)
    · have hne : ((w >>> k.toUInt64) &&& 1) ≠ 0 := fun heq => by simp [heq] at h
      have hneNat : ((w >>> k.toUInt64) &&& 1).toNat ≠ 0 := fun hz =>
        hne (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa using hz)))
      simp only [bne, h, Bool.not_false, beq_eq_false_iff_ne.mpr hneNat]
    · have heq : ((w >>> k.toUInt64) &&& 1) = 0 := eq_of_beq h
      simp [bne, heq]
  rw [h1, hand, Nat.and_comm]
  rfl

private theorem u64_one_shl_getLsbD (i j : Nat) (hi : i < 64) (hj : j < 64) :
    (((1 : UInt64) <<< i.toUInt64).toBitVec).getLsbD j = (i == j) := by
  have hkMod : i.toUInt64.toNat % 64 = i := by
    simp only [Nat.toUInt64, UInt64.toNat_ofNat]
    have hlt : i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hi]
  have hbv : ((1 : UInt64) <<< i.toUInt64).toBitVec = (1#64) <<< i := by
    apply BitVec.eq_of_toNat_eq
    change ((1 : UInt64) <<< i.toUInt64).toNat = ((1#64) <<< i).toNat
    rw [UInt64.toNat_shiftLeft, hkMod]
    simp [BitVec.toNat_shiftLeft]
  rw [hbv, BitVec.getLsbD_shiftLeft]
  simp only [hj, decide_true, Bool.true_and]
  by_cases hji : j < i
  · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp [hji, hne]
  · simp only [hji, Bool.not_false, Bool.true_and, BitVec.getLsbD_one]
    cases h : (i == j)
    · have : j - i ≠ 0 := by
        have hne : i ≠ j := fun e => by simp [e] at h
        omega
      simp [this]
    · have : i = j := eq_of_beq h
      subst this
      simp

private theorem u64TestBit_zero (k : Nat) (hk : k < 64) :
    u64TestBit 0 k = false := by
  rw [u64TestBit_eq 0 k hk]
  exact BitVec.getLsbD_zero

private theorem u64TestBit_setBit (w : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    u64TestBit (u64SetBit w i) j = (i == j || u64TestBit w j) := by
  rw [u64TestBit_eq _ j hj, u64TestBit_eq w j hj]
  unfold u64SetBit
  have hor : (w ||| ((1 : UInt64) <<< i.toUInt64)).toBitVec =
      w.toBitVec ||| ((1 : UInt64) <<< i.toUInt64).toBitVec := rfl
  rw [hor, BitVec.getLsbD_or, u64_one_shl_getLsbD i j hi hj, Bool.or_comm]

private theorem u64TestBit_clearBit (w : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    u64TestBit (u64ClearBit w i) j = (i != j && u64TestBit w j) := by
  rw [u64TestBit_eq _ j hj, u64TestBit_eq w j hj]
  unfold u64ClearBit
  have hand : (w &&& (~~~((1 : UInt64) <<< i.toUInt64))).toBitVec =
      w.toBitVec &&& ~~~(((1 : UInt64) <<< i.toUInt64).toBitVec) := rfl
  rw [hand, BitVec.getLsbD_and, BitVec.getLsbD_not, u64_one_shl_getLsbD i j hi hj]
  simp only [hj, decide_true, Bool.true_and, bne, Bool.and_comm]

private theorem u64TestBit_and (a b : UInt64) (j : Nat) (hj : j < 64) :
    u64TestBit (a &&& b) j = (u64TestBit a j && u64TestBit b j) := by
  rw [u64TestBit_eq _ j hj, u64TestBit_eq a j hj, u64TestBit_eq b j hj]
  have hand : (a &&& b).toBitVec = a.toBitVec &&& b.toBitVec := rfl
  rw [hand, BitVec.getLsbD_and]

namespace RegMask

@[inline] def empty : RegMask := {}

@[inline] def isZero (m : RegMask) : Bool :=
  (m.w0 ||| m.w1 ||| m.w2 ||| m.w3 ||| m.w4 ||| m.w5) == 0 && m.extra == 0

@[inline] def testBit (m : RegMask) (i : Nat) : Bool :=
  if i < 64 then u64TestBit m.w0 i
  else if i < 128 then u64TestBit m.w1 (i - 64)
  else if i < 192 then u64TestBit m.w2 (i - 128)
  else if i < 256 then u64TestBit m.w3 (i - 192)
  else if i < 320 then u64TestBit m.w4 (i - 256)
  else if i < 384 then u64TestBit m.w5 (i - 320)
  else m.extra != 0 && m.extra.testBit (i - 384)

@[inline] def setBit (m : RegMask) (i : Nat) : RegMask :=
  if i < 64 then { m with w0 := u64SetBit m.w0 i }
  else if i < 128 then { m with w1 := u64SetBit m.w1 (i - 64) }
  else if i < 192 then { m with w2 := u64SetBit m.w2 (i - 128) }
  else if i < 256 then { m with w3 := u64SetBit m.w3 (i - 192) }
  else if i < 320 then { m with w4 := u64SetBit m.w4 (i - 256) }
  else if i < 384 then { m with w5 := u64SetBit m.w5 (i - 320) }
  else { m with extra := m.extra ||| (1 <<< (i - 384)) }

@[inline] def clearBit (m : RegMask) (i : Nat) : RegMask :=
  if i < 64 then { m with w0 := u64ClearBit m.w0 i }
  else if i < 128 then { m with w1 := u64ClearBit m.w1 (i - 64) }
  else if i < 192 then { m with w2 := u64ClearBit m.w2 (i - 128) }
  else if i < 256 then { m with w3 := u64ClearBit m.w3 (i - 192) }
  else if i < 320 then { m with w4 := u64ClearBit m.w4 (i - 256) }
  else if i < 384 then { m with w5 := u64ClearBit m.w5 (i - 320) }
  else if m.extra == 0 then m
  else
    let bit := (1 : Nat) <<< (i - 384)
    if m.extra.testBit (i - 384) then { m with extra := m.extra ^^^ bit } else m

@[inline] def singleton (i : Nat) : RegMask := empty.setBit i

@[inline] def or (a b : RegMask) : RegMask :=
  { w0 := a.w0 ||| b.w0
    w1 := a.w1 ||| b.w1
    w2 := a.w2 ||| b.w2
    w3 := a.w3 ||| b.w3
    w4 := a.w4 ||| b.w4
    w5 := a.w5 ||| b.w5
    extra := if a.extra == 0 && b.extra == 0 then 0 else a.extra ||| b.extra }

@[inline] def and (a b : RegMask) : RegMask :=
  { w0 := a.w0 &&& b.w0
    w1 := a.w1 &&& b.w1
    w2 := a.w2 &&& b.w2
    w3 := a.w3 &&& b.w3
    w4 := a.w4 &&& b.w4
    w5 := a.w5 &&& b.w5
    extra := if a.extra == 0 || b.extra == 0 then 0 else a.extra &&& b.extra }

@[inline] def xor (a b : RegMask) : RegMask :=
  { w0 := a.w0 ^^^ b.w0
    w1 := a.w1 ^^^ b.w1
    w2 := a.w2 ^^^ b.w2
    w3 := a.w3 ^^^ b.w3
    w4 := a.w4 ^^^ b.w4
    w5 := a.w5 ^^^ b.w5
    extra := if a.extra == 0 && b.extra == 0 then 0 else a.extra ^^^ b.extra }

@[inline] def isSubsetOf (sub sup : RegMask) : Bool :=
  (sub.w0 &&& sup.w0) == sub.w0 &&
  (sub.w1 &&& sup.w1) == sub.w1 &&
  (sub.w2 &&& sup.w2) == sub.w2 &&
  (sub.w3 &&& sup.w3) == sub.w3 &&
  (sub.w4 &&& sup.w4) == sub.w4 &&
  (sub.w5 &&& sup.w5) == sub.w5 &&
  (sub.extra == 0 || (sub.extra &&& sup.extra) == sub.extra)

@[inline] def ctz64 (x : UInt64) : Nat := Id.run do
  let mut n : UInt64 := 0
  let mut v := x
  if (v &&& (0xFFFFFFFF : UInt64)) == 0 then n := n + 32; v := v >>> 32
  if (v &&& (0xFFFF : UInt64)) == 0 then n := n + 16; v := v >>> 16
  if (v &&& (0xFF : UInt64)) == 0 then n := n + 8; v := v >>> 8
  if (v &&& (0xF : UInt64)) == 0 then n := n + 4; v := v >>> 4
  if (v &&& (0x3 : UInt64)) == 0 then n := n + 2; v := v >>> 2
  if (v &&& (0x1 : UInt64)) == 0 then n := n + 1
  return n.toNat

@[inline] def popcount64 (x : UInt64) : Nat := Id.run do
  let mut v := x
  v := v - ((v >>> 1) &&& (0x5555555555555555 : UInt64))
  v := (v &&& (0x3333333333333333 : UInt64)) + ((v >>> 2) &&& (0x3333333333333333 : UInt64))
  v := (v + (v >>> 4)) &&& (0x0F0F0F0F0F0F0F0F : UInt64)
  return ((v * (0x0101010101010101 : UInt64)) >>> 56).toNat

@[inline] def popcount (m : RegMask) : Nat := Id.run do
  let mut n := popcount64 m.w0 + popcount64 m.w1 + popcount64 m.w2 +
    popcount64 m.w3 + popcount64 m.w4 + popcount64 m.w5
  if m.extra != 0 then
    let mut e := m.extra
    while e > 0 do
      if e % 2 == 1 then n := n + 1
      e := e >>> 1
  return n

@[inline] private def foldWord {α : Type} (base : Nat) (w : UInt64) (init : α) (f : α → Nat → α) : α := Id.run do
  let mut acc := init
  let mut v := w
  while v != 0 do
    let lsb := v &&& ((0 : UInt64) - v)
    acc := f acc (base + ctz64 lsb)
    v := v &&& (v - 1)
  return acc

/-- Fold over all set bit indices in strictly ascending order. -/
@[inline] def foldBits {α : Type} (m : RegMask) (init : α) (f : α → Nat → α) : α := Id.run do
  let mut acc := init
  if m.w0 != 0 then acc := foldWord 0 m.w0 acc f
  if m.w1 != 0 then acc := foldWord 64 m.w1 acc f
  if m.w2 != 0 then acc := foldWord 128 m.w2 acc f
  if m.w3 != 0 then acc := foldWord 192 m.w3 acc f
  if m.w4 != 0 then acc := foldWord 256 m.w4 acc f
  if m.w5 != 0 then acc := foldWord 320 m.w5 acc f
  if m.extra != 0 then
    let mut e := m.extra
    let mut idx := 384
    while e > 0 do
      if e % 2 == 1 then acc := f acc idx
      e := e >>> 1
      idx := idx + 1
  return acc

theorem testBit_empty (i : Nat) : empty.testBit i = false := by
  unfold empty testBit
  repeat (split; · exact u64TestBit_zero _ (by omega))
  simp

theorem testBit_setBit (m : RegMask) (i j : Nat) :
    (m.setBit i).testBit j = (i == j || m.testBit j) := by
  unfold setBit testBit
  by_cases hi0 : i < 64
  · simp only [hi0, ↓reduceIte]
    by_cases hj0 : j < 64
    · simp only [hj0, ↓reduceIte]; exact u64TestBit_setBit m.w0 i j hi0 hj0
    · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hj0, ↓reduceIte, hne, Bool.false_or]
  · simp only [hi0, ↓reduceIte]
    by_cases hi1 : i < 128
    · simp only [hi1, ↓reduceIte]
      by_cases hj0 : j < 64
      · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hj0, ↓reduceIte, hne, Bool.false_or]
      · simp only [hj0, ↓reduceIte]
        by_cases hj1 : j < 128
        · simp only [hj1, ↓reduceIte]
          rw [u64TestBit_setBit m.w1 (i - 64) (j - 64) (by omega) (by omega)]
          have heq : (i - 64 == j - 64) = (i == j) := by
            cases h : (i == j) <;> simp_all <;> omega
          rw [heq]
        · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [hj1, ↓reduceIte, hne, Bool.false_or]
    · simp only [hi1, ↓reduceIte]
      by_cases hi2 : i < 192
      · simp only [hi2, ↓reduceIte]
        by_cases hj0 : j < 64
        · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
          simp only [hj0, ↓reduceIte, hne, Bool.false_or]
        · by_cases hj1 : j < 128
          · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
            simp only [hj0, hj1, ↓reduceIte, hne, Bool.false_or]
          · by_cases hj2 : j < 192
            · simp only [hj0, hj1, hj2, ↓reduceIte]
              rw [u64TestBit_setBit m.w2 (i - 128) (j - 128) (by omega) (by omega)]
              have heq : (i - 128 == j - 128) = (i == j) := by
                cases h : (i == j) <;> simp_all <;> omega
              rw [heq]
            · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
              simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.false_or]
      · simp only [hi2, ↓reduceIte]
        by_cases hi3 : i < 256
        · simp only [hi3, ↓reduceIte]
          by_cases hj0 : j < 64
          · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
            simp only [hj0, ↓reduceIte, hne, Bool.false_or]
          · by_cases hj1 : j < 128
            · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
              simp only [hj0, hj1, ↓reduceIte, hne, Bool.false_or]
            · by_cases hj2 : j < 192
              · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.false_or]
              · by_cases hj3 : j < 256
                · simp only [hj0, hj1, hj2, hj3, ↓reduceIte]
                  rw [u64TestBit_setBit m.w3 (i - 192) (j - 192) (by omega) (by omega)]
                  have heq : (i - 192 == j - 192) = (i == j) := by
                    cases h : (i == j) <;> simp_all <;> omega
                  rw [heq]
                · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                  simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hne, Bool.false_or]
        · simp only [hi3, ↓reduceIte]
          by_cases hi4 : i < 320
          · simp only [hi4, ↓reduceIte]
            by_cases hj0 : j < 64
            · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
              simp only [hj0, ↓reduceIte, hne, Bool.false_or]
            · by_cases hj1 : j < 128
              · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                simp only [hj0, hj1, ↓reduceIte, hne, Bool.false_or]
              · by_cases hj2 : j < 192
                · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                  simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.false_or]
                · by_cases hj3 : j < 256
                  · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                    simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hne, Bool.false_or]
                  · by_cases hj4 : j < 320
                    · simp only [hj0, hj1, hj2, hj3, hj4, ↓reduceIte]
                      rw [u64TestBit_setBit m.w4 (i - 256) (j - 256) (by omega) (by omega)]
                      have heq : (i - 256 == j - 256) = (i == j) := by
                        cases h : (i == j) <;> simp_all <;> omega
                      rw [heq]
                    · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                      simp only [hj0, hj1, hj2, hj3, hj4, ↓reduceIte, hne, Bool.false_or]
          · simp only [hi4, ↓reduceIte]
            by_cases hi5 : i < 384
            · simp only [hi5, ↓reduceIte]
              by_cases hj0 : j < 64
              · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                simp only [hj0, ↓reduceIte, hne, Bool.false_or]
              · by_cases hj1 : j < 128
                · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                  simp only [hj0, hj1, ↓reduceIte, hne, Bool.false_or]
                · by_cases hj2 : j < 192
                  · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                    simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.false_or]
                  · by_cases hj3 : j < 256
                    · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                      simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hne, Bool.false_or]
                    · by_cases hj4 : j < 320
                      · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                        simp only [hj0, hj1, hj2, hj3, hj4, ↓reduceIte, hne, Bool.false_or]
                      · by_cases hj5 : j < 384
                        · simp only [hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte]
                          rw [u64TestBit_setBit m.w5 (i - 320) (j - 320) (by omega) (by omega)]
                          have heq : (i - 320 == j - 320) = (i == j) := by
                            cases h : (i == j) <;> simp_all <;> omega
                          rw [heq]
                        · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                          simp only [hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte, hne, Bool.false_or]
            · simp only [hi5, ↓reduceIte]
              by_cases hj5 : j < 384
              · have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
                by_cases hj0 : j < 64 <;> by_cases hj1 : j < 128 <;> by_cases hj2 : j < 192 <;>
                  by_cases hj3 : j < 256 <;> by_cases hj4 : j < 320 <;>
                  simp only [hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte, hne, Bool.false_or]
              · have hj0 : ¬ (j < 64) := by omega
                have hj1 : ¬ (j < 128) := by omega
                have hj2 : ¬ (j < 192) := by omega
                have hj3 : ¬ (j < 256) := by omega
                have hj4 : ¬ (j < 320) := by omega
                simp only [hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte]
                have hnz : (m.extra ||| (1 <<< (i - 384))) != 0 := by
                  apply bne_iff_ne.mpr
                  intro heq
                  have htb : (m.extra ||| (1 <<< (i - 384))).testBit (i - 384) = true := by
                    simp [Nat.testBit_or, Nat.shiftLeft_eq]
                  rw [heq] at htb
                  simp at htb
                have htb : (m.extra ||| (1 <<< (i - 384))).testBit (j - 384) =
                    (m.extra.testBit (j - 384) || (i == j)) := by
                  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
                  have heq : decide (i - 384 = j - 384) = (i == j) := by
                    by_cases h : i = j
                    · subst h; simp
                    · have hne1 : i - 384 ≠ j - 384 := by omega
                      simp [hne1, beq_eq_false_iff_ne.mpr h]
                  rw [heq]
                rw [hnz, Bool.true_and, htb]
                cases hm : (m.extra == 0)
                · have hmne : (m.extra != 0) = true := by simp [bne, hm]
                  rw [hmne, Bool.true_and, Bool.or_comm]
                · have hm0 : m.extra = 0 := eq_of_beq hm
                  simp [hm0]

theorem testBit_clearBit (m : RegMask) (i j : Nat) :
    (m.clearBit i).testBit j = (i != j && m.testBit j) := by
  unfold clearBit testBit
  by_cases hi0 : i < 64
  · simp only [hi0, ↓reduceIte]
    by_cases hj0 : j < 64
    · simp only [hj0, ↓reduceIte]; exact u64TestBit_clearBit m.w0 i j hi0 hj0
    · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
      simp only [hj0, ↓reduceIte, hne, Bool.true_and]
  · simp only [hi0, ↓reduceIte]
    by_cases hi1 : i < 128
    · simp only [hi1, ↓reduceIte]
      by_cases hj0 : j < 64
      · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
        simp only [hj0, ↓reduceIte, hne, Bool.true_and]
      · by_cases hj1 : j < 128
        · simp only [hj0, hj1, ↓reduceIte]
          rw [u64TestBit_clearBit m.w1 (i - 64) (j - 64) (by omega) (by omega)]
          have heq : (i - 64 != j - 64) = (i != j) := by
            by_cases h : i = j
            · subst h; simp
            · have hne : i - 64 ≠ j - 64 := by omega
              rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
          rw [heq]
        · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
          simp only [hj0, hj1, ↓reduceIte, hne, Bool.true_and]
    · simp only [hi1, ↓reduceIte]
      by_cases hi2 : i < 192
      · simp only [hi2, ↓reduceIte]
        by_cases hj0 : j < 64
        · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
          simp only [hj0, ↓reduceIte, hne, Bool.true_and]
        · by_cases hj1 : j < 128
          · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
            simp only [hj0, hj1, ↓reduceIte, hne, Bool.true_and]
          · by_cases hj2 : j < 192
            · simp only [hj0, hj1, hj2, ↓reduceIte]
              rw [u64TestBit_clearBit m.w2 (i - 128) (j - 128) (by omega) (by omega)]
              have heq : (i - 128 != j - 128) = (i != j) := by
                by_cases h : i = j
                · subst h; simp
                · have hne : i - 128 ≠ j - 128 := by omega
                  rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
              rw [heq]
            · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
              simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.true_and]
      · simp only [hi2, ↓reduceIte]
        by_cases hi3 : i < 256
        · simp only [hi3, ↓reduceIte]
          by_cases hj0 : j < 64
          · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
            simp only [hj0, ↓reduceIte, hne, Bool.true_and]
          · by_cases hj1 : j < 128
            · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
              simp only [hj0, hj1, ↓reduceIte, hne, Bool.true_and]
            · by_cases hj2 : j < 192
              · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.true_and]
              · by_cases hj3 : j < 256
                · simp only [hj0, hj1, hj2, hj3, ↓reduceIte]
                  rw [u64TestBit_clearBit m.w3 (i - 192) (j - 192) (by omega) (by omega)]
                  have heq : (i - 192 != j - 192) = (i != j) := by
                    by_cases h : i = j
                    · subst h; simp
                    · have hne : i - 192 ≠ j - 192 := by omega
                      rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
                  rw [heq]
                · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                  simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hne, Bool.true_and]
        · simp only [hi3, ↓reduceIte]
          by_cases hi4 : i < 320
          · simp only [hi4, ↓reduceIte]
            by_cases hj0 : j < 64
            · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
              simp only [hj0, ↓reduceIte, hne, Bool.true_and]
            · by_cases hj1 : j < 128
              · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                simp only [hj0, hj1, ↓reduceIte, hne, Bool.true_and]
              · by_cases hj2 : j < 192
                · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                  simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.true_and]
                · by_cases hj3 : j < 256
                  · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                    simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hne, Bool.true_and]
                  · by_cases hj4 : j < 320
                    · simp only [hj0, hj1, hj2, hj3, hj4, ↓reduceIte]
                      rw [u64TestBit_clearBit m.w4 (i - 256) (j - 256) (by omega) (by omega)]
                      have heq : (i - 256 != j - 256) = (i != j) := by
                        by_cases h : i = j
                        · subst h; simp
                        · have hne : i - 256 ≠ j - 256 := by omega
                          rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
                      rw [heq]
                    · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                      simp only [hj0, hj1, hj2, hj3, hj4, ↓reduceIte, hne, Bool.true_and]
          · simp only [hi4, ↓reduceIte]
            by_cases hi5 : i < 384
            · simp only [hi5, ↓reduceIte]
              by_cases hj0 : j < 64
              · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                simp only [hj0, ↓reduceIte, hne, Bool.true_and]
              · by_cases hj1 : j < 128
                · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                  simp only [hj0, hj1, ↓reduceIte, hne, Bool.true_and]
                · by_cases hj2 : j < 192
                  · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                    simp only [hj0, hj1, hj2, ↓reduceIte, hne, Bool.true_and]
                  · by_cases hj3 : j < 256
                    · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                      simp only [hj0, hj1, hj2, hj3, ↓reduceIte, hne, Bool.true_and]
                    · by_cases hj4 : j < 320
                      · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                        simp only [hj0, hj1, hj2, hj3, hj4, ↓reduceIte, hne, Bool.true_and]
                      · by_cases hj5 : j < 384
                        · simp only [hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte]
                          rw [u64TestBit_clearBit m.w5 (i - 320) (j - 320) (by omega) (by omega)]
                          have heq : (i - 320 != j - 320) = (i != j) := by
                            by_cases h : i = j
                            · subst h; simp
                            · have hne : i - 320 ≠ j - 320 := by omega
                              rw [bne_iff_ne.mpr hne, bne_iff_ne.mpr h]
                          rw [heq]
                        · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                          simp only [hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte, hne, Bool.true_and]
            · simp only [hi5, ↓reduceIte]
              by_cases hj5 : j < 384
              · have hne : (i != j) = true := by simp [bne_iff_ne]; omega
                cases hm : (m.extra == 0)
                · simp only [hm, Bool.false_eq_true, ↓reduceIte]
                  cases ht : m.extra.testBit (i - 384) <;>
                    by_cases hj0 : j < 64 <;> by_cases hj1 : j < 128 <;> by_cases hj2 : j < 192 <;>
                    by_cases hj3 : j < 256 <;> by_cases hj4 : j < 320 <;>
                    simp only [ht, hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte, hne, Bool.true_and,
                      Bool.false_eq_true]
                · by_cases hj0 : j < 64 <;> by_cases hj1 : j < 128 <;> by_cases hj2 : j < 192 <;>
                    by_cases hj3 : j < 256 <;> by_cases hj4 : j < 320 <;>
                    simp only [hm, hj0, hj1, hj2, hj3, hj4, hj5, ↓reduceIte, hne, Bool.true_and]
              · have hj0 : ¬ (j < 64) := by omega
                have hj1 : ¬ (j < 128) := by omega
                have hj2 : ¬ (j < 192) := by omega
                have hj3 : ¬ (j < 256) := by omega
                have hj4 : ¬ (j < 320) := by omega
                cases hm : (m.extra == 0)
                · have hmne : (m.extra != 0) = true := by simp [bne, hm]
                  simp only [hm, Bool.false_eq_true, ↓reduceIte]
                  cases ht : m.extra.testBit (i - 384)
                  · simp only [ht, Bool.false_eq_true, ↓reduceIte, hj0, hj1, hj2, hj3, hj4, hj5,
                      hmne, Bool.true_and]
                    by_cases heq : i = j
                    · subst heq; simp [ht]
                    · simp [bne_iff_ne, heq]
                  · simp only [ht, ↓reduceIte, hj0, hj1, hj2, hj3, hj4, hj5, hmne, Bool.true_and]
                    by_cases heq : i = j
                    · subst heq
                      simp only [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,
                        decide_true, ht, Bool.xor_self, Bool.and_false, bne_self_eq_false, Bool.false_and]
                    · have hne : i - 384 ≠ j - 384 := by omega
                      have htb : (m.extra ^^^ (1 <<< (i - 384))).testBit (j - 384) = m.extra.testBit (j - 384) := by
                        simp [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow, hne]
                      rw [htb]
                      cases hmj : m.extra.testBit (j - 384)
                      · simp [bne_iff_ne, heq]
                      · have hnz : (m.extra ^^^ (1 <<< (i - 384))) != 0 := by
                          apply bne_iff_ne.mpr
                          intro hz
                          rw [hz] at htb
                          simp [hmj] at htb
                        simp [hnz, bne_iff_ne, heq]
                · have hm0 : m.extra = 0 := eq_of_beq hm
                  simp [hm0, hj0, hj1, hj2, hj3, hj4, hj5]

theorem testBit_and (a b : RegMask) (j : Nat) :
    (a.and b).testBit j = (a.testBit j && b.testBit j) := by
  unfold RegMask.and testBit
  repeat (split; · exact u64TestBit_and _ _ _ (by omega))
  cases ha : (a.extra == 0) <;> cases hb : (b.extra == 0)
  · have hane : (a.extra != 0) = true := by simp [bne, ha]
    have hbne : (b.extra != 0) = true := by simp [bne, hb]
    simp only [ha, hb, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hane, hbne, Bool.true_and,
      Nat.testBit_and]
    cases h : (a.extra.testBit (j - 384) && b.extra.testBit (j - 384))
    · simp
    · have hnz : (a.extra &&& b.extra) != 0 := by
        apply bne_iff_ne.mpr
        intro hz
        have : (a.extra &&& b.extra).testBit (j - 384) = false := by rw [hz]; simp
        rw [Nat.testBit_and, h] at this
        contradiction
      simp [hnz]
  · have hb0 : b.extra = 0 := eq_of_beq hb
    simp [hb0]
  · have ha0 : a.extra = 0 := eq_of_beq ha
    simp [ha0]
  · have ha0 : a.extra = 0 := eq_of_beq ha
    simp [ha0]

end RegMask

private def collectExprSlots (acc : Std.HashSet Slot) : Expr → Std.HashSet Slot
  | .lit _ => acc
  | .read r => acc.insert r
  | .bin _ a b => collectExprSlots (collectExprSlots acc a) b

private def collectOpSlots (acc : Std.HashSet Slot) : Op → Std.HashSet Slot
  | .set r e => collectExprSlots (acc.insert r) e
  | .test e _ => collectExprSlots acc e
  | .menu r _ | .dialog r | .nameCheck r .. => acc.insert r
  | _ => acc

private def collectCodeSlots (acc : Std.HashSet Slot) : Code → Std.HashSet Slot
  | .flat rows => rows.foldl (fun s ins => collectOpSlots s ins.op) acc
  | .narration .. => acc
  | .branch _ l r => collectCodeSlots (collectCodeSlots acc l) r

private def dedupSortedSlots : List Slot → List Slot
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if slotCode x == slotCode y then dedupSortedSlots (y :: rest)
    else x :: dedupSortedSlots (y :: rest)

private theorem dedupSortedSlots_pairwise (xs : List Slot)
    (h : xs.Pairwise (fun a b => slotCode a ≤ slotCode b)) :
    (dedupSortedSlots xs).Pairwise (fun a b => slotCode a < slotCode b) := by
  match xs with
  | [] => simp [dedupSortedSlots]
  | [_] => simp [dedupSortedSlots]
  | x :: y :: rest =>
    simp only [dedupSortedSlots]
    obtain ⟨hxy, htail⟩ := List.pairwise_cons.mp h
    split
    · exact dedupSortedSlots_pairwise (y :: rest) htail
    · rename_i hne
      have hne' : slotCode x ≠ slotCode y := fun e => hne (beq_iff_eq.mpr e)
      have hsub : ∀ z ∈ dedupSortedSlots (y :: rest), z ∈ y :: rest := by
        clear h hxy htail hne hne'
        induction (y :: rest) with
        | nil => intro _ hz; exact hz
        | cons a tl ih =>
          cases tl with
          | nil => intro _ hz; exact hz
          | cons b tl' =>
            intro z hz
            simp only [dedupSortedSlots] at hz
            split at hz
            · exact List.mem_cons_of_mem a (ih z hz)
            · cases List.mem_cons.mp hz with
              | inl heq => subst heq; exact List.mem_cons_self ..
              | inr hmem => exact List.mem_cons_of_mem a (ih z hmem)
      apply List.pairwise_cons.mpr
      refine ⟨?_, dedupSortedSlots_pairwise (y :: rest) htail⟩
      intro z hz
      have hzm := hsub z hz
      have hle := hxy z hzm
      cases List.mem_cons.mp hzm with
      | inl heq => subst heq; omega
      | inr hrest =>
        have hyz := (List.pairwise_cons.mp htail).1 z hrest
        have hxy0 := hxy y (List.mem_cons_self ..)
        omega

private def buildSlotCodeMap (xs : List (Nat × Slot)) : Std.HashMap Nat Nat :=
  xs.foldr (fun (idx, slot) m => m.insert (slotCode slot) idx) ∅

private theorem buildSlotCodeMap_lookup (xs : List (Nat × Slot)) (code : Nat) :
    (buildSlotCodeMap xs)[code]? = (xs.find? (fun p => slotCode p.2 == code)).map (·.1) := by
  induction xs with
  | nil => simp [buildSlotCodeMap]
  | cons p rest ih =>
    change ((buildSlotCodeMap rest).insert (slotCode p.2) p.1)[code]? = _
    rw [Std.HashMap.getElem?_insert, ih]
    cases h : slotCode p.2 == code <;> simp [List.find?, h]

private def buildPersistentMask (slots : Array Slot) : RegMask :=
  let rec go (i : Nat) (m : RegMask) : RegMask :=
    if h : i < slots.size then
      let m' := if slots[i].bank == .g then m.setBit i else m
      go (i + 1) m'
    else m
  termination_by slots.size - i
  go 0 RegMask.empty

private theorem buildPersistentMask_go_testBit (slots : Array Slot) (i : Nat) (m : RegMask) (j : Nat)
    (hi : i ≤ slots.size) (hj : j < slots.size) :
    (buildPersistentMask.go slots i m).testBit j =
      if j < i then m.testBit j else (slots[j].bank == .g || m.testBit j) := by
  unfold buildPersistentMask.go
  split
  · rename_i hlt
    rw [buildPersistentMask_go_testBit slots (i + 1) _ j (by omega) hj]
    by_cases hji : j < i
    · have hji1 : j < i + 1 := by omega
      have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp only [hji, hji1, ↓reduceIte]
      split
      · rw [RegMask.testBit_setBit, hne, Bool.false_or]
      · rfl
    · by_cases hjeq : j = i
      · subst hjeq
        have hji1 : j < j + 1 := by omega
        simp only [hji, hji1, ↓reduceIte]
        cases hb : slots[j].bank == .g
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        · simp only [hb, ↓reduceIte, RegMask.testBit_setBit, beq_self_eq_true, Bool.true_or]
      · have hji1 : ¬ (j < i + 1) := by omega
        have hne : (i == j) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [hji, hji1, ↓reduceIte]
        split
        · rw [RegMask.testBit_setBit, hne, Bool.false_or]
        · rfl
  · have hji : j < i := by omega
    simp [hji]
termination_by slots.size - i

private theorem buildPersistentMask_testBit (slots : Array Slot) (i : Fin slots.size) :
    (buildPersistentMask slots).testBit i.val = (slots[i].bank == .g) := by
  unfold buildPersistentMask
  rw [buildPersistentMask_go_testBit slots 0 RegMask.empty i.val (Nat.zero_le _) i.isLt]
  simp [RegMask.testBit_empty]

/-- Dense per-program slot table mapping active registers (sorted by `slotCode`)
to compact indices `0..slots.size-1`, with O(1) array lookup for `slotCode < 8192`. -/
structure SlotTable where
  slots : Array Slot
  codes : Array Nat
  slotHashes : Array UInt64
  denseOfCode : Array Nat
  overflowIndex : Std.HashMap Nat Nat
  persistentMask : RegMask
  indexOf?_eq : ∀ slot,
    (if h : slotCode slot < denseOfCode.size then
       let idx := denseOfCode[slotCode slot]
       if idx < slots.size then some idx else none
     else overflowIndex[slotCode slot]?) = overflowIndex[slotCode slot]?
  indexOf?_sound : ∀ slot idx, overflowIndex[slotCode slot]? = some idx →
    ∃ h : idx < slots.size, slots[idx] = slot
  indexOf?_complete : ∀ (i : Fin slots.size), overflowIndex[slotCode slots[i]]? = some i.val
  persistentMask_testBit : ∀ (i : Fin slots.size), persistentMask.testBit i.val = (slots[i].bank == .g)

def SlotTable.indexOf? (t : SlotTable) (slot : Slot) : Option Nat :=
  let code := slotCode slot
  if h : code < t.denseOfCode.size then
    let idx := t.denseOfCode[code]
    if idx < t.slots.size then some idx else none
  else
    t.overflowIndex[code]?

theorem SlotTable.indexOf?_sound' (t : SlotTable) {slot : Slot} {idx : Nat}
    (h : t.indexOf? slot = some idx) : ∃ hi : idx < t.slots.size, t.slots[idx] = slot := by
  rw [SlotTable.indexOf?, t.indexOf?_eq] at h
  exact t.indexOf?_sound slot idx h

theorem SlotTable.indexOf?_complete' (t : SlotTable) (i : Fin t.slots.size) :
    t.indexOf? t.slots[i] = some i.val := by
  rw [SlotTable.indexOf?, t.indexOf?_eq]
  exact t.indexOf?_complete i

theorem SlotTable.slots_inj (t : SlotTable) {i j : Fin t.slots.size}
    (h : t.slots[i] = t.slots[j]) : i = j := by
  have h1 := t.indexOf?_complete i
  have h2 := t.indexOf?_complete j
  rw [h] at h1
  exact Fin.ext (Option.some.inj (h1.symm.trans h2))

@[inline] def SlotTable.bitIndex (t : SlotTable) (slot : Slot) : Nat :=
  match t.indexOf? slot with
  | some idx => idx
  | none => max t.slots.size 384 + slotCode slot

def SlotTable.bitIndexOfCode (t : SlotTable) (code : Nat) : Nat :=
  if h : code < t.denseOfCode.size then
    let idx := t.denseOfCode[code]
    if idx < t.slots.size then idx else max t.slots.size 384 + code
  else
    match t.overflowIndex[code]? with
    | some idx => idx
    | none => max t.slots.size 384 + code

private theorem enum_find?_eq_some {xs : List Slot}
    (hstrict : xs.Pairwise (fun a b => slotCode a < slotCode b)) (k : Nat) (hk : k < xs.length) :
    xs.enum.find? (fun p => slotCode p.2 == slotCode xs[k]) = some (k, xs[k]) := by
  have go : ∀ (n : Nat) (l : List Slot), l.Pairwise (fun a b => slotCode a < slotCode b) →
      ∀ (j : Nat) (hj : j < l.length),
      (l.enumFrom n).find? (fun p => slotCode p.2 == slotCode l[j]) = some (n + j, l[j]) := by
    intro n l
    induction l generalizing n with
    | nil => intro _ j hj; simp at hj
    | cons a tl ih =>
      intro hp j hj
      obtain ⟨ha, htl⟩ := List.pairwise_cons.mp hp
      cases j with
      | zero =>
        simp [List.enumFrom, List.find?]
      | succ j' =>
        have hj' : j' < tl.length := by simp at hj; omega
        have hmem : tl[j'] ∈ tl := List.getElem_mem hj'
        have hlt := ha tl[j'] hmem
        have hne : (slotCode a == slotCode tl[j']) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [List.enumFrom, List.find?, List.getElem_cons_succ, hne]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n + 1) htl j' hj'
  simpa [List.enum] using go 0 xs hstrict k hk

private theorem enum_find?_sound {xs : List Slot} {code idx : Nat}
    (h : (xs.enum.find? (fun p => slotCode p.2 == code)).map (·.1) = some idx) :
    ∃ (hi : idx < xs.length), slotCode xs[idx] = code := by
  cases hf : xs.enum.find? (fun p => slotCode p.2 == code) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some', Option.some.injEq] at h
    subst h
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    have heq : xs[p.1]? = some p.2 := List.mem_enum_iff_getElem?.mp hmem
    have ⟨hlt, hval⟩ := List.getElem?_eq_some_iff.mp heq
    refine ⟨hlt, ?_⟩
    rw [hval]
    exact eq_of_beq hpred

def SlotTable.ofSlots (raw : List Slot) : SlotTable :=
  let sorted := raw.mergeSort (fun a b => slotCode a ≤ slotCode b)
  let unique := dedupSortedSlots sorted
  let slots := unique.toArray
  let codes := slots.map slotCode
  let slotHashes := slots.map hash
  let overflowIndex := buildSlotCodeMap unique.enum
  let maxCode := match unique.getLast? with | some s => slotCode s + 1 | none => 0
  let denseLimit := min maxCode 8192
  let denseOfCode := Array.ofFn (fun c : Fin denseLimit => (overflowIndex[c.val]?).getD slots.size)
  let persistentMask := buildPersistentMask slots
  have hsortedBool : sorted.Pairwise (fun a b => decide (slotCode a ≤ slotCode b) = true) :=
    List.sorted_mergeSort (le := fun a b => decide (slotCode a ≤ slotCode b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) raw
  have hsorted : sorted.Pairwise (fun a b => slotCode a ≤ slotCode b) :=
    hsortedBool.imp (fun h => of_decide_eq_true h)
  have hstrict : unique.Pairwise (fun a b => slotCode a < slotCode b) :=
    dedupSortedSlots_pairwise sorted hsorted
  have hsound : ∀ slot idx, overflowIndex[slotCode slot]? = some idx →
      ∃ h : idx < slots.size, slots[idx] = slot := by
    intro slot idx h
    rw [buildSlotCodeMap_lookup] at h
    obtain ⟨hi, hcode⟩ := enum_find?_sound h
    refine ⟨by simpa [slots] using hi, ?_⟩
    exact slotCode_inj (by simpa [slots] using hcode)
  have hcomplete : ∀ (i : Fin slots.size), overflowIndex[slotCode slots[i]]? = some i.val := by
    intro i
    rw [buildSlotCodeMap_lookup]
    have hi : i.val < unique.length := by simpa only [slots, Array.size_toArray] using i.isLt
    have hfind := enum_find?_eq_some hstrict i.val hi
    simp [slots, hfind]
  { slots, codes, slotHashes, denseOfCode, overflowIndex, persistentMask
    indexOf?_eq := fun slot => by
      by_cases hc : slotCode slot < denseOfCode.size
      · simp only [hc, ↓reduceDIte, denseOfCode, Array.getElem_ofFn]
        cases ho : overflowIndex[slotCode slot]? with
        | none => simp
        | some idx =>
          have ⟨hlt, _⟩ := hsound slot idx ho
          simp [hlt]
      · simp only [hc, ↓reduceDIte]
    indexOf?_sound := hsound
    indexOf?_complete := hcomplete
    persistentMask_testBit := buildPersistentMask_testBit slots }

def SlotTable.empty : SlotTable := SlotTable.ofSlots []

instance : Inhabited SlotTable := ⟨SlotTable.empty⟩

def SlotTable.ofScenes (scenes : List Scene) : SlotTable :=
  let seen := scenes.foldl (fun acc sc => collectCodeSlots acc sc.stream) {}
  SlotTable.ofSlots seen.toList

structure Cursor where
  scene : Nat
  pc : Nat
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- `atLine` uses the position in the source listing, which concatenates both
children. Preserve the earliest occurrence across flat and packed leaves. -/
private def Code.indexLines (pc : Nat) (lines : Std.HashMap Nat Nat) : Code → Nat × Std.HashMap Nat Nat
  | .flat rows => Id.run do
    let mut index := lines
    for h : i in [:rows.size] do index := index.insertIfNew rows[i].line (pc+i)
    return (pc+rows.size,index)
  | .narration count packed _ => Id.run do
    let mut index := lines
    for i in [:count] do index := index.insertIfNew ((packed >>> (32*i)) % 2^32) (pc+i)
    return (pc+count,index)
  | .branch _ left right =>
    let (next,index) := left.indexLines pc lines
    right.indexLines next index

structure SlotWriters where
  sites : Array Cursor
  /-- Present when every occurrence writes literal one at this cursor. -/
  uniqueSetOne : Option Cursor
  deriving Inhabited

private def SlotWriters.record (pos : Cursor) (op : Op) : Option SlotWriters → SlotWriters
  | none => ⟨#[pos],if op matches .set _ (.lit 1) then some pos else none⟩
  | some writers => ⟨writers.sites.push pos,
      writers.uniqueSetOne.filter fun first => first == pos && (op matches .set _ (.lit 1))⟩

/-- Writer positions follow fetch offsets. A left subtree can only be fetched
below its parent's split, even in hand-built trees with uneven offsets. -/
private def Code.indexWriters (scene base : Nat) (width : Option Nat)
    (writers : Std.HashMap Slot SlotWriters) : Code → Std.HashMap Slot SlotWriters
  | .narration .. => writers
  | .flat rows => Id.run do
    let mut index := writers
    for i in [:min (width.getD rows.size) rows.size] do
      let op := rows[i]!.op
      if let some slot := op.destination then
        index := index.alter slot fun found => some (SlotWriters.record ⟨scene,base+i⟩ op found)
    return index
  | .branch split left right =>
    let index := left.indexWriters scene base (some (min (width.getD split) split)) writers
    right.indexWriters scene (base+split) (width.map (·-split)) index

structure SourceIndex where
  lines : Std.HashMap Nat (Std.HashMap Nat Nat) := {}
  writers : Std.HashMap Slot SlotWriters := {}
  deriving Inhabited

def SourceIndex.ofScenes (scenes : List Scene) : SourceIndex := Id.run do
  let mut lines := {}
  let mut writers := {}
  for scene in scenes do
    unless lines.contains scene.id do
      lines := lines.insert scene.id (scene.stream.indexLines 0 {}).2
    writers := scene.stream.indexWriters scene.id 0 none writers
  return ⟨lines,writers⟩

structure Entry where
  line : Nat
  scene : Nat
  guard : Expr
  deriving Inhabited

structure Promotion where
  line : Nat
  guard : Expr
  mode : Int
  deriving Inhabited

private def indexScenes (scenes : List Scene) : Std.HashMap Nat Scene :=
  scenes.foldr (fun scene index => index.insert scene.id scene) ∅

private theorem indexScenes_lookup (scenes : List Scene) (id : Nat) :
    (indexScenes scenes)[id]? = scenes.find? (·.id == id) := by
  induction scenes with
  | nil => simp [indexScenes]
  | cons scene rest ih =>
    change ((indexScenes rest).insert scene.id scene)[id]? = _
    rw [Std.HashMap.getElem?_insert, ih]
    cases h : scene.id == id <;> simp [List.find?, h]

private def indexFlatScenes (scenes : List Scene) : Std.HashMap Nat FlatScene :=
  scenes.foldr (fun scene index => index.insert scene.id (FlatScene.ofScene scene)) ∅

private theorem indexFlatScenes_lookup (scenes : List Scene) (id : Nat) :
    ((indexFlatScenes scenes)[id]?).map (·.scene) = scenes.find? (·.id == id) := by
  induction scenes with
  | nil => simp [indexFlatScenes]
  | cons scene rest ih =>
    change (((indexFlatScenes rest).insert scene.id (FlatScene.ofScene scene))[id]?).map (·.scene) = _
    rw [Std.HashMap.getElem?_insert]
    cases h : scene.id == id
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.find?, ih]
    · simp only [h, ↓reduceIte, Option.map_some', List.find?, FlatScene.ofScene]
      split <;> rfl

/-- Build the scene index when constructing the program. The source list determines
the result even for repeated scene IDs, where the first occurrence wins. -/
structure SceneTable where
  toList : List Scene
  index : Std.HashMap Nat Scene
  lookup_eq_find : ∀ id, index[id]? = toList.find? (·.id == id)
  sourceIndex : SourceIndex
  sourceIndex_eq : sourceIndex = SourceIndex.ofScenes toList
  denseIndex : Array (Option FlatScene)
  flatIndex : Std.HashMap Nat FlatScene
  findFlat?_eq_find : ∀ id,
    ((if h : id < denseIndex.size then denseIndex[id] else flatIndex[id]?).map (·.scene)) =
      toList.find? (·.id == id)
  slotTable : SlotTable

def SceneTable.findFlat? (t : SceneTable) (id : Nat) : Option FlatScene :=
  if h : id < t.denseIndex.size then t.denseIndex[id] else t.flatIndex[id]?

def SceneTable.ofList (scenes : List Scene) : SceneTable :=
  let flatIndex := indexFlatScenes scenes
  let maxId := scenes.foldl (fun m sc => max m (sc.id + 1)) 0
  let denseLimit := min maxId 16384
  let denseIndex := Array.ofFn (fun i : Fin denseLimit => flatIndex[i.val]?)
  { toList := scenes
    index := indexScenes scenes
    lookup_eq_find := indexScenes_lookup scenes
    sourceIndex := SourceIndex.ofScenes scenes
    sourceIndex_eq := rfl
    denseIndex
    flatIndex
    findFlat?_eq_find := fun id => by
      by_cases h : id < denseIndex.size
      · simp only [h, ↓reduceDIte, denseIndex, Array.getElem_ofFn]
        exact indexFlatScenes_lookup scenes id
      · simp only [h, ↓reduceDIte]
        exact indexFlatScenes_lookup scenes id
    slotTable := SlotTable.ofScenes scenes }

instance : Inhabited SceneTable := ⟨SceneTable.ofList []⟩
instance : Coe (List Scene) SceneTable := ⟨SceneTable.ofList⟩

structure Program where
  sceneTable : SceneTable
  entries : Array Entry
  mode : Slot
  promotions : Array Promotion
  nameProfiles : Array Nat
  deriving Inhabited

def Program.sceneList (p : Program) := p.sceneTable.toList

def Program.findScene? (p : Program) (id : Nat) : Option Scene := p.sceneTable.index[id]?

private def Program.findSceneFast? (p : Program) (id : Nat) : Option Scene :=
  (p.sceneTable.findFlat? id).map (·.scene)

@[csimp] theorem Program.findScene?_eq_findSceneFast? : Program.findScene? = Program.findSceneFast? := by
  funext p id
  simp only [Program.findScene?, Program.findSceneFast?, SceneTable.findFlat?,
    SceneTable.lookup_eq_find, SceneTable.findFlat?_eq_find]

def Program.scenes (p : Program) := p.sceneList.toArray

end Clannad
