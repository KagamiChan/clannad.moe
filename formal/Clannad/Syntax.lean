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

-- Both dense columns append a generated block directly to the existing
-- array. The prefix law reduces their lookup proofs to Array.ofFn.
private theorem append_ofFn {α : Type} {n : Nat} (f : Fin n → α) (a : Array α) :
    Array.ofFn.go f 0 a = a ++ Array.ofFn f := by
  let rec go (i : Nat) (b : Array α) :
      Array.ofFn.go f i (a ++ b) = a ++ Array.ofFn.go f i b := by
    unfold Array.ofFn.go
    split
    · rw [show ∀ x, (a ++ b).push x = a ++ b.push x by
        intro x; apply Array.toList_inj.mp; simp [List.append_assoc]]
      exact go (i+1) _
    · rfl
  termination_by n - i
  simpa only [Array.ofFn, Array.mkEmpty_eq, Array.append_empty] using go 0 #[]

def Code.collectFlat (acc : Array Instr) : Code → Array Instr
  | .flat rows => acc ++ rows
  | .narration count lines serials =>
    Array.ofFn.go (fun i : Fin count =>
      ⟨(lines >>> (32*i.val)) % 2^32, .nar (some ((serials >>> (32*i.val)) % 2^32))⟩) 0 acc
  | .branch _ l r => r.collectFlat (l.collectFlat acc)

def Code.collectNarrations (acc : Array Nat) : Code → Array Nat
  | .flat rows => acc ++ Array.mkArray rows.size 0
  | .narration count _ _ => Array.ofFn.go (fun i : Fin count => count - i.val) 0 acc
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

-- A column records both the physical extent and the logical value at
-- every offset, including the caller's out-of-bounds convention.
private def Column {α β : Type} (read : Option α → β) (acc out : Array α)
    (size : Nat) (value : Nat → β) : Prop :=
  out.size = acc.size + size ∧ ∀ k, read out[k]? =
    if k < acc.size then read acc[k]? else value (k - acc.size)

private theorem Column.append {α β : Type} {read : Option α → β} {acc mid out : Array α}
    {n m : Nat} {left right : Nat → β} (l : Column read acc mid n left)
    (r : Column read mid out m right) :
    Column read acc out (n + m) (fun i => if i < n then left i else right (i - n)) := by
  refine ⟨by rw [r.1, l.1, Nat.add_assoc], fun k => ?_⟩
  rw [r.2, l.1, l.2, ← Nat.sub_sub]
  dsimp only
  repeat' split
  all_goals first | rfl | omega

private theorem Code.flat_spec (code : Code) (hd : code.isDense = true) (acc : Array Instr) :
    Column id acc (code.collectFlat acc) code.extent code.fetch := by
  induction code generalizing acc with
  | flat rows => exact ⟨Array.size_append acc rows, fun _ => Array.getElem?_append⟩
  | narration count lines serials =>
    simp only [Column, collectFlat, append_ofFn, Array.size_append, Array.size_ofFn,
      extent, Array.getElem?_append, Array.getElem?_ofFn, id_eq, fetch]
    exact ⟨trivial, fun _ => by split <;> simp_all⟩
  | branch split l r il ir =>
    simp only [isDense, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨hl,rfl⟩,hr⟩ := hd
    exact (il hl acc).append (ir hr _)

theorem Code.collectFlat_fetch_eq (code : Code) (hd : code.isDense = true) (pc : Nat) :
    (code.collectFlat #[])[pc]? = code.fetch pc := by
  simpa using (code.flat_spec hd #[]).2 pc

private theorem Code.narration_spec (code : Code) (hd : code.isDense = true) (acc : Array Nat) :
    Column (·.getD 0) acc (code.collectNarrations acc) code.extent code.narrations := by
  induction code generalizing acc with
  | flat rows =>
    refine ⟨by simp [collectNarrations, extent], fun k => ?_⟩
    simp only [collectNarrations, Array.getElem?_append, Array.getElem?_mkArray, narrations]
    split <;> simp_all
    split <;> rfl
  | narration count lines serials =>
    refine ⟨by simp [collectNarrations, extent], fun k => ?_⟩
    simp only [collectNarrations, append_ofFn, Array.getElem?_append, Array.getElem?_ofFn, narrations]
    split
    · rfl
    · split
      · rfl
      · simp only [Option.getD_none]; omega
  | branch split l r il ir =>
    simp only [isDense, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨⟨hl,rfl⟩,hr⟩ := hd
    have spec := (il hl acc).append (ir hr _)
    refine ⟨spec.1, fun k => ?_⟩
    simpa only [collectNarrations, narrations, Nat.min_eq_right (narrations_le_extent l _)] using spec.2 k

theorem Code.collectNarrations_eq (code : Code) (hd : code.isDense = true) (pc : Nat) :
    ((code.collectNarrations #[])[pc]?).getD 0 = code.narrations pc := by
  simpa using (code.narration_spec hd #[]).2 pc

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

private theorem shift_mod (k : Nat) (hk : k < 64) : k.toUInt64.toNat % 64 = k := by
  simp only [Nat.toUInt64, UInt64.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.mod_eq_of_lt hk]

private theorem u64TestBit_eq (w : UInt64) (k : Nat) (hk : k < 64) :
    u64TestBit w k = w.toBitVec.getLsbD k := by
  have ne (x : UInt64) : (x != 0) = (x.toNat != (0 : UInt64).toNat) := by
    apply Bool.eq_iff_iff.mpr
    rw [bne_iff_ne, bne_iff_ne, Ne, Ne, UInt64.toNat_inj]
  rw [u64TestBit, ne, UInt64.toNat_and, UInt64.toNat_shiftRight, shift_mod k hk, Nat.and_comm]
  rfl

private theorem u64_one_shl_getLsbD (i j : Nat) (hi : i < 64) (hj : j < 64) :
    (((1 : UInt64) <<< i.toUInt64).toBitVec).getLsbD j = (i == j) := by
  have sh : ((1 : UInt64) <<< i.toUInt64).toBitVec = (1#64) <<< i := by
    apply BitVec.eq_of_toNat_eq
    change ((1 : UInt64) <<< i.toUInt64).toNat = ((1#64) <<< i).toNat
    rw [UInt64.toNat_shiftLeft, shift_mod i hi]
    simp [BitVec.toNat_shiftLeft]
  rw [sh, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  apply Bool.eq_iff_iff.mpr
  simp [hj]
  omega

private theorem u64TestBit_zero (k : Nat) (hk : k < 64) :
    u64TestBit 0 k = false := by
  rw [u64TestBit_eq 0 k hk]
  exact BitVec.getLsbD_zero

private theorem u64TestBit_setBit (w : UInt64) (i j : Nat) (hi : i < 64) (hj : j < 64) :
    u64TestBit (u64SetBit w i) j = (i == j || u64TestBit w j) := by
  rw [u64TestBit_eq _ j hj, u64TestBit_eq w j hj]
  unfold u64SetBit
  rw [UInt64.toBitVec_or, BitVec.getLsbD_or, u64_one_shl_getLsbD i j hi hj, Bool.or_comm]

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
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and]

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
  unfold testBit
  repeat (split; · exact u64TestBit_zero _ (by omega))
  simp [empty]

private theorem testBit_extra (n k : Nat) : (n != 0 && n.testBit k) = n.testBit k := by
  by_cases h : n = 0 <;> simp [h]

/-- A word operation and the unbounded tail implement the same point update.
Only a read in the written word needs the word law. -/
private theorem testBit_write (m : RegMask) (i j : Nat) (v : Bool)
    (word : UInt64 → Nat → UInt64) (tail : RegMask)
    (hw : ∀ w a b, a < 64 → b < 64 →
      u64TestBit (word w a) b = if a = b then v else u64TestBit w b)
    (ht : 384 ≤ i → tail.testBit j = if i = j then v else m.testBit j) :
    testBit (if i < 64 then { m with w0 := word m.w0 i }
      else if i < 128 then { m with w1 := word m.w1 (i - 64) }
      else if i < 192 then { m with w2 := word m.w2 (i - 128) }
      else if i < 256 then { m with w3 := word m.w3 (i - 192) }
      else if i < 320 then { m with w4 := word m.w4 (i - 256) }
      else if i < 384 then { m with w5 := word m.w5 (i - 320) }
      else tail) j = if i = j then v else m.testBit j := by
  iterate 6 (split; rotate_left)
  · exact ht (by omega)
  all_goals unfold testBit
  all_goals by_cases eq : i = j <;> simp only [eq, ↓reduceIte]
  all_goals try (subst j; simp only [*, ↓reduceIte])
  all_goals repeat' first | (with_reducible rfl) | (apply ite_congr rfl <;> intro)
  all_goals rw [hw _ _ _ (by omega) (by omega)]
  all_goals split <;> first | (with_reducible rfl) | omega

private theorem testBit_tail (m : RegMask) (i j : Nat) (n : Nat) (v : Bool) (hi : 384 ≤ i)
    (h : ∀ k, n.testBit k = if i - 384 = k then v else m.extra.testBit k) :
    testBit {m with extra := n} j = if i = j then v else m.testBit j := by
  by_cases hj : j < 384
  · simp only [testBit, hj, ↓reduceIte, show i ≠ j by omega]
  unfold testBit
  repeat (split; · omega)
  simp only [testBit_extra]
  simp only [h, show i - 384 = j - 384 ↔ i = j by omega]

theorem testBit_setBit (m : RegMask) (i j : Nat) :
    (m.setBit i).testBit j = (i == j || m.testBit j) := by
  rw [show (i == j || m.testBit j) = if i = j then true else m.testBit j by
    by_cases h : i = j <;> simp [h]]
  refine testBit_write m i j true u64SetBit {m with extra := m.extra ||| (1 <<< (i - 384))} ?_ ?_
  · intro w a b ha hb
    rw [u64TestBit_setBit w a b ha hb]
    by_cases h : a = b <;> simp [h]
  intro hi
  refine testBit_tail _ _ _ _ _ hi ?_
  intro k
  by_cases h : i - 384 = k <;> simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow, h]

theorem testBit_clearBit (m : RegMask) (i j : Nat) :
    (m.clearBit i).testBit j = (i != j && m.testBit j) := by
  rw [show (i != j && m.testBit j) = if i = j then false else m.testBit j by
    by_cases h : i = j <;> simp [h]]
  refine testBit_write m i j false u64ClearBit
    (if m.extra == 0 then m
     else if m.extra.testBit (i - 384) then {m with extra := m.extra ^^^ (1 <<< (i - 384))}
     else m) ?_ ?_
  · intro w a b ha hb
    rw [u64TestBit_clearBit w a b ha hb]
    by_cases h : a = b <;> simp [h]
  intro hi
  split
  · rename_i zero
    refine testBit_tail m i j m.extra false hi ?_
    simp [eq_of_beq zero]
  split
  · rename_i bit
    refine testBit_tail m i j _ false hi ?_
    intro k
    by_cases h : i - 384 = k
    · subst k
      simp [Nat.testBit_xor, Nat.shiftLeft_eq, bit]
    · simp [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.testBit_two_pow, h]
  · rename_i bit
    refine testBit_tail m i j m.extra false hi ?_
    intro k
    split <;> simp_all

theorem testBit_and (a b : RegMask) (j : Nat) :
    (a.and b).testBit j = (a.testBit j && b.testBit j) := by
  unfold testBit
  repeat (split; · exact u64TestBit_and _ _ _ (by omega))
  simp only [RegMask.and, testBit_extra]
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h <;> simp [eq_of_beq h]
  · exact Nat.testBit_and _ _ _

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
  suffices (dedupSortedSlots xs).Pairwise (fun a b => slotCode a < slotCode b) ∧
      ∀ z ∈ dedupSortedSlots xs, z ∈ xs from this.1
  induction xs with
  | nil => simp [dedupSortedSlots]
  | cons x xs ih =>
    cases xs with
    | nil => simp [dedupSortedSlots]
    | cons y tail =>
      obtain ⟨hx, sorted⟩ := List.pairwise_cons.mp h
      obtain ⟨strict, sub⟩ := ih sorted
      rw [dedupSortedSlots]
      split
      · exact ⟨strict, fun z hz => List.mem_cons_of_mem _ (sub z hz)⟩
      · rename_i ne
        have lt := Nat.lt_of_le_of_ne (hx y (by simp)) (fun e => ne (beq_iff_eq.mpr e))
        refine ⟨List.pairwise_cons.mpr ⟨?_,strict⟩, List.cons_subset_cons _ sub⟩
        intro z hz
        rcases List.mem_cons.mp (sub z hz) with rfl | rest
        · exact lt
        · exact Nat.lt_of_lt_of_le lt ((List.pairwise_cons.mp sorted).1 z rest)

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
  · rw [buildPersistentMask_go_testBit slots (i + 1) _ j (by omega) hj]
    rcases Nat.lt_trichotomy j i with lt | rfl | gt
    · simp only [lt, Nat.lt_succ_of_lt lt, ↓reduceIte]
      split <;> simp [RegMask.testBit_setBit, Nat.ne_of_gt lt]
    · cases e : slots[j].bank == .g <;> simp only [e, ↓reduceIte, Nat.lt_succ_self,
        Nat.lt_irrefl, RegMask.testBit_setBit, beq_self_eq_true, Bool.true_or, Bool.false_or, Bool.false_eq_true]
    · simp only [Nat.not_lt.mpr (show i+1 ≤ j from gt), Nat.not_lt.mpr (Nat.le_of_lt gt), ↓reduceIte]
      split <;> simp [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt gt)]
  · rw [if_pos (by omega)]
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
  refine List.find?_eq_some_iff_getElem.mpr ⟨by simp, k, by simpa using hk,
    List.getElem_enum .., ?_⟩
  intro j hj
  have lt := List.pairwise_iff_getElem.mp hstrict j k (Nat.lt_trans hj hk) hk hj
  simp [List.getElem_enum, Nat.ne_of_lt lt]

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
