import Clannad.Certificate

namespace Clannad.Solver

private structure RankedValue where
  rank : Nat
  value : Int
  deriving Inhabited

/-- Branches retain immutable snapshots. A write copies at most one
16-row page and its directory instead of two full register arrays. -/
private structure Rows where
  size : Nat
  pages : Array (Vector RankedValue 16)
  count : pages.size = (size + 15) / 16

private def Rows.empty (size : Nat) : Rows :=
  ⟨size, Array.mkArray ((size+15)/16) (Vector.mkVector 16 default), by simp⟩

private instance : Inhabited Rows := ⟨Rows.empty 0⟩

@[inline] private def Rows.get (a : Rows) (i : Nat) : RankedValue :=
  if h : i < a.size then
    let page := a.pages[i / 16]'(by rw [a.count]; omega)
    page.toArray[i % 16]'(by rw [page.size_toArray]; omega)
  else default

@[inline] private def Rows.set (a : Rows) (i : Nat) (row : RankedValue) : Rows :=
  ⟨a.size, a.pages.modify (i / 16) (fun page => page.set (i % 16) row (by omega)),
    by rw [Array.size_modify, a.count]⟩

private theorem Rows.get_set (a : Rows) (i j : Nat) (row : RankedValue) (hj : j < a.size) :
    (a.set i row).get j = if i = j then row else a.get j := by
  simp [Rows.get, Rows.set, hj, Array.getElem_modify]
  by_cases h : i = j <;> by_cases q : i / 16 = j / 16 <;> simp_all [Vector.set, Array.getElem_set]
  omega

/-- The live, nonzero first value of each slot carries its last-write rank.
Active program slots live in dense slot-indexed arrays with a 6-word `RegMask`
occupancy bitset. Out-of-table slots fall back to `overflow`, and external seed
zeros/shadowed rows are preserved in `extraRows` until overwritten. -/
structure FastStore where
  private table : SlotTable := default
  private values : Rows := .empty 0
  private occupied : RegMask := {}
  private overflow : Std.HashMap Slot RankedValue := {}
  private extraRows : Std.HashMap Slot (List RankedValue) := {}
  private nextRank : Nat := 0
  deriving Inhabited

def FastStore.empty (table : SlotTable := default) : FastStore :=
  { table
    values := .empty table.slots.size
    occupied := {}
    overflow := {}
    extraRows := {}
    nextRank := 0 }

def FastStore.ofStore (rows : Store) (table : SlotTable := default) : FastStore := Id.run do
  let mut regs : FastStore := { FastStore.empty table with nextRank := rows.length }
  let mut rank := regs.nextRank
  for (slot,value) in rows do
    rank := rank-1
    let row := RankedValue.mk rank value
    match table.indexOf? slot with
    | some idx =>
      if value == 0 || regs.occupied.testBit idx || regs.extraRows.contains slot then
        regs := {regs with extraRows := regs.extraRows.alter slot fun old => some (row::old.getD [])}
      else
        regs := {regs with
          values := regs.values.set idx row
          occupied := regs.occupied.setBit idx}
    | none =>
      if value == 0 || regs.overflow.contains slot || regs.extraRows.contains slot then
        regs := {regs with extraRows := regs.extraRows.alter slot fun old => some (row::old.getD [])}
      else
        regs := {regs with overflow := regs.overflow.insert slot row}
  return regs

@[inline] def FastStore.read (regs : FastStore) (slot : Slot) : Int :=
  match regs.table.indexOf? slot with
  | some idx => if regs.occupied.testBit idx then (regs.values.get idx).value else 0
  | none => (regs.overflow[slot]?.map (·.value)).getD 0

theorem _root_.Clannad.SlotTable.bitIndexOfCode_eq (t : SlotTable) (k : Slot) :
    t.bitIndexOfCode (slotCode k) = t.bitIndex k := by
  simp [SlotTable.bitIndexOfCode, SlotTable.bitIndex, SlotTable.indexOf?, slotCode]
  split <;> first | rfl | split <;> rfl

/-- The bit index encodes absent slots above the table. Check that boundary
before testing occupancy, including for sparse writes into gaps in the table. -/
@[inline] private def FastStore.readIndex (regs : FastStore) (slot : Slot) : Int :=
  let idx := regs.table.bitIndexOfCode (slotCode slot)
  if idx < regs.table.slots.size then
    if regs.occupied.testBit idx then (regs.values.get idx).value else 0
  else (regs.overflow[slot]?.map (·.value)).getD 0

@[csimp] theorem FastStore.read_eq_readIndex : FastStore.read = FastStore.readIndex := by
  funext r k
  unfold read readIndex
  rw [SlotTable.bitIndexOfCode_eq, SlotTable.bitIndex]
  cases e : r.table.indexOf? k with
  | none => simp; split <;> first | rfl | omega
  | some i => simp [(r.table.indexOf?_sound' e).choose]

/-- A graph and a search store can come from different slot tables. Only
use an index if the store itself confirms the destination. -/
@[inline] def resolveSlot (t : SlotTable) (s : Slot) (i : Nat) : Option Nat :=
  if h : i < t.slots.size then
    if t.slots[i] = s then some i else t.indexOf? s
  else t.indexOf? s

theorem resolveSlot_exact (t : SlotTable) (s : Slot) (i : Nat) :
    resolveSlot t s i = t.indexOf? s := by
  unfold resolveSlot
  split <;> try rfl
  split <;> try rfl
  subst s
  exact (t.indexOf?_complete' ⟨i,by assumption⟩).symm

@[inline] private def FastStore.writeAt (regs : FastStore) (slot : Slot) (value : Int) (index : Option Nat) : FastStore :=
  let extraRows := if regs.extraRows.isEmpty then regs.extraRows else regs.extraRows.erase slot
  match index with
  | some idx =>
    if value == 0 then
      { regs with occupied := regs.occupied.clearBit idx, extraRows, nextRank := regs.nextRank + 1 }
    else
      { regs with
        values := regs.values.set idx ⟨regs.nextRank,value⟩
        occupied := regs.occupied.setBit idx
        extraRows
        nextRank := regs.nextRank + 1 }
  | none =>
    let overflow := if value == 0 then regs.overflow.erase slot else regs.overflow.insert slot ⟨regs.nextRank, value⟩
    { regs with overflow, extraRows, nextRank := regs.nextRank + 1 }

@[inline] def FastStore.write (regs : FastStore) (slot : Slot) (value : Int) : FastStore :=
  regs.writeAt slot value (regs.table.indexOf? slot)

def FastStore.writeHint (regs : FastStore) (slot : Slot) (i : Nat) (value : Int) : FastStore :=
  regs.writeAt slot value (resolveSlot regs.table slot i)

theorem FastStore.writeHint_eq (r : FastStore) (s : Slot) (i : Nat) (v : Int) :
    r.writeHint s i v = r.write s v := by
  simp only [writeHint, resolveSlot_exact, write]

@[inline] private def FastStore.persistent (regs : FastStore) : FastStore :=
  { regs with
    occupied := regs.occupied.and regs.table.persistentMask
    overflow := if regs.overflow.isEmpty then regs.overflow else regs.overflow.filter (fun slot _ => slot.bank == .g)
    extraRows := if regs.extraRows.isEmpty then regs.extraRows else regs.extraRows.filter (fun slot _ => slot.bank == .g) }

/-- For long traces sort scalar keys, not a linked list of register rows.
Ranks are distinct across active rows and indices are below the table width. -/
def rankKey (width rank idx : Nat) := rank * width + idx

theorem rankKey_slot (w r i : Nat) (h : i < w) : rankKey w r i % w = i := by
  simp [rankKey, Nat.mul_comm r w, Nat.add_mod, Nat.mod_eq_of_lt h]

theorem rankKey_lt (w r i s j : Nat) (h : i < w) (hrs : r < s) :
    rankKey w r i < rankKey w s j := by
  have le := Nat.mul_le_mul_right w hrs
  rw [Nat.succ_mul] at le
  unfold rankKey; omega

def FastStore.toStore (regs : FastStore) : Store := Id.run do
  -- Ranks are unique and increase on every write. Scatter dense indices
  -- by rank when the scratch space fits within one register file.
  let size := regs.table.slots.size
  if regs.overflow.isEmpty && regs.extraRows.isEmpty && regs.nextRank ≤ size then
    let order := regs.occupied.foldBits (Array.mkArray regs.nextRank size) fun order i =>
      order.set! (regs.values.get i).rank i
    let mut store := []
    for i in order do
      if h : i < size then store := (regs.table.slots[i], (regs.values.get i).value) :: store
    return store
  if regs.overflow.isEmpty && regs.extraRows.isEmpty then
    let keys := regs.occupied.foldBits #[] fun keys i =>
      keys.push (rankKey size (regs.values.get i).rank i)
    let mut store := []
    for key in keys.qsort (· < ·) do
      let i := key % size
      store := (regs.table.slots[i]!, (regs.values.get i).value) :: store
    return store
  let mut rows : List (Slot × RankedValue) :=
    regs.occupied.foldBits [] (fun acc i =>
      (regs.table.slots[i]!, regs.values.get i) :: acc)
  if !regs.overflow.isEmpty then
    for (slot, row) in regs.overflow do
      rows := (slot, row) :: rows
  if !regs.extraRows.isEmpty then
    for (slot, extra) in regs.extraRows do
      for row in extra do rows := (slot, row) :: rows
  return (rows.mergeSort (fun x y => x.2.rank ≥ y.2.rank)).map fun (slot, row) => (slot, row.value)

/-- Order-independent register hash that agrees with `Store.regHash` on `regs.toStore`
without sorting the register map. -/
def FastStore.regHash (regs : FastStore) : UInt64 := Id.run do
  let mut h : UInt64 :=
    regs.occupied.foldBits (0 : UInt64) (fun acc i =>
      acc + mixHash regs.table.slotHashes[i]! (hash (regs.values.get i).value))
  if !regs.overflow.isEmpty then
    for (slot, row) in regs.overflow do
      h := h + mixHash (hash slot) (hash row.value)
  if !regs.extraRows.isEmpty then
    for (slot, extra) in regs.extraRows do
      for row in extra do
        h := h + mixHash (hash slot) (hash row.value)
  return h

def _root_.Clannad.Store.regHash (rows : Store) : UInt64 :=
  rows.foldl (fun h (slot,value) => h + mixHash (hash slot) (hash value)) 0

/-- Exact `regs.toStore == rows` check without sorting when `extraRows` is empty.
Distinct write ranks ensure strictly descending ranks along `rows` uniquely match `toStore`. -/
def FastStore.eqStore (regs : FastStore) (rows : Store) : Bool := Id.run do
  unless regs.extraRows.isEmpty do
    return regs.toStore == rows
  if regs.occupied.popcount + regs.overflow.size != rows.length then return false
  let mut prevRank : Option Nat := none
  for (slot,val) in rows do
    let rv? : Option (Int × Nat) :=
      match regs.table.indexOf? slot with
      | some idx => if regs.occupied.testBit idx then some ((regs.values.get idx).value, (regs.values.get idx).rank) else none
      | none => regs.overflow[slot]?.map (fun rv => (rv.value, rv.rank))
    let some (v, r) := rv? | return false
    if v != val then return false
    if let some prev := prevRank then
      if !(prev > r) then return false
    prevRank := some r
  return true

def slotCode (r : Slot) : Nat :=
  Clannad.slotCode r

/-- Overflow and shadowed seed rows use the same stable ordering in
both mask representations. -/
private def FastStore.finishProjection (regs : FastStore) (includeSlot : Slot → Bool)
    (dense : List (Nat × RankedValue)) : List (Nat × Int) := Id.run do
  let mut key := dense
  for (slot, row) in regs.overflow do
    if includeSlot slot then key := (slotCode slot, row) :: key
  for (slot, extra) in regs.extraRows do
    if includeSlot slot then
      for row in extra do key := (slotCode slot, row) :: key
  let ordered := key.mergeSort fun (a,x) (b,y) => a < b || (a == b && x.rank ≥ y.rank)
  return ordered.map fun (code,row) => (code,row.value)

/-- Project live registers under a dense `RegMask` (indexed by `regs.table`).
When `overflow` and `extraRows` are empty (all ordinary search states), scans
set bits of `mask &&& occupied` in ascending slot order with zero sorting. -/
def FastStore.projectMask (regs : FastStore) (mask : RegMask) : List (Nat × Int) := Id.run do
  if mask.isZero then return []
  if regs.overflow.isEmpty && regs.extraRows.isEmpty then
    let live := mask.and regs.occupied
    if live.isZero then return []
    let rev := live.foldBits ([] : List (Nat × Int)) (fun acc i =>
      (regs.table.codes[i]!, (regs.values.get i).value) :: acc)
    return rev.reverse
  let key : List (Nat × RankedValue) :=
    (mask.and regs.occupied).foldBits [] (fun acc i =>
      (regs.table.codes[i]!, regs.values.get i) :: acc)
  return regs.finishProjection (fun slot => mask.testBit (regs.table.bitIndex slot)) key

/-- Check whether two `FastStore`s agree on all registers present in `mask` (indexed by `table`). -/
def FastStore.changedOnMask (a b : FastStore) (mask : RegMask) : Bool := Id.run do
  if mask.isZero then return false
  let active := mask.and (a.occupied.or b.occupied)
  if !active.isZero then
    let diff := active.foldBits false (fun acc i =>
      if acc then true else
      let va := if a.occupied.testBit i then (a.values.get i).value else 0
      let vb := if b.occupied.testBit i then (b.values.get i).value else 0
      va != vb)
    if diff then return true
  if !a.overflow.isEmpty then
    for (slot, rv) in a.overflow do
      if mask.testBit (a.table.bitIndex slot) && b.read slot != rv.value then return true
  if !b.overflow.isEmpty then
    for (slot, rv) in b.overflow do
      if mask.testBit (b.table.bitIndex slot) && a.read slot != rv.value then return true
  return false

/-- A slice can mention many registers absent from a particular path. Visit
only stored rows, retaining original row order within each live register. -/
def FastStore.project (regs : FastStore) (mask : Nat) : List (Nat × Int) := Id.run do
  if mask == 0 then return []
  let key : List (Nat × RankedValue) :=
    regs.occupied.foldBits [] (fun acc i =>
      let code := regs.table.codes[i]!
      if mask.testBit code then (code, regs.values.get i) :: acc else acc)
  return regs.finishProjection (fun slot => mask.testBit (slotCode slot)) key

-- Evaluate the right operand only when needed. Coverage still visits
-- each atomic predicate independently in guardBitsBy.
def FastStore.eval (regs : FastStore) : Expr → Int
  | .lit n => n
  | .read slot => regs.read slot
  | .bin op a b =>
    let x := regs.eval a
    match op with
    | .add => x + regs.eval b
    | .sub => x - regs.eval b
    | .mul => x * regs.eval b
    | .eq => truth (x == regs.eval b)
    | .ne => truth (x != regs.eval b)
    | .lt => truth (x < regs.eval b)
    | .le => truth (x ≤ regs.eval b)
    | .gt => truth (x > regs.eval b)
    | .ge => truth (x ≥ regs.eval b)
    | .and => truth (x != 0 && regs.eval b != 0)
    | .or => truth (x != 0 || regs.eval b != 0)

/-- Dense slot indices are unique. Out-of-table slots use the sparse map. -/
theorem FastStore.read_write (r : FastStore) (size : r.values.size = r.table.slots.size)
    (k : Slot) (v : Int) (j : Slot) :
    (r.write k v).read j = if j = k then v else r.read j := by
  unfold FastStore.write FastStore.writeAt
  cases hk : r.table.indexOf? k <;> cases hj : r.table.indexOf? j <;>
    by_cases hv : v = 0 <;> simp [FastStore.read, hj, hv, RegMask.testBit_clearBit,
      RegMask.testBit_setBit, Std.HashMap.getElem?_erase, Std.HashMap.getElem?_insert]
  all_goals by_cases h : j = k <;> simp_all [eq_comm (a := k) (b := j)]
  case pos a b => simp [Rows.get_set _ _ _ _ (show b < r.values.size by rw [size]; exact (r.table.indexOf?_sound' hk).choose)]
  all_goals rename_i a b
  all_goals have ne : a ≠ b := fun eq => h (by
    subst b
    exact (r.table.indexOf?_sound' hj).choose_spec.symm.trans (r.table.indexOf?_sound' hk).choose_spec)
  all_goals simp [ne, Rows.get_set _ _ _ _ (show b < r.values.size by rw [size]; exact (r.table.indexOf?_sound' hj).choose)]

def FastStore.Models (r : FastStore) (s : Store) : Prop :=
  r.values.size = r.table.slots.size ∧ ∀ slot, r.read slot = s.read slot

theorem FastStore.Models.write {r : FastStore} {s : Store} (h : r.Models s) (k : Slot) (v : Int) :
    (r.write k v).Models (s.write k v) := by
  refine ⟨?_, fun slot => by simp [FastStore.read_write r h.1, h.2, Store.read_write]⟩
  unfold FastStore.write FastStore.writeAt; cases r.table.indexOf? k <;> by_cases z : v = 0 <;> simp [z, Rows.set, h.1]

theorem FastStore.Models.eval {r : FastStore} {s : Store} (h : r.Models s) (e : Expr) :
    r.eval e = e.eval s := by
  induction e <;> simp_all only [FastStore.eval, Expr.eval, h.2]
  case bin op _ _ _ _ => cases op <;> rfl

structure FastState where
  cursor : Option Cursor := none
  stack : List Cursor := []
  regs : FastStore := {}
  syscomEnabled : Bool := true
  names : NameMode := .steamDefault
  deriving Inhabited

def FastState.empty (table : SlotTable := default) (names : NameMode := .steamDefault) : FastState :=
  { regs := FastStore.empty table, names }

def FastState.ofState (s : State) (table : SlotTable := default) : FastState :=
  ⟨s.cursor,s.stack,FastStore.ofStore s.regs table,s.syscomEnabled,s.names⟩

def FastState.toState (s : FastState) : State :=
  ⟨s.cursor,s.stack,s.regs.toStore,s.syscomEnabled,s.names⟩

def FastState.eqState (s : FastState) (st : State) : Bool :=
  s.cursor == st.cursor && s.stack == st.stack &&
    s.syscomEnabled == st.syscomEnabled && s.names == st.names &&
    s.regs.eqStore st.regs

def FastState.stateHash (s : FastState) : UInt64 :=
  mixHash (hash s.cursor) <| mixHash (hash s.stack) <|
    mixHash (hash s.syscomEnabled) <| mixHash (hash s.names) s.regs.regHash

def _root_.Clannad.State.stateHash (s : State) : UInt64 :=
  mixHash (hash s.cursor) <| mixHash (hash s.stack) <|
    mixHash (hash s.syscomEnabled) <| mixHash (hash s.names) s.regs.regHash

def FastState.matches (s : FastState) (o : Observation) (a : Action) : Bool :=
  s.cursor == some o.cursor && a != .interrupt && o.action.all (· == a) &&
    o.branch.all (fun (e,taken) => (s.regs.eval e != 0) == taken) &&
    o.scope.all (fun (e,taken) => (s.regs.eval e != 0) == taken)

private def FastState.title (s : FastState) (p : Program) : FastState :=
  let regs := p.promotions.foldl (fun regs rule =>
    if regs.eval rule.guard != 0 then regs.write p.mode rule.mode else regs) s.regs.persistent
  {regs,names := s.names}

def FastState.enter (s : FastState) (p : Program) (i : Nat) : Option FastState := do
  guard s.cursor.isNone
  let entry ← p.entries[i]?
  guard (s.regs.eval entry.guard != 0)
  return {cursor := some ⟨entry.scene,0⟩,regs := s.regs.persistent,names := s.names}

/-- An assignment is total. Pass ownership of the dense arrays to the write
after observing the old value, without keeping a rollback snapshot. -/
@[inline] private def FastState.writeNext (s : FastState) (pos : Cursor) (slot : Slot) (value : Int) : FastState :=
  {s with cursor := some {pos with pc := pos.pc+1}, regs := s.regs.write slot value}

/-- Execute a fetched instruction on search registers. Evidence returned to callers
is still checked by the ordinary list-store semantics. -/
def FastState.execute (s : FastState) (p : Program) (pos : Cursor) (op : Op) (a : Action) : Option FastState := do
  match op,a with
  | .set slot expr,.advance => return s.writeNext pos slot (s.regs.eval expr)
  | .test expr pc,.advance =>
    return {s with cursor := some {pos with pc := if s.regs.eval expr != 0 then pos.pc+1 else pc}}
  | .go pc,.advance => return {s with cursor := some {pos with pc}}
  | .jump id pc,.advance => return {s with cursor := some ⟨id,pc⟩}
  | .call id pc,.advance => return {s with cursor := some ⟨id,pc⟩,stack := {pos with pc := pos.pc+1}::s.stack}
  | .ret,.advance => match s.stack with
    | [] => return s.title p
    | dest::rest => return {s with cursor := some dest,stack := rest}
  | .returnmenu,.advance => return s.title p
  | .nar _,.interrupt | .menu ..,.interrupt => guard s.syscomEnabled; return s.title p
  | .menu slot options,.choose i => guard (i < options.size); return s.writeNext pos slot i
  | .syscom on,.advance => return {s with cursor := some {pos with pc := pos.pc+1}, syscomEnabled := on}
  | .nar _,.advance | .event _,.advance => return {s with cursor := some {pos with pc := pos.pc+1}}
  | .dialog slot,.answer b => return s.writeNext pos slot (truth b)
  | .nameCheck slot i defaultValue,.advance =>
    match s.names with
    | .steamDefault => return s.writeNext pos slot (truth defaultValue)
    | .custom profile => return s.writeNext pos slot (truth ((← p.nameProfiles[profile]?).testBit i))
  | _,_ => none

end Clannad.Solver
