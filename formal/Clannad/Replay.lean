import Clannad.Semantics

namespace Clannad

structure Witness where
  start : State
  actions : List Action
  target : State

def replay (p : Program) (s : State) : List Action → Option State
  | [] => some s
  | a :: rest => (transition p s a).bind (replay p · rest)

theorem Code.narrations_fetch {code : Code} {i pc : Nat} (h : i < code.narrations pc) :
    ∃ line serial, code.fetch (pc+i) = some ⟨line,.nar (some serial)⟩ := by
  induction code generalizing pc with
  | flat => contradiction
  | narration n _ _ =>
    simp only [Code.narrations] at h
    simp [Code.fetch,show pc+i < n by omega]
  | branch k l r il ir =>
    simp only [Code.narrations] at h
    split at h
    · simp only [Nat.lt_min] at h
      simpa [Code.fetch,show pc+i < k by omega] using il h.2
    · simpa [Code.fetch,show ¬pc+i < k by omega,show pc+i-k = pc-k+i by omega] using ir h

theorem replay_append (p : Program) (s : State) (left right : List Action) :
    replay p s (left ++ right) = (replay p s left).bind (fun t => replay p t right) := by
  induction left generalizing s with
  | nil => rfl
  | cons a tl ih =>
    cases e : transition p s a <;> simp [replay,e,ih]

theorem narration_steps {p : Program} {code : Code} {sid : Nat} {s : State} {pc n : Nat}
    (loc : ∀ pc, p.fetch ⟨sid,pc⟩ = code.fetch pc)
    (cur : s.cursor = some ⟨sid,pc⟩) (room : n ≤ code.narrations pc) :
    replay p s (List.replicate n .advance) = some {s with cursor := some ⟨sid,pc+n⟩} := by
  induction n with
  | zero => cases s; simp_all [replay]
  | succ n ih =>
    rw [List.replicate_succ',replay_append,ih (by omega)]
    obtain ⟨line,serial,ins⟩ := Code.narrations_fetch (i := n) (pc := pc) (by omega : n < code.narrations pc)
    simp [replay,transition,loc,ins,execute,Nat.add_assoc]

/-- Bound a fast-forward by the actual packed leaf at the indexed scene and PC. -/
def Program.narrationRoom (p : Program) (pos : Cursor) : Nat :=
  ((p.findScene? pos.scene).map (fun sc => sc.stream.narrations pos.pc)).getD 0

private def Program.narrationRoomFlat (p : Program) (pos : Cursor) : Nat :=
  match p.sceneTable.findFlat? pos.scene with
  | none => 0
  | some fs => fs.narrationAt pos.pc

@[csimp] theorem Program.narrationRoom_eq_narrationRoomFlat :
    Program.narrationRoom = Program.narrationRoomFlat := by
  funext p pos
  unfold Program.narrationRoom Program.narrationRoomFlat
  have h1 := p.sceneTable.lookup_eq_find pos.scene
  have h2 := p.sceneTable.findFlat?_eq_find pos.scene
  change p.findScene? pos.scene = p.sceneList.find? (·.id == pos.scene) at h1
  change (p.sceneTable.findFlat? pos.scene).map (·.scene) = p.sceneList.find? (·.id == pos.scene) at h2
  rw [h1, ← h2]
  cases h : p.sceneTable.findFlat? pos.scene with
  | none => rfl
  | some fs =>
    simp only [Option.map_some', Option.getD_some, FlatScene.narrationAt]
    exact (fs.narrations_eq pos.pc).symm

def State.afterNarrations (s : State) (pos : Cursor) (n : Nat) : State :=
  {s with cursor := some {pos with pc := pos.pc+n}}

@[simp] theorem State.afterNarrations_zero {s : State} {pos : Cursor}
    (cur : s.cursor = some pos) : s.afterNarrations pos 0 = s := by
  cases s
  simp only [State.afterNarrations, Nat.add_zero, State.mk.injEq, and_true, true_and]
  exact cur.symm

theorem replay_narrations {s : State} {pos : Cursor} {n : Nat} {p : Program}
    (cur : s.cursor = some pos) (room : n ≤ p.narrationRoom pos) :
    replay p s (List.replicate n .advance) = some (s.afterNarrations pos n) := by
  cases h : p.findScene? pos.scene with
  | none =>
    simp only [Program.narrationRoom, h, Option.map_none', Option.getD_none, Nat.le_zero] at room
    subst n
    simp only [List.replicate_zero, replay, State.afterNarrations_zero cur]
  | some sc =>
    have found := p.sceneTable.lookup_eq_find pos.scene
    change p.findScene? pos.scene = _ at found
    have loc : ∀ pc, p.fetch ⟨pos.scene,pc⟩ = sc.stream.fetch pc := by
      intro pc
      simp [Program.fetch,Program.sceneList,← found,h]
    exact narration_steps loc cur (by simpa [Program.narrationRoom,h] using room)

/-! ### Kernel-verified dense array-backed replay store and state -/

abbrev RankedRow := Nat × Slot × Int

private def insertRanked (row : RankedRow) : List RankedRow → List RankedRow
  | [] => [row]
  | hd :: tl => if row.1 > hd.1 then row :: hd :: tl else hd :: insertRanked row tl

private theorem mem_insertRanked (row x : RankedRow) (xs : List RankedRow) :
    x ∈ insertRanked row xs ↔ x = row ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertRanked]
  | cons hd tl ih =>
    simp only [insertRanked]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | hm; simp; simp; simp [hm],
             fun h => by rcases h with rfl | rfl | hm; simp; simp; simp [hm]⟩

private theorem pairwise_insertRanked {row : RankedRow} {xs : List RankedRow}
    (hp : xs.Pairwise (fun a b => a.1 > b.1)) (hne : ∀ y ∈ xs, row.1 ≠ y.1) :
    (insertRanked row xs).Pairwise (fun a b => a.1 > b.1) := by
  induction xs with
  | nil => simp [insertRanked]
  | cons hd tl ih =>
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hp
    simp only [insertRanked]
    split
    · rename_i hgt
      apply List.pairwise_cons.mpr
      refine ⟨?_, List.pairwise_cons.mpr ⟨hhd, htl⟩⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl heq => subst heq; exact hgt
      | inr hmem => have := hhd y hmem; omega
    · rename_i hle
      have hne_hd : row.1 ≠ hd.1 := hne hd (List.mem_cons_self ..)
      have hhd_gt : hd.1 > row.1 := by omega
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih htl (fun y hy => hne y (List.mem_cons_of_mem hd hy))⟩
      intro y hy
      rw [mem_insertRanked] at hy
      cases hy with
      | inl heq => subst heq; exact hhd_gt
      | inr hmem => exact hhd y hmem

private theorem eq_of_pairwise_gt_of_mem_iff {l1 l2 : List RankedRow}
    (h1 : l1.Pairwise (fun a b => a.1 > b.1))
    (h2 : l2.Pairwise (fun a b => a.1 > b.1))
    (hmem : ∀ x, x ∈ l1 ↔ x ∈ l2) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b t2 =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a t1 ih =>
    cases l2 with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b t2 =>
      obtain ⟨ha, ht1⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb, ht2⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        have ha2 := (hmem a).mp (List.mem_cons_self ..)
        have hb1 := (hmem b).mpr (List.mem_cons_self ..)
        cases List.mem_cons.mp ha2 with
        | inl e => exact e
        | inr ha_t2 =>
          cases List.mem_cons.mp hb1 with
          | inl e => exact e.symm
          | inr hb_t1 =>
            have := hb a ha_t2
            have := ha b hb_t1
            omega
      subst hab
      congr 1
      apply ih ht1 ht2
      intro x
      constructor
      · intro hx
        have hgt := ha x hx
        have hx2 := (hmem x).mp (List.mem_cons_of_mem a hx)
        cases List.mem_cons.mp hx2 with
        | inl e => subst e; omega
        | inr h => exact h
      · intro hx
        have hgt := hb x hx
        have hx1 := (hmem x).mpr (List.mem_cons_of_mem a hx)
        cases List.mem_cons.mp hx1 with
        | inl e => subst e; omega
        | inr h => exact h

private theorem lookup_eq_of_first_rank {rows : List RankedRow} {slot : Slot} {r : Nat} {v : Int}
    (hp : rows.Pairwise (fun a b => a.1 > b.1))
    (hmem : (r, slot, v) ∈ rows)
    (hmax : ∀ y ∈ rows, y.2.1 = slot → y.1 ≤ r) :
    (rows.map (·.2)).lookup slot = some v := by
  induction rows with
  | nil => simp at hmem
  | cons hd tl ih =>
    rcases hd with ⟨r', slot', v'⟩
    obtain ⟨hhd, htl⟩ := List.pairwise_cons.mp hp
    simp only [List.map_cons, List.lookup_cons]
    cases List.mem_cons.mp hmem with
    | inl heq =>
      injection heq with _ h2
      injection h2 with hs hv
      subst hs; subst hv
      simp
    | inr htl_mem =>
      have hgt : r' > r := hhd (r, slot, v) htl_mem
      have hne : slot ≠ slot' := fun eq => by
        have hle := hmax (r', slot', v') (List.mem_cons_self ..) eq.symm
        omega
      simp only [beq_false_of_ne hne]
      exact ih htl htl_mem (fun y hy => hmax y (List.mem_cons_of_mem (r', slot', v') hy))

private theorem lookup_eq_of_filter_slot {l1 l2 : List RankedRow} (slot : Slot)
    (h1 : l1.Pairwise (fun a b => a.1 > b.1))
    (h2 : l2.Pairwise (fun a b => a.1 > b.1))
    (hmem : ∀ x, (x ∈ l1 ∧ x.2.1 = slot) ↔ (x ∈ l2 ∧ x.2.1 = slot)) :
    (l1.map (·.2)).lookup slot = (l2.map (·.2)).lookup slot := by
  have hf : l1.filter (·.2.1 == slot) = l2.filter (·.2.1 == slot) := by
    apply eq_of_pairwise_gt_of_mem_iff (h1.filter _) (h2.filter _)
    intro x
    simp only [List.mem_filter, beq_iff_eq]
    exact hmem x
  have hlf : ∀ (l : List RankedRow), (l.map (·.2)).lookup slot = ((l.filter (·.2.1 == slot)).map (·.2)).lookup slot := by
    intro l
    induction l with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨r', slot', v'⟩
      simp only [List.map_cons, List.filter_cons]
      by_cases eq : slot' = slot
      · subst eq; simp [List.lookup_cons]
      · have hne1 : (slot' == slot) = false := beq_eq_false_iff_ne.mpr eq
        have hne2 : (slot == slot') = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
        simp [hne1, hne2, List.lookup_cons, ih]
  rw [hlf l1, hlf l2, hf]

/-- Array-backed register store for `@[csimp]` replay. Dense slots are stored in
flat `Array Int`/`Array Nat` indexed by `SlotTable`; shadowed/explicit-zero seed
rows and out-of-table slots are preserved in descending-rank `overflow`. -/
structure ArrStore where
  table : SlotTable
  values : Array Int
  ranks : Array Nat
  occupied : RegMask
  nextRank : Nat
  overflow : List RankedRow

namespace ArrStore

def Inv (as : ArrStore) (rows : List RankedRow) : Prop :=
  as.values.size = as.table.slots.size ∧
  as.ranks.size = as.table.slots.size ∧
  (∀ i, as.occupied.testBit i = true → i < as.table.slots.size) ∧
  rows.Pairwise (fun a b => a.1 > b.1) ∧
  (∀ x ∈ rows, x.1 < as.nextRank) ∧
  as.overflow.Pairwise (fun a b => a.1 > b.1) ∧
  (∀ x, x ∈ rows ↔
    (∃ (i : Fin as.table.slots.size), as.occupied.testBit i.val = true ∧
      x = (as.ranks[i.val]!, as.table.slots[i], as.values[i.val]!)) ∨
    x ∈ as.overflow) ∧
  (∀ (i : Fin as.table.slots.size), as.occupied.testBit i.val = true →
    ∀ y ∈ as.overflow, y.2.1 = as.table.slots[i] → as.ranks[i.val]! > y.1) ∧
  (∀ (i j : Fin as.table.slots.size), as.occupied.testBit i.val = true →
    as.occupied.testBit j.val = true → i ≠ j → as.ranks[i.val]! ≠ as.ranks[j.val]!) ∧
  (∀ (i : Fin as.table.slots.size), as.occupied.testBit i.val = true →
    ∀ y ∈ as.overflow, as.ranks[i.val]! ≠ y.1)

private def collectRankedGo (as : ArrStore) (i : Nat) (acc : List RankedRow) : List RankedRow :=
  if h : i < as.table.slots.size then
    let acc' :=
      if as.occupied.testBit i then
        insertRanked (as.ranks[i]!, as.table.slots[i], as.values[i]!) acc
      else acc
    collectRankedGo as (i + 1) acc'
  else acc
termination_by as.table.slots.size - i

def collectRanked (as : ArrStore) : List RankedRow :=
  collectRankedGo as 0 as.overflow

def toStore (as : ArrStore) : Store :=
  as.collectRanked.map (·.2)

private theorem collectRankedGo_spec {as : ArrStore} {rows : List RankedRow}
    (hinv : as.Inv rows) (i : Nat) (hi : i ≤ as.table.slots.size) (acc : List RankedRow)
    (haccP : acc.Pairwise (fun a b => a.1 > b.1))
    (haccM : ∀ x, x ∈ acc ↔
      (∃ (j : Fin as.table.slots.size), j.val < i ∧ as.occupied.testBit j.val = true ∧
        x = (as.ranks[j.val]!, as.table.slots[j], as.values[j.val]!)) ∨
      x ∈ as.overflow) :
    (collectRankedGo as i acc).Pairwise (fun a b => a.1 > b.1) ∧
    (∀ x, x ∈ collectRankedGo as i acc ↔
      (∃ (j : Fin as.table.slots.size), as.occupied.testBit j.val = true ∧
        x = (as.ranks[j.val]!, as.table.slots[j], as.values[j.val]!)) ∨
      x ∈ as.overflow) := by
  unfold collectRankedGo
  split
  · rename_i hlt
    have ⟨_, _, _, _, _, _, _, _, hdisj, hdisjOvf⟩ := hinv
    let fi : Fin as.table.slots.size := ⟨i, hlt⟩
    cases hbit : as.occupied.testBit i
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      apply collectRankedGo_spec hinv (i + 1) (by omega) acc haccP
      intro x
      rw [haccM]
      constructor
      · rintro (⟨j, hjlt, hjbit, hxeq⟩ | hovf)
        · exact Or.inl ⟨j, by omega, hjbit, hxeq⟩
        · exact Or.inr hovf
      · rintro (⟨j, hjlt, hjbit, hxeq⟩ | hovf)
        · have hjne : j.val ≠ i := fun e => by rw [e] at hjbit; simp [hbit] at hjbit
          exact Or.inl ⟨j, by omega, hjbit, hxeq⟩
        · exact Or.inr hovf
    · simp only [hbit, ↓reduceIte]
      have hne : ∀ y ∈ acc, as.ranks[i]! ≠ y.1 := by
        intro y hy
        rw [haccM] at hy
        rcases hy with ⟨j, hjlt, hjbit, rfl⟩ | hovf
        · exact hdisj fi j hbit hjbit (fun e => by have := congrArg Fin.val e; simp [fi] at this; omega)
        · exact hdisjOvf fi hbit y hovf
      have haccP' := @pairwise_insertRanked (as.ranks[i]!, as.table.slots[i], as.values[i]!) acc haccP hne
      apply collectRankedGo_spec hinv (i + 1) (by omega) _ haccP'
      intro x
      rw [mem_insertRanked, haccM]
      constructor
      · rintro (rfl | ⟨j, hjlt, hjbit, hxeq⟩ | hovf)
        · exact Or.inl ⟨fi, Nat.lt_succ_self i, hbit, rfl⟩
        · exact Or.inl ⟨j, by omega, hjbit, hxeq⟩
        · exact Or.inr hovf
      · rintro (⟨j, hjlt, hjbit, hxeq⟩ | hovf)
        · by_cases hjeq : j.val = i
          · have hfj : j = fi := Fin.ext hjeq
            subst hfj
            exact Or.inl hxeq
          · exact Or.inr (Or.inl ⟨j, by omega, hjbit, hxeq⟩)
        · exact Or.inr (Or.inr hovf)
  · have heq : i = as.table.slots.size := by omega
    subst heq
    refine ⟨haccP, ?_⟩
    intro x
    rw [haccM]
    constructor
    · rintro (⟨j, _, hjbit, hxeq⟩ | hovf)
      · exact Or.inl ⟨j, hjbit, hxeq⟩
      · exact Or.inr hovf
    · rintro (⟨j, hjbit, hxeq⟩ | hovf)
      · exact Or.inl ⟨j, j.isLt, hjbit, hxeq⟩
      · exact Or.inr hovf
termination_by as.table.slots.size - i

theorem collectRanked_eq {as : ArrStore} {rows : List RankedRow} (hinv : as.Inv rows) :
    as.collectRanked = rows := by
  have ⟨hP, hM⟩ := collectRankedGo_spec hinv 0 (Nat.zero_le _) as.overflow hinv.2.2.2.2.2.1
    (fun x => by simp)
  exact eq_of_pairwise_gt_of_mem_iff hP hinv.2.2.2.1 (fun x => (hM x).trans (hinv.2.2.2.2.2.2.1 x).symm)

theorem toStore_eq {as : ArrStore} {rows : List RankedRow} (hinv : as.Inv rows) :
    as.toStore = rows.map (·.2) := by
  rw [toStore, collectRanked_eq hinv]

@[inline] def read (as : ArrStore) (slot : Slot) : Int :=
  match as.table.indexOf? slot with
  | some idx =>
    if as.occupied.testBit idx then as.values[idx]!
    else if as.overflow.isEmpty then 0
    else ((as.overflow.find? (·.2.1 == slot)).map (·.2.2)).getD 0
  | none =>
    if as.overflow.isEmpty then 0
    else ((as.overflow.find? (·.2.1 == slot)).map (·.2.2)).getD 0

private theorem find?_map_eq_lookup (xs : List RankedRow) (slot : Slot) :
    ((xs.find? (·.2.1 == slot)).map (·.2.2)) = (xs.map (·.2)).lookup slot := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r', slot', v'⟩
    simp only [List.find?, List.map_cons, List.lookup_cons]
    by_cases eq : slot' = slot
    · subst eq; simp
    · have h1 : (slot' == slot) = false := beq_eq_false_iff_ne.mpr eq
      have h2 : (slot == slot') = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simp [h1, h2, ih]

theorem read_eq {as : ArrStore} {rows : List RankedRow} (hinv : as.Inv rows) (slot : Slot) :
    as.read slot = Store.read (rows.map (·.2)) slot := by
  obtain ⟨_, _, _, hrowsP, _, hovfP, hpart, hdom, _, _⟩ := hinv
  unfold read Store.read
  cases hidx : as.table.indexOf? slot with
  | some idx =>
    obtain ⟨hlt, hslot⟩ := as.table.indexOf?_sound' hidx
    let fi : Fin as.table.slots.size := ⟨idx, hlt⟩
    have hslot' : as.table.slots[fi] = slot := hslot
    cases hbit : as.occupied.testBit idx
    · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
      have hlk : (rows.map (·.2)).lookup slot = (as.overflow.map (·.2)).lookup slot := by
        apply lookup_eq_of_filter_slot slot hrowsP hovfP
        intro x
        constructor
        · rintro ⟨hx, hxs⟩
          rw [hpart] at hx
          rcases hx with ⟨j, hjbit, rfl⟩ | hovf
          · have hj : j = fi := as.table.slots_inj (hxs.trans hslot'.symm)
            subst hj
            simp [fi, hbit] at hjbit
          · exact ⟨hovf, hxs⟩
        · rintro ⟨hovf, hxs⟩
          exact ⟨(hpart x).mpr (Or.inr hovf), hxs⟩
      rw [hlk, ← find?_map_eq_lookup]
      cases hovf : as.overflow with
      | nil => rfl
      | cons _ _ => rfl
    · simp only [hbit, ↓reduceIte]
      have hmem : (as.ranks[idx]!, slot, as.values[idx]!) ∈ rows :=
        (hpart _).mpr (Or.inl ⟨fi, hbit, by simp [fi, hslot']⟩)
      have hmax : ∀ y ∈ rows, y.2.1 = slot → y.1 ≤ as.ranks[idx]! := by
        intro y hy hys
        rw [hpart] at hy
        rcases hy with ⟨j, hjbit, rfl⟩ | hovf
        · have hj : j = fi := as.table.slots_inj (hys.trans hslot'.symm)
          subst hj
          exact Nat.le_refl _
        · have hgt := hdom fi hbit y hovf (hys.trans hslot'.symm)
          dsimp only [fi] at hgt
          omega
      rw [lookup_eq_of_first_rank hrowsP hmem hmax]
      rfl
  | none =>
    have hlk : (rows.map (·.2)).lookup slot = (as.overflow.map (·.2)).lookup slot := by
      apply lookup_eq_of_filter_slot slot hrowsP hovfP
      intro x
      constructor
      · rintro ⟨hx, hxs⟩
        rw [hpart] at hx
        rcases hx with ⟨j, _, rfl⟩ | hovf
        · have hc := as.table.indexOf?_complete' j
          dsimp only at hxs
          rw [hxs, hidx] at hc
          contradiction
        · exact ⟨hovf, hxs⟩
      · rintro ⟨hovf, hxs⟩
        exact ⟨(hpart x).mpr (Or.inr hovf), hxs⟩
    rw [hlk, ← find?_map_eq_lookup]
    cases hovf : as.overflow with
    | nil => rfl
    | cons _ _ => rfl

def eval (as : ArrStore) : Expr → Int
  | .lit n => n
  | .read r => as.read r
  | .bin op a b =>
    let x := as.eval a
    let y := as.eval b
    match op with
    | .add => x + y
    | .sub => x - y
    | .mul => x * y
    | .eq => truth (x == y)
    | .ne => truth (x != y)
    | .lt => truth (x < y)
    | .le => truth (x ≤ y)
    | .gt => truth (x > y)
    | .ge => truth (x ≥ y)
    | .and => truth (x != 0 && y != 0)
    | .or => truth (x != 0 || y != 0)

theorem eval_eq {as : ArrStore} {rows : List RankedRow} (hinv : as.Inv rows) (e : Expr) :
    as.eval e = e.eval (rows.map (·.2)) := by
  induction e with
  | lit n => rfl
  | read r => exact read_eq hinv r
  | bin op a b iha ihb => cases op <;> simp only [eval, Expr.eval, iha, ihb]

@[inline] def write (as : ArrStore) (slot : Slot) (val : Int) : ArrStore :=
  let ovf := if as.overflow.isEmpty then [] else as.overflow.filter (·.2.1 != slot)
  match as.table.indexOf? slot with
  | some idx =>
    if val == 0 then
      { as with occupied := as.occupied.clearBit idx, nextRank := as.nextRank + 1, overflow := ovf }
    else
      { as with
        values := as.values.set! idx val
        ranks := as.ranks.set! idx as.nextRank
        occupied := as.occupied.setBit idx
        nextRank := as.nextRank + 1
        overflow := ovf }
  | none =>
    let ovf' := if val == 0 then ovf else (as.nextRank, slot, val) :: ovf
    { as with nextRank := as.nextRank + 1, overflow := ovf' }

private theorem array_getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have h1 : (a.set! i v).size = a.size := by simp [Array.set!]
  rw [getElem!_pos _ j (by rw [h1]; exact hj), getElem!_pos a j hj]
  by_cases hi : i < a.size
  · by_cases heq : i = j
    · subst heq
      simp [Array.set!, hi]
    · simp [Array.set!, hi, Array.getElem_set, heq]
  · have hne : i ≠ j := fun e => hi (e ▸ hj)
    simp [Array.set!, hi, hne]

private theorem map_filter_slot (rows : List RankedRow) (slot : Slot) :
    (rows.filter (·.2.1 != slot)).map (·.2) = (rows.map (·.2)).filter (·.1 != slot) := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons]
    cases h : (hd.2.1 != slot) <;> simp [h, ih]

private theorem map_filter_persistent (rows : List RankedRow) :
    (rows.filter (·.2.1.bank == .g)).map (·.2) = (rows.map (·.2)).filter (·.1.bank == .g) := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.map_cons]
    cases h : (hd.2.1.bank == .g) <;> simp [h, ih]

theorem write_inv {as : ArrStore} {rows : List RankedRow} (hinv : as.Inv rows)
    (slot : Slot) (val : Int) :
    ∃ rows', (as.write slot val).Inv rows' ∧ rows'.map (·.2) = Store.write (rows.map (·.2)) slot val := by
  obtain ⟨hval, hrank, hocc, hrowsP, hbound, hovfP, hpart, hdom, hdisj, hdisjOvf⟩ := hinv
  let rest := rows.filter (·.2.1 != slot)
  have hrestP : rest.Pairwise (fun a b => a.1 > b.1) := hrowsP.filter _
  have hrestMap : rest.map (·.2) = (rows.map (·.2)).filter (·.1 != slot) := map_filter_slot rows slot
  have hovfEq : (if as.overflow.isEmpty then [] else as.overflow.filter (·.2.1 != slot)) =
      as.overflow.filter (·.2.1 != slot) := by
    cases as.overflow <;> rfl
  unfold write
  rw [hovfEq]
  cases hidx : as.table.indexOf? slot with
  | some idx =>
    obtain ⟨hlt, hslot⟩ := as.table.indexOf?_sound' hidx
    let fi : Fin as.table.slots.size := ⟨idx, hlt⟩
    have hslot' : as.table.slots[fi] = slot := hslot
    cases hv : (val == 0)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(as.nextRank, slot, val) :: rest, ?_, ?_⟩
      · dsimp only [Inv]
        refine ⟨by simp [Array.set!, hval, hlt], by simp [Array.set!, hrank, hlt], ?_, ?_, ?_,
          hovfP.filter _, ?_, ?_, ?_, ?_⟩
        · intro i hbit
          rw [RegMask.testBit_setBit] at hbit
          cases h : (idx == i)
          · simp only [h, Bool.false_or] at hbit; exact hocc i hbit
          · have := eq_of_beq h; omega
        · apply List.pairwise_cons.mpr
          refine ⟨fun y hy => ?_, hrestP⟩
          exact hbound y (List.mem_filter.mp hy).1
        · intro x hx
          cases List.mem_cons.mp hx with
          | inl heq => subst heq; omega
          | inr hmem => have := hbound x (List.mem_filter.mp hmem).1; omega
        · intro x
          simp only [List.mem_cons, rest, List.mem_filter, bne_iff_ne]
          constructor
          · rintro (rfl | ⟨hx, hxne⟩)
            · left
              refine ⟨fi, ?_, ?_⟩
              · rw [RegMask.testBit_setBit]; simp [fi]
              · rw [array_getElem!_set! as.ranks idx idx as.nextRank (by omega),
                    array_getElem!_set! as.values idx idx val (by omega)]
                simp [fi, hslot']
            · rw [hpart] at hx
              rcases hx with ⟨j, hjbit, rfl⟩ | hovf
              · left
                have hjne : j ≠ fi := fun e => by subst e; exact hxne hslot'
                have hne : idx ≠ j.val := fun e => hjne (Fin.ext e.symm)
                refine ⟨j, ?_, ?_⟩
                · rw [RegMask.testBit_setBit, hjbit, Bool.or_true]
                · rw [array_getElem!_set! as.ranks idx j.val as.nextRank (by have := j.isLt; omega),
                      array_getElem!_set! as.values idx j.val val (by have := j.isLt; omega)]
                  simp [hne]
              · exact Or.inr ⟨hovf, hxne⟩
          · rintro (⟨j, hjbit, rfl⟩ | ⟨hovf, hxne⟩)
            · by_cases hjeq : j = fi
              · subst hjeq
                left
                rw [array_getElem!_set! as.ranks idx idx as.nextRank (by omega),
                    array_getElem!_set! as.values idx idx val (by omega)]
                simp [fi, hslot']
              · right
                have hne : idx ≠ j.val := fun e => hjeq (Fin.ext e.symm)
                rw [RegMask.testBit_setBit] at hjbit
                have hneB : (idx == j.val) = false := beq_eq_false_iff_ne.mpr hne
                rw [hneB, Bool.false_or] at hjbit
                rw [array_getElem!_set! as.ranks idx j.val as.nextRank (by have := j.isLt; omega),
                    array_getElem!_set! as.values idx j.val val (by have := j.isLt; omega)]
                simp only [hne, ↓reduceIte]
                refine ⟨(hpart _).mpr (Or.inl ⟨j, hjbit, rfl⟩), ?_⟩
                intro heq
                exact hjeq (as.table.slots_inj (heq.trans hslot'.symm))
            · exact Or.inr ⟨(hpart x).mpr (Or.inr hovf), hxne⟩
        · intro j hjbit y hy hys
          obtain ⟨hovf, hyne⟩ := List.mem_filter.mp hy
          have hne : idx ≠ j.val := fun e => by
            have hfj : j = fi := Fin.ext e.symm
            subst hfj
            rw [bne_iff_ne] at hyne
            exact hyne (hys.trans hslot')
          rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hjbit
          rw [array_getElem!_set! as.ranks idx j.val as.nextRank (by have := j.isLt; omega), if_neg hne]
          exact hdom j hjbit y hovf hys
        · intro i j hibit hjbit hij
          by_cases hi : i = fi
          · subst hi
            have hne : idx ≠ j.val := fun e => hij (Fin.ext e)
            rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hjbit
            rw [array_getElem!_set! as.ranks idx idx as.nextRank (by omega), if_pos rfl,
                array_getElem!_set! as.ranks idx j.val as.nextRank (by have := j.isLt; omega), if_neg hne]
            have hmem : (as.ranks[j.val]!, as.table.slots[j], as.values[j.val]!) ∈ rows :=
              (hpart _).mpr (Or.inl ⟨j, hjbit, rfl⟩)
            have := hbound _ hmem
            omega
          · by_cases hj : j = fi
            · subst hj
              have hne : idx ≠ i.val := fun e => hij (Fin.ext e.symm)
              rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hibit
              rw [array_getElem!_set! as.ranks idx i.val as.nextRank (by have := i.isLt; omega), if_neg hne,
                  array_getElem!_set! as.ranks idx idx as.nextRank (by omega), if_pos rfl]
              have hmem : (as.ranks[i.val]!, as.table.slots[i], as.values[i.val]!) ∈ rows :=
                (hpart _).mpr (Or.inl ⟨i, hibit, rfl⟩)
              have := hbound _ hmem
              omega
            · have hnei : idx ≠ i.val := fun e => hi (Fin.ext e.symm)
              have hnej : idx ≠ j.val := fun e => hj (Fin.ext e.symm)
              rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hnei, Bool.false_or] at hibit
              rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hnej, Bool.false_or] at hjbit
              rw [array_getElem!_set! as.ranks idx i.val as.nextRank (by have := i.isLt; omega), if_neg hnei,
                  array_getElem!_set! as.ranks idx j.val as.nextRank (by have := j.isLt; omega), if_neg hnej]
              exact hdisj i j hibit hjbit hij
        · intro i hibit y hy
          obtain ⟨hovf, _⟩ := List.mem_filter.mp hy
          by_cases hi : i = fi
          · subst hi
            rw [array_getElem!_set! as.ranks idx idx as.nextRank (by omega), if_pos rfl]
            have := hbound y ((hpart y).mpr (Or.inr hovf))
            omega
          · have hnei : idx ≠ i.val := fun e => hi (Fin.ext e.symm)
            rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hnei, Bool.false_or] at hibit
            rw [array_getElem!_set! as.ranks idx i.val as.nextRank (by have := i.isLt; omega), if_neg hnei]
            exact hdisjOvf i hibit y hovf
      · simp [Store.write, hv, hrestMap]
    · simp only [hv, ↓reduceIte]
      refine ⟨rest, ?_, ?_⟩
      · dsimp only [Inv]
        refine ⟨hval, hrank, ?_, hrestP, ?_, hovfP.filter _, ?_, ?_, ?_, ?_⟩
        · intro i hbit
          rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hbit
          exact hocc i hbit.2
        · intro x hx; have := hbound x (List.mem_filter.mp hx).1; omega
        · intro x
          simp only [rest, List.mem_filter, bne_iff_ne]
          constructor
          · rintro ⟨hx, hxne⟩
            rw [hpart] at hx
            rcases hx with ⟨j, hjbit, rfl⟩ | hovf
            · left
              have hne : idx ≠ j.val := fun e => by
                have hfj : j = fi := Fin.ext e.symm
                subst hfj; exact hxne hslot'
              refine ⟨j, ?_, rfl⟩
              rw [RegMask.testBit_clearBit, bne_iff_ne.mpr hne, Bool.true_and]
              exact hjbit
            · exact Or.inr ⟨hovf, hxne⟩
          · rintro (⟨j, hjbit, rfl⟩ | ⟨hovf, hxne⟩)
            · rw [RegMask.testBit_clearBit, Bool.and_eq_true, bne_iff_ne] at hjbit
              refine ⟨(hpart _).mpr (Or.inl ⟨j, hjbit.2, rfl⟩), ?_⟩
              intro heq
              have hfj : j = fi := as.table.slots_inj (heq.trans hslot'.symm)
              exact hjbit.1 (by simp [hfj, fi])
            · exact ⟨(hpart x).mpr (Or.inr hovf), hxne⟩
        · intro j hjbit y hy hys
          rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hjbit
          exact hdom j hjbit.2 y (List.mem_filter.mp hy).1 hys
        · intro i j hibit hjbit hij
          rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hibit hjbit
          exact hdisj i j hibit.2 hjbit.2 hij
        · intro i hibit y hy
          rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hibit
          exact hdisjOvf i hibit.2 y (List.mem_filter.mp hy).1
      · simp [Store.write, hv, hrestMap]
  | none =>
    cases hv : (val == 0)
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      refine ⟨(as.nextRank, slot, val) :: rest, ?_, ?_⟩
      · dsimp only [Inv]
        refine ⟨hval, hrank, hocc, ?_, ?_, ?_, ?_, ?_, hdisj, ?_⟩
        · apply List.pairwise_cons.mpr
          refine ⟨fun y hy => hbound y (List.mem_filter.mp hy).1, hrestP⟩
        · intro x hx
          cases List.mem_cons.mp hx with
          | inl e => subst e; omega
          | inr hm => have := hbound x (List.mem_filter.mp hm).1; omega
        · apply List.pairwise_cons.mpr
          refine ⟨fun y hy => hbound y ((hpart y).mpr (Or.inr (List.mem_filter.mp hy).1)), hovfP.filter _⟩
        · intro x
          simp only [List.mem_cons, rest, List.mem_filter, bne_iff_ne]
          constructor
          · rintro (rfl | ⟨hx, hxne⟩)
            · exact Or.inr (Or.inl rfl)
            · rw [hpart] at hx
              rcases hx with ⟨j, hjbit, rfl⟩ | hovf
              · exact Or.inl ⟨j, hjbit, rfl⟩
              · exact Or.inr (Or.inr ⟨hovf, hxne⟩)
          · rintro (⟨j, hjbit, rfl⟩ | rfl | ⟨hovf, hxne⟩)
            · right
              refine ⟨(hpart _).mpr (Or.inl ⟨j, hjbit, rfl⟩), ?_⟩
              intro heq
              dsimp only at heq
              have hc := as.table.indexOf?_complete' j
              rw [heq, hidx] at hc
              contradiction
            · exact Or.inl rfl
            · exact Or.inr ⟨(hpart x).mpr (Or.inr hovf), hxne⟩
        · intro j hjbit y hy hys
          cases List.mem_cons.mp hy with
          | inl e =>
            subst e
            have hc := as.table.indexOf?_complete' j
            rw [← hys, hidx] at hc
            contradiction
          | inr hm => exact hdom j hjbit y (List.mem_filter.mp hm).1 hys
        · intro i hibit y hy
          cases List.mem_cons.mp hy with
          | inl e =>
            subst e
            have := hbound _ ((hpart _).mpr (Or.inl ⟨i, hibit, rfl⟩))
            omega
          | inr hm => exact hdisjOvf i hibit y (List.mem_filter.mp hm).1
      · simp [Store.write, hv, hrestMap]
    · simp only [hv, ↓reduceIte]
      refine ⟨rest, ?_, ?_⟩
      · dsimp only [Inv]
        refine ⟨hval, hrank, hocc, hrestP, ?_, hovfP.filter _, ?_, ?_, hdisj, ?_⟩
        · intro x hx; have := hbound x (List.mem_filter.mp hx).1; omega
        · intro x
          simp only [rest, List.mem_filter, bne_iff_ne]
          constructor
          · rintro ⟨hx, hxne⟩
            rw [hpart] at hx
            rcases hx with ⟨j, hjbit, rfl⟩ | hovf
            · exact Or.inl ⟨j, hjbit, rfl⟩
            · exact Or.inr ⟨hovf, hxne⟩
          · rintro (⟨j, hjbit, rfl⟩ | ⟨hovf, hxne⟩)
            · refine ⟨(hpart _).mpr (Or.inl ⟨j, hjbit, rfl⟩), ?_⟩
              intro heq
              dsimp only at heq
              have hc := as.table.indexOf?_complete' j
              rw [heq, hidx] at hc
              contradiction
            · exact ⟨(hpart x).mpr (Or.inr hovf), hxne⟩
        · intro j hjbit y hy hys
          exact hdom j hjbit y (List.mem_filter.mp hy).1 hys
        · intro i hibit y hy
          exact hdisjOvf i hibit y (List.mem_filter.mp hy).1
      · simp [Store.write, hv, hrestMap]

@[inline] def persistent (as : ArrStore) : ArrStore :=
  { as with
    occupied := as.occupied.and as.table.persistentMask
    overflow := if as.overflow.isEmpty then [] else as.overflow.filter (·.2.1.bank == .g) }

theorem persistent_inv {as : ArrStore} {rows : List RankedRow} (hinv : as.Inv rows) :
    ∃ rows', as.persistent.Inv rows' ∧ rows'.map (·.2) = (rows.map (·.2)).filter (·.1.bank == .g) := by
  obtain ⟨hval, hrank, hocc, hrowsP, hbound, hovfP, hpart, hdom, hdisj, hdisjOvf⟩ := hinv
  let rows' := rows.filter (·.2.1.bank == .g)
  have hovfEq : (if as.overflow.isEmpty then [] else as.overflow.filter (·.2.1.bank == .g)) =
      as.overflow.filter (·.2.1.bank == .g) := by
    cases as.overflow <;> rfl
  refine ⟨rows', ?_, ?_⟩
  · unfold persistent
    rw [hovfEq]
    refine ⟨hval, hrank, ?_, hrowsP.filter _, ?_, hovfP.filter _, ?_, ?_, ?_, ?_⟩
    · intro i hbit
      rw [RegMask.testBit_and, Bool.and_eq_true] at hbit
      exact hocc i hbit.1
    · intro x hx; exact hbound x (List.mem_filter.mp hx).1
    · intro x
      simp only [rows', List.mem_filter]
      constructor
      · rintro ⟨hx, hg⟩
        rw [hpart] at hx
        rcases hx with ⟨j, hjbit, rfl⟩ | hovf
        · left
          refine ⟨j, ?_, rfl⟩
          rw [RegMask.testBit_and, hjbit, as.table.persistentMask_testBit j, hg]
          rfl
        · exact Or.inr ⟨hovf, hg⟩
      · rintro (⟨j, hjbit, rfl⟩ | ⟨hovf, hg⟩)
        · rw [RegMask.testBit_and, Bool.and_eq_true, as.table.persistentMask_testBit j] at hjbit
          exact ⟨(hpart _).mpr (Or.inl ⟨j, hjbit.1, rfl⟩), hjbit.2⟩
        · exact ⟨(hpart x).mpr (Or.inr hovf), hg⟩
    · intro j hjbit y hy hys
      rw [RegMask.testBit_and, Bool.and_eq_true] at hjbit
      exact hdom j hjbit.1 y (List.mem_filter.mp hy).1 hys
    · intro i j hibit hjbit hij
      rw [RegMask.testBit_and, Bool.and_eq_true] at hibit hjbit
      exact hdisj i j hibit.1 hjbit.1 hij
    · intro i hibit y hy
      rw [RegMask.testBit_and, Bool.and_eq_true] at hibit
      exact hdisjOvf i hibit.1 y (List.mem_filter.mp hy).1
  · exact map_filter_persistent rows

def empty (table : SlotTable) : ArrStore :=
  { table
    values := Array.mkArray table.slots.size 0
    ranks := Array.mkArray table.slots.size 0
    occupied := RegMask.empty
    nextRank := 0
    overflow := [] }

theorem empty_inv (table : SlotTable) : (empty table).Inv [] := by
  refine ⟨Array.size_mkArray .., Array.size_mkArray .., ?_, .nil, by simp, .nil, ?_, ?_, ?_, ?_⟩
  · intro i h; simp [empty, RegMask.testBit_empty] at h
  · intro x; simp [empty, RegMask.testBit_empty]
  · intro i h; simp [empty, RegMask.testBit_empty] at h
  · intro i _ h; simp [empty, RegMask.testBit_empty] at h
  · intro i h; simp [empty, RegMask.testBit_empty] at h

/-- Build an `ArrStore` from a list `Store` by inserting rows from tail to head
so every row receives its exact descending rank and preserves explicit zeros/shadows. -/
private def ofStoreRev (table : SlotTable) : Store → ArrStore
  | [] => empty table
  | (slot, val) :: tail =>
    let base := ofStoreRev table tail
    let r := base.nextRank
    match table.indexOf? slot with
    | some idx =>
      let ovf :=
        if base.occupied.testBit idx then
          insertRanked (base.ranks[idx]!, slot, base.values[idx]!) base.overflow
        else
          base.overflow
      if val != 0 then
        { base with
          values := base.values.set! idx val
          ranks := base.ranks.set! idx r
          occupied := base.occupied.setBit idx
          nextRank := r + 1
          overflow := ovf }
      else
        { base with
          occupied := base.occupied.clearBit idx
          nextRank := r + 1
          overflow := (r, slot, val) :: ovf }
    | none =>
      { base with
        nextRank := r + 1
        overflow := (r, slot, val) :: base.overflow }

private theorem ofStoreRev_table (table : SlotTable) (s : Store) :
    (ofStoreRev table s).table = table := by
  induction s with
  | nil => rfl
  | cons pair tail ih =>
    rcases pair with ⟨slot, val⟩
    unfold ofStoreRev
    cases table.indexOf? slot with
    | none => exact ih
    | some idx =>
      dsimp only
      split <;> exact ih

def ofStore (table : SlotTable) (s : Store) : ArrStore :=
  ofStoreRev table s

theorem ofStore_inv (table : SlotTable) (s : Store) :
    ∃ rows, (ofStore table s).Inv rows ∧ rows.map (·.2) = s := by
  unfold ofStore
  induction s with
  | nil => exact ⟨[], empty_inv table, rfl⟩
  | cons pair tail ih =>
    obtain ⟨slot, val⟩ := pair
    obtain ⟨rows, hinv, hmap⟩ := ih
    have htbl : (ofStoreRev table tail).table = table := ofStoreRev_table table tail
    generalize hbase : ofStoreRev table tail = base at hinv htbl ⊢
    rcases base with ⟨tbl, values, ranks, occupied, nextRank, overflow⟩
    dsimp only at htbl
    subst tbl
    dsimp only [Inv] at hinv
    obtain ⟨hval, hrank, hocc, hrowsP, hbound, hovfP, hpart, hdom, hdisj, hdisjOvf⟩ := hinv
    have hconsP : ((nextRank, slot, val) :: rows).Pairwise (fun a b => a.1 > b.1) :=
      List.pairwise_cons.mpr ⟨fun y hy => hbound y hy, hrowsP⟩
    have hconsBound : ∀ x ∈ ((nextRank, slot, val) :: rows), x.1 < nextRank + 1 := by
      intro x hx
      cases List.mem_cons.mp hx with
      | inl e => subst e; omega
      | inr hm => have := hbound x hm; omega
    have hconsMap : ((nextRank, slot, val) :: rows).map (·.2) = (slot, val) :: tail := by
      simp [hmap]
    refine ⟨(nextRank, slot, val) :: rows, ?_, hconsMap⟩
    unfold ofStoreRev
    rw [hbase]
    change ArrStore.Inv (match table.indexOf? slot with | some idx => _ | none => _) _
    cases hidx : table.indexOf? slot with
    | some idx =>
      obtain ⟨hlt, hslot⟩ := table.indexOf?_sound' hidx
      let fi : Fin table.slots.size := ⟨idx, hlt⟩
      have hslot' : table.slots[fi] = slot := hslot
      let ovf :=
        if occupied.testBit idx then
          insertRanked (ranks[idx]!, slot, values[idx]!) overflow
        else
          overflow
      have hovfP' : ovf.Pairwise (fun a b => a.1 > b.1) := by
        dsimp [ovf]
        cases hbit : occupied.testBit idx
        · simp [hbit, hovfP]
        · simp only [hbit, ↓reduceIte]
          exact pairwise_insertRanked hovfP (hdisjOvf fi hbit)
      have hovfMem : ∀ x, x ∈ ovf ↔
          (occupied.testBit idx = true ∧ x = (ranks[idx]!, slot, values[idx]!)) ∨
          x ∈ overflow := by
        intro x
        dsimp [ovf]
        cases hbit : occupied.testBit idx
        · simp [hbit]
        · simp only [hbit, ↓reduceIte, true_and]
          exact mem_insertRanked _ _ _
      have hovfInRows : ∀ y ∈ ovf, y ∈ rows := by
        intro y hy
        rw [hovfMem] at hy
        rcases hy with ⟨hbit, rfl⟩ | hovf
        · exact (hpart _).mpr (Or.inl ⟨fi, hbit, by simp [fi, hslot']⟩)
        · exact (hpart y).mpr (Or.inr hovf)
      have hovfDom : ∀ (j : Fin table.slots.size), j ≠ fi → occupied.testBit j.val = true →
          ∀ y ∈ ovf, y.2.1 = table.slots[j] → ranks[j.val]! > y.1 := by
        intro j hjne hjbit y hy hys
        rw [hovfMem] at hy
        rcases hy with ⟨_, rfl⟩ | hovf
        · exact absurd (table.slots_inj (hslot'.trans hys)) hjne.symm
        · exact hdom j hjbit y hovf hys
      have hovfDisj : ∀ (i : Fin table.slots.size), i ≠ fi → occupied.testBit i.val = true →
          ∀ y ∈ ovf, ranks[i.val]! ≠ y.1 := by
        intro i hine hibit y hy
        rw [hovfMem] at hy
        rcases hy with ⟨hbit, rfl⟩ | hovf
        · exact hdisj i fi hibit hbit hine
        · exact hdisjOvf i hibit y hovf
      cases hv : (val != 0)
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        have hovfP'' : ((nextRank, slot, val) :: ovf).Pairwise (fun a b => a.1 > b.1) :=
          List.pairwise_cons.mpr ⟨fun y hy => hbound y (hovfInRows y hy), hovfP'⟩
        dsimp only [Inv]
        refine ⟨hval, hrank, ?_, hconsP, hconsBound, hovfP'', ?_, ?_, ?_, ?_⟩
        · intro i hbit
          rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hbit
          exact hocc i hbit.2
        · intro x
          simp only [List.mem_cons, hpart]
          change _ ↔ _ ∨ x = (nextRank, slot, val) ∨ x ∈ ovf
          rw [hovfMem]
          constructor
          · rintro (rfl | ⟨j, hjbit, rfl⟩ | hovf)
            · exact Or.inr (Or.inl rfl)
            · by_cases hjeq : j = fi
              · subst hjeq
                exact Or.inr (Or.inr (Or.inl ⟨hjbit, by simp [fi, hslot']⟩))
              · have hne : idx ≠ j.val := fun e => hjeq (Fin.ext e.symm)
                left
                refine ⟨j, ?_, rfl⟩
                rw [RegMask.testBit_clearBit, bne_iff_ne.mpr hne, Bool.true_and]
                exact hjbit
            · exact Or.inr (Or.inr (Or.inr hovf))
          · rintro (⟨j, hjbit, rfl⟩ | rfl | ⟨hbit, rfl⟩ | hovf)
            · rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hjbit
              exact Or.inr (Or.inl ⟨j, hjbit.2, rfl⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨fi, hbit, by simp [fi, hslot']⟩)
            · exact Or.inr (Or.inr hovf)
        · intro j hjbit y hy hys
          rw [RegMask.testBit_clearBit, Bool.and_eq_true, bne_iff_ne] at hjbit
          have hjne : j ≠ fi := fun e => hjbit.1 (by simp [e, fi])
          cases List.mem_cons.mp hy with
          | inl e =>
            subst e
            exact absurd (table.slots_inj (hslot'.trans hys)) hjne.symm
          | inr hm => exact hovfDom j hjne hjbit.2 y hm hys
        · intro i j hibit hjbit hij
          rw [RegMask.testBit_clearBit, Bool.and_eq_true] at hibit hjbit
          exact hdisj i j hibit.2 hjbit.2 hij
        · intro i hibit y hy
          rw [RegMask.testBit_clearBit, Bool.and_eq_true, bne_iff_ne] at hibit
          have hine : i ≠ fi := fun e => hibit.1 (by simp [e, fi])
          cases List.mem_cons.mp hy with
          | inl e =>
            subst e
            have := hbound _ ((hpart _).mpr (Or.inl ⟨i, hibit.2, rfl⟩))
            omega
          | inr hm => exact hovfDisj i hine hibit.2 y hm
      · simp only [hv, ↓reduceIte]
        dsimp only [Inv]
        refine ⟨by simp [Array.set!, hval, hlt], by simp [Array.set!, hrank, hlt], ?_,
          hconsP, hconsBound, hovfP', ?_, ?_, ?_, ?_⟩
        · intro i hbit
          rw [RegMask.testBit_setBit] at hbit
          cases h : (idx == i)
          · simp only [h, Bool.false_or] at hbit; exact hocc i hbit
          · have := eq_of_beq h; omega
        · intro x
          simp only [List.mem_cons, hpart]
          change _ ↔ _ ∨ x ∈ ovf
          rw [hovfMem]
          constructor
          · rintro (rfl | ⟨j, hjbit, rfl⟩ | hovf)
            · left
              refine ⟨fi, ?_, ?_⟩
              · rw [RegMask.testBit_setBit]; simp [fi]
              · rw [array_getElem!_set! ranks idx idx nextRank (by omega),
                    array_getElem!_set! values idx idx val (by omega)]
                simp [fi, hslot']
            · by_cases hjeq : j = fi
              · subst hjeq
                exact Or.inr (Or.inl ⟨hjbit, by simp [fi, hslot']⟩)
              · have hne : idx ≠ j.val := fun e => hjeq (Fin.ext e.symm)
                left
                refine ⟨j, ?_, ?_⟩
                · rw [RegMask.testBit_setBit, hjbit, Bool.or_true]
                · rw [array_getElem!_set! ranks idx j.val nextRank (by have := j.isLt; omega),
                      array_getElem!_set! values idx j.val val (by have := j.isLt; omega)]
                  simp [hne]
            · exact Or.inr (Or.inr hovf)
          · rintro (⟨j, hjbit, rfl⟩ | ⟨hbit, rfl⟩ | hovf)
            · by_cases hjeq : j = fi
              · subst hjeq
                left
                rw [array_getElem!_set! ranks idx idx nextRank (by omega),
                    array_getElem!_set! values idx idx val (by omega)]
                simp [fi, hslot']
              · have hne : idx ≠ j.val := fun e => hjeq (Fin.ext e.symm)
                rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hjbit
                rw [array_getElem!_set! ranks idx j.val nextRank (by have := j.isLt; omega),
                    array_getElem!_set! values idx j.val val (by have := j.isLt; omega)]
                simp only [hne, ↓reduceIte]
                exact Or.inr (Or.inl ⟨j, hjbit, rfl⟩)
            · exact Or.inr (Or.inl ⟨fi, hbit, by simp [fi, hslot']⟩)
            · exact Or.inr (Or.inr hovf)
        · intro j hjbit y hy hys
          by_cases hjeq : j = fi
          · subst hjeq
            rw [array_getElem!_set! ranks idx idx nextRank (by omega), if_pos rfl]
            exact hbound y (hovfInRows y hy)
          · have hne : idx ≠ j.val := fun e => hjeq (Fin.ext e.symm)
            rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hjbit
            rw [array_getElem!_set! ranks idx j.val nextRank (by have := j.isLt; omega), if_neg hne]
            exact hovfDom j hjeq hjbit y hy hys
        · intro i j hibit hjbit hij
          by_cases hi : i = fi
          · subst hi
            have hne : idx ≠ j.val := fun e => hij (Fin.ext e)
            rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hjbit
            rw [array_getElem!_set! ranks idx idx nextRank (by omega), if_pos rfl,
                array_getElem!_set! ranks idx j.val nextRank (by have := j.isLt; omega), if_neg hne]
            have := hbound _ ((hpart _).mpr (Or.inl ⟨j, hjbit, rfl⟩))
            omega
          · by_cases hj : j = fi
            · subst hj
              have hne : idx ≠ i.val := fun e => hij (Fin.ext e.symm)
              rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hibit
              rw [array_getElem!_set! ranks idx i.val nextRank (by have := i.isLt; omega), if_neg hne,
                  array_getElem!_set! ranks idx idx nextRank (by omega), if_pos rfl]
              have := hbound _ ((hpart _).mpr (Or.inl ⟨i, hibit, rfl⟩))
              omega
            · have hnei : idx ≠ i.val := fun e => hi (Fin.ext e.symm)
              have hnej : idx ≠ j.val := fun e => hj (Fin.ext e.symm)
              rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hnei, Bool.false_or] at hibit
              rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hnej, Bool.false_or] at hjbit
              rw [array_getElem!_set! ranks idx i.val nextRank (by have := i.isLt; omega), if_neg hnei,
                  array_getElem!_set! ranks idx j.val nextRank (by have := j.isLt; omega), if_neg hnej]
              exact hdisj i j hibit hjbit hij
        · intro i hibit y hy
          by_cases hi : i = fi
          · subst hi
            rw [array_getElem!_set! ranks idx idx nextRank (by omega), if_pos rfl]
            have := hbound y (hovfInRows y hy)
            omega
          · have hnei : idx ≠ i.val := fun e => hi (Fin.ext e.symm)
            rw [RegMask.testBit_setBit, beq_eq_false_iff_ne.mpr hnei, Bool.false_or] at hibit
            rw [array_getElem!_set! ranks idx i.val nextRank (by have := i.isLt; omega), if_neg hnei]
            exact hovfDisj i hi hibit y hy
    | none =>
      have hovfP' : ((nextRank, slot, val) :: overflow).Pairwise (fun a b => a.1 > b.1) :=
        List.pairwise_cons.mpr ⟨fun y hy => hbound y ((hpart y).mpr (Or.inr hy)), hovfP⟩
      dsimp only [Inv]
      refine ⟨hval, hrank, hocc, hconsP, hconsBound, hovfP', ?_, ?_, hdisj, ?_⟩
      · intro x
        simp only [List.mem_cons, hpart]
        exact ⟨fun h => by rcases h with rfl | h | h; exact Or.inr (Or.inl rfl); exact Or.inl h; exact Or.inr (Or.inr h),
               fun h => by rcases h with h | rfl | h; exact Or.inr (Or.inl h); exact Or.inl rfl; exact Or.inr (Or.inr h)⟩
      · intro j hjbit y hy hys
        cases List.mem_cons.mp hy with
        | inl e =>
          subst e
          have hc := table.indexOf?_complete' j
          rw [← hys, hidx] at hc
          contradiction
        | inr hm => exact hdom j hjbit y hm hys
      · intro i hibit y hy
        cases List.mem_cons.mp hy with
        | inl e =>
          subst e
          have := hbound _ ((hpart _).mpr (Or.inl ⟨i, hibit, rfl⟩))
          omega
        | inr hm => exact hdisjOvf i hibit y hm

end ArrStore

/-- Array-backed machine state for `@[csimp]` replay. -/
structure ArrState where
  cursor : Option Cursor
  stack : List Cursor
  regs : ArrStore
  syscomEnabled : Bool
  names : NameMode

namespace ArrState

def Inv (as : ArrState) : Prop := ∃ rows, as.regs.Inv rows

def ofState (table : SlotTable) (s : State) : ArrState :=
  { cursor := s.cursor
    stack := s.stack
    regs := ArrStore.ofStore table s.regs
    syscomEnabled := s.syscomEnabled
    names := s.names }

def toState (as : ArrState) : State :=
  { cursor := as.cursor
    stack := as.stack
    regs := as.regs.toStore
    syscomEnabled := as.syscomEnabled
    names := as.names }

theorem ofState_inv (table : SlotTable) (s : State) : (ofState table s).Inv :=
  let ⟨rows, hinv, _⟩ := ArrStore.ofStore_inv table s.regs
  ⟨rows, hinv⟩

theorem ofState_toState (table : SlotTable) (s : State) : (ofState table s).toState = s := by
  obtain ⟨rows, hinv, hmap⟩ := ArrStore.ofStore_inv table s.regs
  cases s
  simp only [ofState, toState, ArrStore.toStore_eq hinv, hmap]

@[inline] def afterNarrations (as : ArrState) (pos : Cursor) (n : Nat) : ArrState :=
  { as with cursor := some { pos with pc := pos.pc + n } }

theorem afterNarrations_inv {as : ArrState} {pos : Cursor} {n : Nat} (h : as.Inv) :
    (as.afterNarrations pos n).Inv := h

theorem afterNarrations_toState (as : ArrState) (pos : Cursor) (n : Nat) :
    (as.afterNarrations pos n).toState = as.toState.afterNarrations pos n := rfl

end ArrState

private def titleUpdateArr (p : Program) (regs : ArrStore) : ArrStore :=
  p.promotions.foldl (fun s rule =>
    if s.eval rule.guard != 0 then s.write p.mode rule.mode else s) regs

private theorem titleUpdateArr_inv (p : Program) {regs : ArrStore} {rows : List RankedRow}
    (hinv : regs.Inv rows) :
    ∃ rows', (titleUpdateArr p regs).Inv rows' ∧ rows'.map (·.2) = titleUpdate p (rows.map (·.2)) := by
  unfold titleUpdateArr titleUpdate
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  induction p.promotions.toList generalizing regs rows with
  | nil => exact ⟨rows, hinv, rfl⟩
  | cons rule tail ih =>
    simp only [List.foldl_cons, ArrStore.eval_eq hinv]
    split
    · obtain ⟨rows1, hinv1, hmap1⟩ := ArrStore.write_inv hinv p.mode rule.mode
      obtain ⟨rows2, hinv2, hmap2⟩ := ih hinv1
      exact ⟨rows2, hinv2, by rw [hmap2, hmap1]⟩
    · exact ih hinv

private def titleArr (p : Program) (as : ArrState) : ArrState :=
  { cursor := none
    stack := []
    regs := titleUpdateArr p as.regs.persistent
    syscomEnabled := true
    names := as.names }

private theorem titleArr_spec (p : Program) {as : ArrState} (h : as.Inv) :
    (titleArr p as).Inv ∧ (titleArr p as).toState = title p as.toState := by
  obtain ⟨rows, hinv⟩ := h
  obtain ⟨rows1, hinv1, hmap1⟩ := ArrStore.persistent_inv hinv
  obtain ⟨rows2, hinv2, hmap2⟩ := titleUpdateArr_inv p hinv1
  refine ⟨⟨rows2, hinv2⟩, ?_⟩
  simp only [titleArr, title, ArrState.toState, ArrStore.toStore_eq hinv,
    ArrStore.toStore_eq hinv2, hmap2, hmap1]

private def enterTitleArr (p : Program) (as : ArrState) (action : Action) : Option ArrState := do
  let .enter i := action | none
  let entry ← p.entries[i]?
  guard (as.regs.eval entry.guard != 0)
  return { cursor := some ⟨entry.scene, 0⟩
           stack := []
           regs := as.regs.persistent
           syscomEnabled := true
           names := as.names }

private theorem enterTitleArr_spec (p : Program) {as : ArrState} (h : as.Inv) (action : Action) :
    match enterTitleArr p as action with
    | none => enterTitle p as.toState action = none
    | some next => next.Inv ∧ enterTitle p as.toState action = some next.toState := by
  obtain ⟨rows, hinv⟩ := h
  cases action with
  | enter i =>
    simp only [enterTitleArr, enterTitle, ArrState.toState, ArrStore.toStore_eq hinv,
      ArrStore.eval_eq hinv]
    cases he : p.entries[i]? with
    | none => rfl
    | some entry =>
      simp only [Option.bind_eq_bind, Option.some_bind, Option.pure_def, guard]
      cases hg : (Expr.eval (rows.map (·.2)) entry.guard != 0)
      · simp [hg, failure]
      · simp only [hg, ↓reduceIte, Option.some_bind]
        obtain ⟨rows1, hinv1, hmap1⟩ := ArrStore.persistent_inv hinv
        refine ⟨⟨rows1, hinv1⟩, ?_⟩
        simp [ArrState.toState, ArrStore.toStore_eq hinv1, hmap1]
  | _ => rfl

def executeArr (p : Program) (as : ArrState) (c : Cursor) (op : Op) (action : Action) : Option ArrState := do
  let next : Cursor := { c with pc := c.pc + 1 }
  let advance := { as with cursor := some next }
  let write := fun r n => { advance with regs := as.regs.write r n }
  match op, action with
  | .set r e, .advance => return write r (as.regs.eval e)
  | .test e pc, .advance => return if as.regs.eval e != 0 then advance
      else { as with cursor := some { c with pc } }
  | .go pc, .advance => return { as with cursor := some { c with pc } }
  | .jump id pc, .advance => return { as with cursor := some ⟨id, pc⟩ }
  | .call id pc, .advance => return { as with cursor := some ⟨id, pc⟩, stack := next :: as.stack }
  | .ret, .advance =>
    match as.stack with
    | [] => return titleArr p as
    | dest :: rest => return { as with cursor := some dest, stack := rest }
  | .returnmenu, .advance => return titleArr p as
  | .nar _, .interrupt | .menu .., .interrupt =>
    guard as.syscomEnabled
    return titleArr p as
  | .menu r options, .choose i => guard (i < options.size); return write r i
  | .syscom on, .advance => return { advance with syscomEnabled := on }
  | .nar _, .advance | .event _, .advance => return advance
  | .dialog r, .answer b => return write r (truth b)
  | .nameCheck r i d, .advance =>
    match as.names with
    | .steamDefault => return write r (truth d)
    | .custom index =>
      let bits ← p.nameProfiles[index]?
      return write r (truth (bits.testBit i))
  | _, _ => none

theorem executeArr_spec (p : Program) {as : ArrState} (h : as.Inv) (c : Cursor) (op : Op) (action : Action) :
    match executeArr p as c op action with
    | none => execute p as.toState c op action = none
    | some next => next.Inv ∧ execute p as.toState c op action = some next.toState := by
  obtain ⟨rows, hinv⟩ := h
  have hreg : as.regs.toStore = rows.map (·.2) := ArrStore.toStore_eq hinv
  cases op <;> cases action <;>
    simp only [executeArr, execute, Option.pure_def, Option.bind_eq_bind, Option.bind, guard]
  all_goals try rfl
  · obtain ⟨rows', hinv', hmap'⟩ := ArrStore.write_inv hinv _ (as.regs.eval _)
    refine ⟨⟨rows', hinv'⟩, ?_⟩
    simp [ArrState.toState, hreg, ← ArrStore.eval_eq hinv, ArrStore.toStore_eq hinv', hmap']
  · simp only [ArrState.toState, hreg, ArrStore.eval_eq hinv]
    split <;> exact ⟨⟨rows, hinv⟩, by simp [ArrState.toState, hreg]⟩
  · exact ⟨⟨rows, hinv⟩, rfl⟩
  · exact ⟨⟨rows, hinv⟩, rfl⟩
  · exact ⟨⟨rows, hinv⟩, rfl⟩
  · cases hstk : as.stack with
    | nil =>
      have ⟨htinv, hteq⟩ := titleArr_spec p ⟨rows, hinv⟩
      refine ⟨htinv, ?_⟩
      simp [ArrState.toState, hstk] at hteq ⊢
      exact hteq.symm
    | cons dest rest =>
      exact ⟨⟨rows, hinv⟩, by simp [ArrState.toState, hstk]⟩
  · have ⟨htinv, hteq⟩ := titleArr_spec p ⟨rows, hinv⟩
    exact ⟨htinv, congrArg some hteq.symm⟩
  · exact ⟨⟨rows, hinv⟩, rfl⟩
  · cases hsys : as.syscomEnabled
    · simp [ArrState.toState, hsys]
    · have ⟨htinv, hteq⟩ := titleArr_spec p ⟨rows, hinv⟩
      simp only [ArrState.toState, hsys, ↓reduceIte]
      exact ⟨htinv, congrArg some hteq.symm⟩
  · cases hsys : as.syscomEnabled
    · simp [ArrState.toState, hsys]
    · have ⟨htinv, hteq⟩ := titleArr_spec p ⟨rows, hinv⟩
      simp only [ArrState.toState, hsys, ↓reduceIte]
      exact ⟨htinv, congrArg some hteq.symm⟩
  · rename_i r options i
    by_cases hlt : i < options.size
    · obtain ⟨rows', hinv', hmap'⟩ := ArrStore.write_inv hinv r i
      simp only [hlt, ↓reduceIte]
      refine ⟨⟨rows', hinv'⟩, ?_⟩
      simp [ArrState.toState, ArrStore.toStore_eq hinv, ArrStore.toStore_eq hinv', hmap']
    · simp [hlt]
  · exact ⟨⟨rows, hinv⟩, rfl⟩
  · exact ⟨⟨rows, hinv⟩, rfl⟩
  · rename_i r b
    obtain ⟨rows', hinv', hmap'⟩ := ArrStore.write_inv hinv r (truth b)
    refine ⟨⟨rows', hinv'⟩, ?_⟩
    simp [ArrState.toState, hreg, ArrStore.toStore_eq hinv', hmap']
  · rename_i r i d
    cases hnames : as.names with
    | steamDefault =>
      obtain ⟨rows', hinv', hmap'⟩ := ArrStore.write_inv hinv r (truth d)
      refine ⟨⟨rows', hinv'⟩, ?_⟩
      simp [ArrState.toState, hnames, hreg, ArrStore.toStore_eq hinv', hmap']
    | custom index =>
      simp only [ArrState.toState, hnames]
      cases hbits : p.nameProfiles[index]? with
      | none => rfl
      | some bits =>
        obtain ⟨rows', hinv', hmap'⟩ := ArrStore.write_inv hinv r (truth (bits.testBit i))
        refine ⟨⟨rows', hinv'⟩, ?_⟩
        simp [ArrState.toState, hreg, ArrStore.toStore_eq hinv', hmap']

def transitionArr (p : Program) (as : ArrState) (action : Action) : Option ArrState := do
  let some c := as.cursor | enterTitleArr p as action
  let ins ← p.fetch c
  executeArr p as c ins.op action

theorem transitionArr_spec (p : Program) {as : ArrState} (h : as.Inv) (action : Action) :
    match transitionArr p as action with
    | none => transition p as.toState action = none
    | some next => next.Inv ∧ transition p as.toState action = some next.toState := by
  unfold transitionArr transition
  cases hcur : as.cursor with
  | none =>
    simp only [ArrState.toState, hcur]
    exact enterTitleArr_spec p h action
  | some c =>
    simp only [ArrState.toState, hcur]
    cases hf : p.fetch c with
    | none => rfl
    | some ins =>
      simp only [Option.bind_eq_bind, Option.some_bind]
      exact executeArr_spec p h c ins.op action

private def advanceManyArr (p : Program) (as : ArrState) (count : Nat) : Option ArrState :=
  match count with
  | 0 => some as
  | left+1 =>
    match as.cursor with
    | none => none
    | some pos =>
      let n := min (left+1) (p.narrationRoom pos)
      if hn : 0 < n then
        advanceManyArr p (as.afterNarrations pos n) (left+1-n)
      else
        (transitionArr p as .advance).bind (fun next => advanceManyArr p next left)
termination_by count
decreasing_by all_goals omega

private theorem advanceManyArr_spec (p : Program) (as : ArrState) (h : as.Inv) (count : Nat) :
    match advanceManyArr p as count with
    | none => replay p as.toState (List.replicate count .advance) = none
    | some next => next.Inv ∧ replay p as.toState (List.replicate count .advance) = some next.toState := by
  induction count using Nat.strongRecOn generalizing as with
  | ind count ih =>
    cases count with
    | zero => rw [advanceManyArr]; exact ⟨h, rfl⟩
    | succ k =>
      rw [advanceManyArr]
      cases cur : as.cursor with
      | none =>
        simp [List.replicate_succ, replay, transition, ArrState.toState, cur, enterTitle]
      | some pos =>
        simp only
        by_cases hn : 0 < min (k + 1) (p.narrationRoom pos)
        · simp only [hn, ↓reduceDIte]
          let n := min (k + 1) (p.narrationRoom pos)
          have bound : n ≤ k + 1 := Nat.min_le_left ..
          have room : n ≤ p.narrationRoom pos := Nat.min_le_right ..
          have hsub := ih (k + 1 - n) (by omega) (as.afterNarrations pos n) (ArrState.afterNarrations_inv h)
          have hrep : replay p as.toState (List.replicate (k + 1) .advance) =
              replay p (as.afterNarrations pos n).toState (List.replicate (k + 1 - n) .advance) := by
            have hlist : List.replicate (k + 1) Action.advance =
                List.replicate n Action.advance ++ List.replicate (k + 1 - n) Action.advance := by
              rw [List.append_replicate_replicate]
              congr 1
              omega
            rw [hlist, replay_append, replay_narrations (by simp [ArrState.toState, cur]) room]
            rfl
          cases hrec : advanceManyArr p (as.afterNarrations pos n) (k + 1 - n) with
          | none =>
            rw [hrec] at hsub
            rw [hrep]
            exact hsub
          | some next =>
            rw [hrec] at hsub
            rw [hrep]
            exact hsub
        · simp only [hn, ↓reduceDIte]
          have ht := transitionArr_spec p h .advance
          cases hta : transitionArr p as .advance with
          | none =>
            rw [hta] at ht
            simp [List.replicate_succ, replay, ht]
          | some next =>
            rw [hta] at ht
            obtain ⟨hnext, hteq⟩ := ht
            simp only [Option.some_bind]
            have hsub := ih k (by omega) next hnext
            cases hrec : advanceManyArr p next k with
            | none =>
              rw [hrec] at hsub
              simp [List.replicate_succ, replay, hteq, hsub]
            | some final =>
              rw [hrec] at hsub
              exact ⟨hsub.1, by simp [List.replicate_succ, replay, hteq, hsub.2]⟩

/-- Accumulate only consecutive advance actions. Every other input, including an
interrupt inside a packed leaf, is executed at its original cursor. -/
private def replayRunsArr (p : Program) (as : ArrState) (count : Nat) : List Action → Option ArrState
  | [] => advanceManyArr p as count
  | .advance :: rest => replayRunsArr p as (count+1) rest
  | a :: rest => do
    let before ← advanceManyArr p as count
    replayRunsArr p (← transitionArr p before a) 0 rest

private theorem replayRunsArr_spec (p : Program) (as : ArrState) (h : as.Inv) (count : Nat) (actions : List Action) :
    (replayRunsArr p as count actions).map ArrState.toState =
      replay p as.toState (List.replicate count .advance ++ actions) := by
  induction actions generalizing count as with
  | nil =>
    simp only [replayRunsArr, List.append_nil]
    have ha := advanceManyArr_spec p as h count
    cases hm : advanceManyArr p as count with
    | none => rw [hm] at ha; simp [ha]
    | some next => rw [hm] at ha; simp [ha.2]
  | cons a rest ih =>
    have hstep : a ≠ .advance →
        (do
          let before ← advanceManyArr p as count
          replayRunsArr p (← transitionArr p before a) 0 rest).map ArrState.toState =
        replay p as.toState (List.replicate count .advance ++ a :: rest) := by
      intro _
      simp only [Option.bind_eq_bind]
      have ha := advanceManyArr_spec p as h count
      cases hm : advanceManyArr p as count with
      | none =>
        rw [hm] at ha
        simp [replay_append, ha]
      | some before =>
        rw [hm] at ha
        obtain ⟨hbefore, hbeq⟩ := ha
        simp only [Option.some_bind]
        have ht := transitionArr_spec p hbefore a
        cases hta : transitionArr p before a with
        | none =>
          rw [hta] at ht
          simp [replay_append, hbeq, replay, ht]
        | some next =>
          rw [hta] at ht
          obtain ⟨hnext, hteq⟩ := ht
          simp only [Option.some_bind, replay_append, hbeq, replay, hteq]
          simpa using ih next hnext 0
    cases a with
    | advance =>
      simp only [replayRunsArr]
      rw [ih as h (count + 1), List.replicate_succ', List.append_assoc]
      rfl
    | choose _ => exact hstep (by simp)
    | answer _ => exact hstep (by simp)
    | enter _ => exact hstep (by simp)
    | interrupt => exact hstep (by simp)

private def replayArr (p : Program) (s : State) (actions : List Action) : Option State :=
  (replayRunsArr p (ArrState.ofState p.sceneTable.slotTable s) 0 actions).map ArrState.toState

@[csimp] theorem replay_eq_replayArr : replay = replayArr := by
  funext p s actions
  unfold replayArr
  rw [replayRunsArr_spec p _ (ArrState.ofState_inv p.sceneTable.slotTable s) 0 actions,
    ArrState.ofState_toState]
  rfl

/-- Successfully executed instructions, including zero-effect presentation cues. Title
selection has no scene cursor and contributes no instruction to this trace. -/
def replayTrace (p : Program) (s : State) : List Action → Option (List (Cursor × Instr))
  | [] => some []
  | a :: rest => do
    let next ← transition p s a
    let tail ← replayTrace p next rest
    match s.cursor with
    | none => return tail
    | some c => return (c, ← p.fetch c) :: tail

def checkWitness (p : Program) (w : Witness) : Bool :=
  decide (replay p w.start w.actions = some w.target)

theorem replay_sound {p : Program} {s : State} {actions : List Action} {t : State}
    (h : replay p s actions = some t) : Reachable p s t := by
  induction actions generalizing s with
  | nil =>
    cases Option.some.inj h
    exact .refl _
  | cons a rest ih =>
    cases e : transition p s a with
    | none => simp [replay, e] at h
    | some u => exact .cons (.act a e) (ih (by simpa [replay, e] using h))

/-- Exact chronological instruction trace. A title action contributes no row.
Every scene action contributes its fetched instruction, including an interrupt
at a narration or menu. -/
inductive ExecutesTrace (p : Program) : State → List Action → List (Cursor × Instr) → State → Prop where
  | nil {s : State} : ExecutesTrace p s [] [] s
  | title {s : State} {a : Action} {u : State} {as : List Action} {rows : List (Cursor × Instr)} {t : State} :
      s.cursor = none → transition p s a = some u → ExecutesTrace p u as rows t →
      ExecutesTrace p s (a::as) rows t
  | scene {s : State} {c : Cursor} {ins : Instr} {a : Action} {u : State} {as : List Action} {rows : List (Cursor × Instr)} {t : State} :
      s.cursor = some c → p.fetch c = some ins → transition p s a = some u →
      ExecutesTrace p u as rows t → ExecutesTrace p s (a::as) ((c,ins)::rows) t

theorem replayTrace_sound {p : Program} {s : State} {actions : List Action} {rows : List (Cursor × Instr)}
    (h : replayTrace p s actions = some rows) :
    ∃ t, replay p s actions = some t ∧ Reachable p s t ∧ ExecutesTrace p s actions rows t := by
  induction actions generalizing s rows with
  | nil =>
    cases Option.some.inj h
    exact ⟨s,rfl,.refl _,.nil⟩
  | cons a rest ih =>
    cases step : transition p s a with
    | none => simp [replayTrace,step] at h
    | some u =>
      cases tail : replayTrace p u rest with
      | none => simp [replayTrace,step,tail] at h
      | some xs =>
        obtain ⟨t,run,reached,exactTail⟩ := ih tail
        refine ⟨t,by simp [replay,step,run],.cons (.act a step) reached,?_⟩
        cases pos : s.cursor with
        | none =>
          simp [replayTrace,step,tail,pos] at h
          subst rows
          exact .title pos step exactTail
        | some c =>
          cases fetch : p.fetch c with
          | none => simp [replayTrace,step,tail,pos,fetch] at h
          | some ins =>
            simp [replayTrace,step,tail,pos,fetch] at h
            subst rows
            exact .scene pos fetch step exactTail

theorem checkWitness_sound (p : Program) (w : Witness) :
    checkWitness p w = true → Reachable p w.start w.target :=
  fun h => replay_sound (of_decide_eq_true h)

end Clannad
