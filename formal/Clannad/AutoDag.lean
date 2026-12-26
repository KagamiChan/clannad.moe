import Clannad.GlobalInvariants
import Clannad.Generated.AutoRank

namespace Clannad.AutoDag
open GlobalInvariants

abbrev Table := Nat → Bands

def weight (d : Table) (c : Cursor) := (d c.scene).rank c.pc

/-- The continuation is prepaid at each call. No depth bound is needed. -/
def rank (d : Table) (s : State) :=
  match s.cursor with
  | none => 0
  | some c => weight d c + (s.stack.map (weight d)).sum

@[simp] private def compareRanks (d : Nat → Nat → Nat) (sc pc : Nat) (i : Instr) : Bool :=
  let r := d sc
  let next := r (pc+1)
  match i.op with
  | .test _ dest => max next (r dest) < r pc
  | .go dest => r dest < r pc
  | .jump id dest => d id dest < r pc
  | .call id dest => d id dest + next < r pc
  | .ret | .returnmenu => 0 < r pc
  | .menu .. | .dialog .. => true
  | _ => next < r pc

def localOk (d : Table) (sc pc : Nat) (i : Instr) : Bool :=
  compareRanks (fun id => (d id).rank) sc pc i

def check (p : Program) (d : Table) : Bool :=
  checkProgramAt p (localOk d) (fun sc b n => (d sc).span b (b+n))

theorem local_sound {p : Program} {d : Table} {c : Cursor} {i : Instr}
    (ok : check p d = true) (fetched : p.fetch c = some i) :
    localOk d c.scene c.pc i = true :=
  checkProgramAt_sound ok (fun _ _ _ _ h l r _ _ =>
    decide_eq_true (Bands.decrease h l r)) fetched

theorem decreases {p : Program} {d : Table} (ok : check p d = true)
    {s t : State} (step : transition p s .advance = some t) : rank d t < rank d s := by
  cases cur : s.cursor with
  | none => simp [transition, cur, enterTitle] at step
  | some c =>
    cases f : p.fetch c with
    | none => simp [transition, cur, f] at step
    | some i =>
      have ex : execute p s c i.op .advance = some t := by
        simpa [transition, cur, f] using step
      have h := local_sound ok f
      suffices ∀ op a u, execute p s c op a = some u → a = .advance →
          localOk d c.scene c.pc ⟨i.line, op⟩ = true → rank d u < rank d s from
        this _ _ _ ex rfl h
      intro op a u run
      apply execute_cases (motive := fun o b v => b = .advance →
        localOk d c.scene c.pc ⟨i.line, o⟩ = true → rank d v < rank d s) run
      all_goals
        intros
        simp only [localOk, compareRanks, decide_eq_true_eq, rank, weight, cur, title, List.map_cons,
          List.sum_cons] at *
        try contradiction
        try omega
      · rename_i e _ _ _
        by_cases he : (e.eval s.regs != 0) = true <;> simp [he] <;> omega
      · cases s.stack <;> simp [title, weight] <;> omega

inductive Segment (p : Program) : State → Nat → State → Prop where
  | nil (s) : Segment p s 0 s
  | cons {s u t n} : transition p s .advance = some u → Segment p u n t →
      Segment p s (n+1) t

theorem segment_bound {p : Program} {d : Table} (ok : check p d = true)
    {s t : State} {n : Nat} (path : Segment p s n t) : n + rank d t ≤ rank d s := by
  induction path with
  | nil => simp
  | cons step _ ih => have := decreases ok step; omega

def Boundary (p : Program) (s : State) : Prop :=
  s.cursor = none ∨
  (∃ c i, s.cursor = some c ∧ p.fetch c = some i ∧
    (i.op matches .menu .. | .dialog ..) = true) ∨
  ∀ a, transition p s a = none

theorem boundary_of_blocked {p : Program} {s : State}
    (stop : transition p s .advance = none) : Boundary p s := by
  cases cur : s.cursor with
  | none => exact .inl cur
  | some c =>
    right
    cases f : p.fetch c with
    | none => right; intro a; simp [transition, cur, f]
    | some i =>
      by_cases h : (i.op matches .menu .. | .dialog ..) = true
      · exact .inl ⟨c,i,cur,f,h⟩
      right
      intro a
      cases ho : i.op <;> simp [transition, cur, f, ho, execute] at stop h ⊢
      all_goals cases a <;> first | exact stop | rfl

/-- Continuing until advance is illegal always reaches a maximal prefix.
    The rank proof is uniform in entries, stacks, names and registers. -/
theorem total {p : Program} {d : Table} (ok : check p d = true) (s : State) :
    ∃ n t, Segment p s n t ∧ n ≤ rank d s ∧ transition p t .advance = none ∧ Boundary p t := by
  cases h : transition p s .advance with
  | none => exact ⟨0,s,.nil s,Nat.zero_le _,h,boundary_of_blocked h⟩
  | some u =>
    have lt := decreases ok h
    obtain ⟨n,t,path,bound,stop,last⟩ := total ok u
    exact ⟨n+1,t,.cons h path,by omega,stop,last⟩
termination_by rank d s

/-- Interrupts are optional exits from a prefix, never extra automatic edges. -/
theorem interrupt_exit {p : Program} {s t : State}
    (h : transition p s .interrupt = some t) : t = title p s := by
  cases cur : s.cursor with
  | none => simp [transition, cur, enterTitle] at h
  | some c =>
    cases f : p.fetch c with
    | none => simp [transition, cur, f] at h
    | some i =>
      have e : execute p s c i.op .interrupt = some t := by
        simpa [transition, cur, f] using h
      suffices ∀ a u, execute p s c i.op a = some u → a = .interrupt → u = title p s from
        this _ _ e rfl
      intro a u run
      apply execute_cases (motive := fun _ b v => b = .interrupt → v = title p s) run
      all_goals intros; first | contradiction | rfl

-- Compile each band tree to its two decision procedures once. In particular
-- a split tests the upper endpoint first, without expanding both children.
noncomputable section

private def countdown : Bands → Nat → Nat :=
  Bands.rec (motive := fun _ => Nat → Nat) Nat.sub
    (fun j _ _ l r i => bif Nat.ble j i then r i else l i)

private def singleBand : Bands → Nat → Nat → Bool :=
  Bands.rec (motive := fun _ => Nat → Nat → Bool)
    (fun k _ hi => Nat.ble hi k)
    (fun j _ _ l r lo hi => bif Nat.ble j hi then Nat.ble j lo && r lo hi else l lo hi)

private theorem countdown_eq (a : Bands) (i : Nat) : countdown a i = a.rank i := by
  induction a with
  | stop => rfl
  | split j l r il ir =>
    change (bif Nat.ble j i then countdown r i else countdown l i) = _
    by_cases h : j ≤ i
    · simp [Nat.ble_eq.mpr h, Bands.rank, Nat.not_lt.mpr h,ir]
    · have e : Nat.ble j i = false := by simp [← Bool.not_eq_true, Nat.ble_eq, h]
      simp [e, Bands.rank, Nat.lt_of_not_ge h,il]

private theorem singleBand_eq (a : Bands) (lo hi : Nat) : singleBand a lo hi = a.span lo hi := by
  induction a with
  | stop k => exact Bool.eq_iff_iff.mpr (by simp [singleBand, Bands.span, Nat.ble_eq])
  | split j l r il ir =>
    change (bif Nat.ble j hi then Nat.ble j lo && singleBand r lo hi else singleBand l lo hi) = _
    by_cases h : j ≤ hi
    · apply Bool.eq_iff_iff.mpr
      simp [Nat.ble_eq.mpr h, Bands.span, Nat.not_lt.mpr h,ir,Nat.ble_eq]
    · have e : Nat.ble j hi = false := by simp [← Bool.not_eq_true, Nat.ble_eq, h]
      simp [e, Bands.span, Nat.lt_of_not_ge h,il]

private def scanScene (op : Nat → Instr → Bool) (nar : Nat → Nat → Bool) : Code → Nat → Bool :=
  Code.rec (motive := fun _ => Nat → Bool)
    (fun rows b => checkFlatAt rows b op)
    (fun n _ _ b => nar b n)
    (fun n _ _ l r b => l b && r (Nat.add b n))

private theorem scan_eq (op : Nat → Instr → Bool) (nar : Nat → Nat → Bool)
    (c : Code) (b : Nat) : scanScene op nar c b = checkCodeAt b op nar c := by
  induction c generalizing b with
  | flat | narration => rfl
  | branch n l r il ir =>
    change (scanScene op nar l b && scanScene op nar r (b+n)) = _
    rw [il,ir,checkCodeAt]

private def sceneOk (sc : Scene) :=
  scanScene (compareRanks (fun id => countdown (certificate id)) sc.id)
    (fun b n => singleBand (certificate sc.id) b (b+n)) sc.stream 0

set_option maxHeartbeats 0 in
private theorem first : (Generated.program.sceneList.take 53).all sceneOk = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem second : ((Generated.program.sceneList.drop 53).take 53).all sceneOk = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem third : ((Generated.program.sceneList.drop 106).take 53).all sceneOk = true := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem fourth : (Generated.program.sceneList.drop 159).all sceneOk = true := by
  decide +kernel

theorem certified : check Generated.program certificate = true := by
  unfold check checkProgramAt
  have rank_eq : countdown = Bands.rank := funext fun a => funext (countdown_eq a)
  have span_eq : singleBand = Bands.span := funext fun a => funext fun b => funext (singleBand_eq a b)
  unfold localOk
  rw [← rank_eq, ← span_eq]
  simp only [← scan_eq]
  change Generated.program.sceneList.all sceneOk = true
  refine list_all_split 53 first (list_all_split 53 second ?_)
  rw [List.drop_drop]
  refine list_all_split 53 third ?_
  rw [List.drop_drop]
  exact fourth

theorem automatic_total_or_stuck (s : State) :
    ∃ n t, Segment Generated.program s n t ∧ n ≤ rank certificate s ∧
      transition Generated.program t .advance = none ∧ Boundary Generated.program t :=
  @total Generated.program certificate certified s

end
end Clannad.AutoDag
