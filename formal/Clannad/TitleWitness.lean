import Clannad.Generated.TitleEncoding

namespace Clannad.TitleGuards.Steam

/-! The witness words store original bit 520 at bit zero, 522 at bit one,
    and so on. Each field stores the index in its value table, not the
    register value. This includes the negative value in G[0]. -/

abbrev Field := Nat × List Nat × List Int

def layoutOk (layout : List Field) : Bool :=
  layout.flatMap (·.2.1) == List.range' 520 diagram.width 2 &&
  (layout.map Prod.fst).eraseDups.length == layout.length &&
  layout.all fun (_,bits,values) =>
    values.head? == some 0 && values.eraseDups.length == values.length &&
    values.length ≤ 2^bits.length

def fieldIndex (word : Nat) (bits : List Nat) : Nat :=
  bits.foldr (fun i n => (if word.testBit ((i-520)/2) then 1 else 0) + 2*n) 0

def encodable (word : Nat) : Bool :=
  word < 2^diagram.width &&
    fields.all fun (_,bits,values) => fieldIndex word bits < values.length

def input (word : Nat) := (List.range diagram.width).map word.testBit

def accept (word : Nat) : Bool :=
  encodable word && eval diagram.nodes (input word) 31205 == 1

def witnessOk (row : Nat × Nat) : Bool :=
  accept row.2 && signature diagram.nodes (input row.2) guardRoots == row.1

def imageMask (vs : List Nat) := vs.foldr (fun v m => 2^v ||| m) 0

theorem imageMask_spec (vs : List Nat) (v : Nat) :
    (imageMask vs).testBit v = true ↔ v ∈ vs := by
  induction vs with
  | nil => simp [imageMask]
  | cons x xs ih =>
    change (2^x ||| imageMask xs).testBit v = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,
      List.mem_cons,eq_comm (a := x)]

set_option maxHeartbeats 0
set_option maxRecDepth 50000

-- Independent reductions bound the kernel's working set.
private def batch (offset : Nat) := ((representatives.drop offset).take 6).all witnessOk
private theorem batch0 : batch 0 = true := by decide +kernel
private theorem batch6 : batch 6 = true := by decide +kernel
private theorem batch12 : batch 12 = true := by decide +kernel
private theorem batch18 : batch 18 = true := by decide +kernel
private theorem batch24 : batch 24 = true := by decide +kernel
private theorem batch30 : batch 30 = true := by decide +kernel
private theorem batch36 : batch 36 = true := by decide +kernel

theorem witnesses : representatives.all witnessOk = true := by
  have split (xs : List (Nat × Nat)) (head : (xs.take 6).all witnessOk = true)
      (tail : (xs.drop 6).all witnessOk = true) : xs.all witnessOk = true := by
    rw [← List.take_append_drop 6 xs, List.all_append, head, tail]
    rfl
  refine split _ batch0 ?_
  refine split _ batch6 ?_
  rw [List.drop_drop]
  refine split _ batch12 ?_
  rw [List.drop_drop]
  refine split _ batch18 ?_
  rw [List.drop_drop]
  refine split _ batch24 ?_
  rw [List.drop_drop]
  refine split _ batch30 ?_
  rw [List.drop_drop]
  exact batch36

end Clannad.TitleGuards.Steam
