namespace Clannad.Farkas

/-- Coefficients and valuations have implicit trailing zeros. -/
def dot : List Int → List Int → Int
  | a :: as, x :: xs => a*x + dot as xs
  | _, _ => 0

structure Row where
  coeff : List Int
  bound : Int

def Row.holds (r : Row) (x : List Int) := dot r.coeff x ≤ r.bound

private def axpy (k : Int) : List Int → List Int → List Int
  | [], ys => ys
  | a :: as, [] => k*a :: axpy k as []
  | a :: as, b :: bs => (k*a+b) :: axpy k as bs

private theorem linear (k : Int) (a b x : List Int) :
    dot (axpy k a b) x = k * dot a x + dot b x := by
  induction a generalizing b x with
  | nil => simp [axpy,dot]
  | cons a as ih =>
    cases x with
    | nil => cases b <;> simp [dot,axpy]
    | cons u us =>
      cases b <;> simp [axpy, dot, ih, Int.mul_add, Int.add_mul, Int.mul_assoc] <;> omega

/-- Multipliers are natural numbers by construction. A length mismatch fails. -/
def combine : List Row → List Nat → Option Row
  | [], [] => some ⟨[],0⟩
  | r :: rs, n :: ns => do
    let s ← combine rs ns
    return ⟨axpy n r.coeff s.coeff, n * r.bound + s.bound⟩
  | _, _ => none

def check (rows : List Row) (weights : List Nat) : Bool :=
  (combine rows weights).any fun r => r.coeff.all (· == 0) && r.bound ≤ -1

private theorem combine_sound {rows : List Row} {ns : List Nat} {r : Row} {x : List Int}
    (ok : combine rows ns = some r) (sat : ∀ a ∈ rows, a.holds x) : r.holds x := by
  induction rows generalizing ns r with
  | nil => cases ns <;> cases ok; simp [Row.holds,dot]
  | cons a rows ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      cases h : combine rows ns with
      | none => simp [combine,h] at ok
      | some b =>
        simp [combine,h] at ok
        subst r
        simp only [Row.holds,linear]
        exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (sat a (by simp)) (Int.ofNat_nonneg n))
          (ih h fun z hz => sat z (List.mem_cons_of_mem _ hz))

theorem refute {rows : List Row} {ns : List Nat} (ok : check rows ns = true)
    (x : List Int) : ¬ ∀ r ∈ rows, r.holds x := by
  intro sat
  cases h : combine rows ns with
  | none => simp [check,h] at ok
  | some r =>
    have le := combine_sound h sat
    simp only [check,h,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
    have zero : ∀ a : List Int, a.all (· == 0) = true → ∀ y, dot a y = 0 := by
      intro a
      induction a with
      | nil => simp [dot]
      | cons v vs ih =>
        simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]
        rintro ⟨rfl,hv⟩ y
        cases y <;> simp [dot,ih hv]
    unfold Row.holds at le
    rw [zero _ ok.1] at le
    omega

end Clannad.Farkas
