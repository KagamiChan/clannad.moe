import Clannad.Semantics

namespace Clannad.AutoDag

/-- Piecewise unit-slope countdown. The tree needs no ordering invariant.
    A branch selects the right subtree at the split PC. -/
inductive Bands where
  | stop (intercept : Nat)
  | split (pc : Nat) (left right : Bands)

def Bands.rank : Bands → Nat → Nat
  | .stop k, i => k - i
  | .split j l r, i => if i < j then l.rank i else r.rank i

/-- A packed narration and its successor must lie on a single countdown. -/
def Bands.span : Bands → Nat → Nat → Bool
  | .stop k, _, hi => hi ≤ k
  | .split j l r, lo, hi =>
    if hi < j then l.span lo hi else j ≤ lo && r.span lo hi

theorem Bands.decrease {a : Bands} {lo hi i : Nat} (ok : a.span lo hi = true)
    (left : lo ≤ i) (right : i < hi) : a.rank (i+1) < a.rank i := by
  induction a with
  | stop k =>
    simp only [span, decide_eq_true_eq] at ok
    simp only [rank]
    omega
  | split j l r il ir =>
    simp only [span] at ok
    split at ok
    · simp only [rank, if_pos (show i + 1 < j by omega), if_pos (show i < j by omega)]
      exact il ok
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [rank, if_neg (show ¬i + 1 < j by omega), if_neg (show ¬i < j by omega)]
      exact ir ok.2

end Clannad.AutoDag
