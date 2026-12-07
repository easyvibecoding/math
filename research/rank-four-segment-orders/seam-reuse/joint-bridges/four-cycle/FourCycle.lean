import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourCycle

private def prescriptions (n : Nat) : List (List Nat) := do
  let a ← List.range n
  let b ← List.range n
  let c ← List.range n
  let d ← List.range n
  pure [a, b, c, d]

private def countUnsplit (k : Nat) : Nat :=
  ((prescriptions 4).filter fun labels => labels.count 3 == k).length

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem prescriptionCounts :
    (prescriptions 3).length = 81 ∧ (prescriptions 4).length = 256 ∧
      (List.range 5).map countUnsplit = [81,108,54,12,1] := by
  decide

theorem pivotAtNegativeAnchorDecreasesSlope {a b r newR : ℝ}
    (ha : a < 0) (hr : newR < r) :
    (b-newR)/a < (b-r)/a := by
  simp only [div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (sub_lt_sub_left hr b) (inv_neg''.mpr ha)

theorem descendingCenterAtNegativeCrossing {a r k w₀ w₁ : ℝ}
    (ha : a < 0) (hk : 0 < k) (h₀ : 0 ≤ w₀) (h₁ : w₁ ≤ 0)
    (hCross : r+k*a = w₀+w₁*a) : 0 < r := by
  have belowIntercept := mul_neg_of_pos_of_neg hk ha
  have aboveBaseline := mul_nonneg_of_nonpos_of_nonpos h₁ ha.le
  linarith

theorem pivotCounterexample :
    ((7/100 : ℝ)+1/40)/(-1/100) = -19/2 ∧
    ((1/5 : ℝ)+1/40)/(-19/2-2) = -9/460 ∧
    ((1/10 : ℝ)+1/40)/(-1/20) = -5/2 ∧
    ((1/4 : ℝ)+1/40)/(-5/2-1) = -11/140 := by
  norm_num

#print axioms prescriptionCounts
#print axioms pivotAtNegativeAnchorDecreasesSlope
#print axioms descendingCenterAtNegativeCrossing
#print axioms pivotCounterexample

end RankFourCycle
