import Mathlib.Tactic

namespace RankFourStripRings

theorem intersectionNumerator
    (e ai aj bi bj fi fj x y : ℝ)
    (hi : y = bi + e*(fi + ai*x))
    (hj : x = bj + e*(fj + aj*y)) :
    (1-e^2*ai*aj)*x = bj+e*(fj+aj*bi)+e^2*aj*fi := by
  linear_combination hj + e*aj*hi

theorem touchDifference
    (a b h level f g : ℝ) (shift : g-f = -(b-a)*h) :
    (g+b*level)-(f+a*level) = (b-a)*(level-h) := by
  linear_combination shift

theorem touchResolvesBothRows {d h w : ℝ}
    (hd : 0 < d) (hw : 0 < w) :
    d*((h-w)-h) < 0 ∧ 0 < d*((h+w)-h) := by
  constructor
  · have hs : (h-w)-h < 0 := by linarith
    exact mul_neg_of_pos_of_neg hd hs
  · have hs : 0 < (h+w)-h := by linarith
    exact mul_pos hd hs

theorem reversalInGap {left threshold right : ℝ}
    (hl : left < threshold) (hr : threshold < right) :
    0 < -(left-threshold) ∧ -(right-threshold) < 0 := by
  constructor <;> linarith

theorem twoCutSigns (a b : ℝ) (h : b = -a) (ha : a ≠ 0) :
    a*b < 0 := by
  rw [h, mul_neg]
  exact neg_neg_of_pos (mul_self_pos.mpr ha)

end RankFourStripRings
