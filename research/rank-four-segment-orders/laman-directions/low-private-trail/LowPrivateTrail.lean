import Mathlib.Tactic

namespace RankFourLowPrivate

def ordinate (a y₀ p : ℚ) : ℚ := a * p * y₀ / (2 + a * p)

theorem bridge_intersection (a y₀ p : ℚ) (h : 2 + a * p ≠ 0) :
    2 * ordinate a y₀ p = -a * p * (ordinate a y₀ p - y₀) := by
  unfold ordinate
  field_simp
  ring

theorem bridge_difference (a y₀ p₁ p₂ : ℚ)
    (h₁ : 2 + a * p₁ ≠ 0) (h₂ : 2 + a * p₂ ≠ 0) :
    ordinate a y₀ p₂ - ordinate a y₀ p₁ =
      2 * a * y₀ * (p₂ - p₁) / ((2 + a * p₁) * (2 + a * p₂)) := by
  unfold ordinate
  field_simp
  ring

theorem bridge_order (a y₀ p₁ p₂ : ℚ) (h₁ : 0 < 2 + a * p₁)
    (h₂ : 0 < 2 + a * p₂) :
    ordinate a y₀ p₁ < ordinate a y₀ p₂ ↔ 0 < a * y₀ * (p₂ - p₁) := by
  rw [← sub_pos, bridge_difference a y₀ p₁ p₂ (ne_of_gt h₁) (ne_of_gt h₂),
    div_pos_iff_of_pos_right (mul_pos h₁ h₂)]
  have hfactor : 2 * a * y₀ * (p₂ - p₁) = 2 * (a * y₀ * (p₂ - p₁)) := by
    ring
  rw [hfactor, mul_pos_iff_of_pos_left (by norm_num : (0 : ℚ) < 2)]

end RankFourLowPrivate
