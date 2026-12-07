import Mathlib.Tactic

namespace RankFourLamanDirections

theorem abscissa_error (a b da db t : ℚ) (h : b + a*t = 0)
    (hn : a+da ≠ 0) :
    -(b+db)/(a+da)-t = -(db+t*da)/(a+da) := by
  have hb : b = -a*t := by linarith only [h]
  rw [hb]
  field_simp
  ring

theorem coordinate_min_lt (a b c d : ℚ) (hab : a < b) (hcd : c < d) :
    min a c < min b d := by
  exact lt_min (lt_of_le_of_lt (min_le_left a c) hab)
    (lt_of_le_of_lt (min_le_right a c) hcd)

theorem sign_interpolation (positive negative : ℚ)
    (hp : 0 < positive) (hn : negative < 0) :
    let weight := positive/(positive-negative)
    0 < weight ∧ weight < 1 ∧
      (1-weight)*positive + weight*negative = 0 := by
  dsimp
  have den : 0 < positive-negative := sub_pos.mpr (lt_trans hn hp)
  refine ⟨div_pos hp den, (div_lt_one den).mpr ?_, ?_⟩
  · linarith
  · field_simp
    ring

end RankFourLamanDirections
