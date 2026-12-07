import Mathlib.Tactic

namespace RankFourOneSidedCorner

theorem anchor_alignment (a b c d eps : ℚ) (ha : a ≠ 0) (hd : d ≠ 0) :
    a * (-eps * (b + c) / (a * d)) * d + eps * b + eps * c = 0 := by
  field_simp [ha, hd]
  ring

theorem positive_frame (a b c eps : ℚ)
    (he : 0 ≤ eps) (hbound : eps * |b + c| < a) :
    0 < a + eps * b + eps * c := by
  have hl : -(eps * |b+c|) ≤ eps*(b+c) := by
    have hx := (neg_abs_le (b+c))
    calc
      -(eps * |b+c|) = eps*(-|b+c|) := by ring
      _ ≤ eps*(b+c) := mul_le_mul_of_nonneg_left hx he
  linarith

theorem positive_segment (a b t : ℚ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t) (h1 : t ≤ 1) : 0 < (1-t)*a+t*b := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simpa using ha
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr h1) ha.le) (mul_pos ht hb)

end RankFourOneSidedCorner
