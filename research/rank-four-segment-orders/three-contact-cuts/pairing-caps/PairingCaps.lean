import Mathlib.Tactic

namespace RankFourPairingCaps

theorem four_cut_two_ports (p q : ℕ)
    (htotal : p + q = 4) (hp : 6 ≤ 4 + p) (hq : 6 ≤ 4 + q) :
    p = 2 ∧ q = 2 := by
  omega

theorem five_cut_odd_ports (n e p : ℕ)
    (hp : p ≤ 4) (hcut : 4 * n = 5 + 2 * e + p) :
    p = 1 ∨ p = 3 := by
  omega

theorem five_cut_one_cubic (n e p : ℕ)
    (hp : p ≤ 2) (hcut : 4 * n = 5 + 2 * e + p) :
    p = 1 := by
  omega

theorem affine_segment_positive (left right t : ℚ)
    (hl : 0 < left) (hr : 0 < right) (ht : 0 ≤ t) (hu : t ≤ 1) :
    0 < (1 - t) * left + t * right := by
  rcases eq_or_lt_of_le ht with zero | pos
  · rw [← zero]
    simpa using hl
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hu) (le_of_lt hl)) (mul_pos pos hr)

end RankFourPairingCaps
