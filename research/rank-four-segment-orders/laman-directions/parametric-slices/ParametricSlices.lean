import Mathlib.Tactic

namespace RankFourParametricSlices

def denom (r s t : ℝ) : ℝ := t*s + r*(r+s-t)

noncomputable def normalize (r s t : ℝ) : ℝ := 2*t*s / denom r s t

theorem normalize_denom_pos (r s t : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hlo : 0 ≤ t) (hhi : t ≤ r+s) : 0 < denom r s t := by
  rcases eq_or_lt_of_le hlo with ht | ht
  · subst t
    simpa [denom] using mul_pos hr (add_pos hr hs)
  · exact add_pos_of_pos_of_nonneg (mul_pos ht hs)
      (mul_nonneg hr.le (sub_nonneg.mpr hhi))

theorem normalize_strict (r s x y : ℝ) (hr : 0 < r) (hs : 0 < s)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ r+s) :
    normalize r s x < normalize r s y := by
  have dx := normalize_denom_pos r s x hr hs hx (hxy.le.trans hy)
  have dy := normalize_denom_pos r s y hr hs (hx.trans hxy.le) hy
  apply (div_lt_div_iff₀ dx dy).mpr
  have ident : (2*y*s)*denom r s x - (2*x*s)*denom r s y =
      2*r*s*(r+s)*(y-x) := by
    unfold denom
    ring
  have pos : 0 < 2*r*s*(r+s)*(y-x) :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hr) hs) (add_pos hr hs))
      (sub_pos.mpr hxy)
  rw [← ident] at pos
  exact sub_pos.mp pos

theorem normalize_anchors (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    normalize r s 0 = 0 ∧ normalize r s r = 1 ∧ normalize r s (r+s) = 2 := by
  have dr := normalize_denom_pos r s r hr hs hr.le (le_add_of_nonneg_right hs.le)
  have de := normalize_denom_pos r s (r+s) hr hs (add_pos hr hs).le le_rfl
  refine ⟨by simp [normalize], ?_, ?_⟩
  · unfold normalize
    field_simp [ne_of_gt dr]
    simp [denom]
    ring
  · unfold normalize
    field_simp [ne_of_gt de]
    simp [denom]
    ring

theorem projective_row (a b c d m q t : ℝ) (h : c*t+d ≠ 0) :
    (c*t+d)*(m*((a*t+b)/(c*t+d))+q) =
      (a*m+c*q)*t+(b*m+d*q) := by
  field_simp [h]
  ring

theorem slice_det (u : ℝ) :
    (u-1)*(4-2*u-2)*(3-1) - (u-1-1)*(4-2*u)*(3-2) = 4-2*u^2 := by
  ring

end RankFourParametricSlices
