import Mathlib.Tactic

namespace RankFourTwoClosed

theorem distance_product (p q a b : ℚ) :
    ((p+q)-(a+b))*((q-p)-(b-a)) = (q-b)^2 - (p-a)^2 := by ring

theorem red_intersection (d m : ℚ) (h : 0 < d*m) : -d/m < 0 := by
  rcases (mul_pos_iff.mp h) with ⟨hd,hm⟩ | ⟨hd,hm⟩
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hd) hm
  · exact div_neg_of_pos_of_neg (neg_pos.mpr hd) hm

theorem private_interval (a b c d : ℚ) (ha : a ≤ b) (hb : b < c) (hc : c ≤ d) :
    a < c ∧ a < d ∧ b < c ∧ b < d := by
  exact ⟨lt_of_le_of_lt ha hb, lt_of_le_of_lt ha (lt_of_lt_of_le hb hc),
          hb, lt_of_lt_of_le hb hc⟩

theorem nested_terminal (a b x y : ℚ) (ha : a < x) (hm : x < y) (hb : y < b) :
    max a x < min b y := by
  rw [max_eq_right ha.le, min_eq_right hb.le]
  exact hm

theorem monotone_straddle_obstruction {pa px pb qa qx qb : ℚ}
    (ha : pa ≤ px) (hb : px ≤ pb)
    (hax : |qx - qa| < |px - pa|) (hxb : |qb - qx| < |pb - px|) :
    |qb - qa| < |pb - pa| := by
  rw [abs_of_nonneg (sub_nonneg.mpr ha)] at hax
  rw [abs_of_nonneg (sub_nonneg.mpr hb)] at hxb
  rw [abs_of_nonneg (sub_nonneg.mpr (ha.trans hb))]
  have ht := abs_add_le (qb - qx) (qx - qa)
  rw [show qb - qx + (qx - qa) = qb - qa by ring] at ht
  linarith

theorem paired_terminal_order {a t b c : ℚ}
    (hab : a < b) (htc : t < c)
    (ha : ¬ (t < a ∧ a < b)) (hc : ¬ (t < c ∧ c < b))
    (hat : a ≠ t) (hbc : b ≠ c) : a < t ∧ b < c := by
  exact ⟨lt_of_le_of_ne (le_of_not_gt fun h => ha ⟨h,hab⟩) hat,
    lt_of_le_of_ne (le_of_not_gt fun h => hc ⟨htc,h⟩) hbc⟩

theorem interpolate_two_hubs (a b : ℚ) (h : a ≠ b) :
    ∃ s c : ℚ, a*s+c = 0 ∧ b*s+c = b := by
  refine ⟨b/(b-a), -a*(b/(b-a)), ?_, ?_⟩
  · ring
  · field_simp [sub_ne_zero.mpr h.symm]
    ring

theorem five_cut_separates_cubics (n inner cubics : ℕ)
    (h : 4*n = 2*inner+5+cubics) (hc : cubics ≤ 2) : cubics = 1 := by
  omega

end RankFourTwoClosed
