import Mathlib.Tactic

namespace RankFourCircuitConstruction

theorem pivot_difference (a b t : ℚ)
    (ha : 0 < 1-a*t) (hb : 0 < 1-b*t) :
    (-a*t)/(1-a*t) - (-b*t)/(1-b*t) =
      ((b-a)*t)/((1-a*t)*(1-b*t)) := by
  field_simp [ne_of_gt ha, ne_of_gt hb]
  ring

theorem pivot_before_pin (a t : ℚ) (h : 0 < 1-a*t) :
    (-a*t)/(1-a*t) < 1 := by
  apply (div_lt_iff₀ h).mpr
  linarith

theorem pivot_both_orders (a b t : ℚ) (hab : a < b) (ht : 0 < t)
    (ha : 0 < 1-a*t) (hb : 0 < 1-b*t)
    (ha' : 0 < 1-a*(-t)) (hb' : 0 < 1-b*(-t)) :
    (-b*t)/(1-b*t) < (-a*t)/(1-a*t) ∧
    (-a*(-t))/(1-a*(-t)) < (-b*(-t))/(1-b*(-t)) := by
  constructor
  · have h : 0 < ((b-a)*t)/((1-a*t)*(1-b*t)) :=
      div_pos (mul_pos (sub_pos.mpr hab) ht) (mul_pos ha hb)
    rw [← pivot_difference a b t ha hb] at h
    linarith
  · have h : ((b-a)*(-t))/((1-a*(-t))*(1-b*(-t))) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sub_pos.mpr hab) (neg_lt_zero.mpr ht))
        (mul_pos ha' hb')
    rw [← pivot_difference a b (-t) ha' hb'] at h
    linarith

theorem mixed_pole (n p b : ℚ) (hp : n < p) (hb : n < b) :
    ∃ q : ℚ, n < q ∧ q < p ∧ q < b := by
  have h : n < min p b := lt_min hp hb
  refine ⟨(n+min p b)/2, ?_, ?_, ?_⟩
  · linarith
  · have bound := min_le_left p b
    linarith
  · have bound := min_le_right p b
    linarith

theorem negative_pole (a b p : ℚ) (ha : a < p) (hb : b < p) :
    ∃ q : ℚ, a < q ∧ b < q ∧ q < p := by
  have h : max a b < p := max_lt ha hb
  refine ⟨(max a b+p)/2, ?_, ?_, ?_⟩
  · have bound := le_max_left a b
    linarith
  · have bound := le_max_right a b
    linarith
  · linarith

theorem degree_budget (a b : ℕ) (ha : 3 ≤ a+1) (hb : 3 ≤ b+1)
    (hs : a+b ≤ 4) : a = 2 ∧ b = 2 := by omega

theorem two_side_counts (x y ex ey common : ℕ)
    (hx : ex+3 ≤ 2*x) (hy : ey+3 ≤ 2*y)
    (ht : ex+ey+6 = 2*x+2*y+common) :
    common = 0 ∧ ex+3 = 2*x ∧ ey+3 = 2*y := by omega

theorem root_cut (v e cut : ℕ) (h : cut+2*e = 4*v) :
    4 ≤ cut ↔ e+2 ≤ 2*v := by omega

end RankFourCircuitConstruction
