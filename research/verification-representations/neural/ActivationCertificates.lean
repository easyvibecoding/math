import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace ActivationCertificates

theorem relu_polynomial_constraints (t y : ℝ) :
    (∃ s r : ℝ, y = s ^ 2 ∧ y - t = r ^ 2 ∧ s * r = 0) ↔ y = max t 0 := by
  constructor
  · rintro ⟨s, r, hy, hyt, hsr⟩
    rcases mul_eq_zero.mp hsr with hs | hr
    · have hy₀ : y = 0 := by simpa [hs] using hy
      have ht : t ≤ 0 := by nlinarith [sq_nonneg r]
      rw [max_eq_right ht, hy₀]
    · have hyt₀ : y - t = 0 := by simpa [hr] using hyt
      have ht : 0 ≤ t := by nlinarith [sq_nonneg s]
      rw [max_eq_left ht]
      linarith
  · intro hy
    subst y
    by_cases ht : 0 ≤ t
    · rw [max_eq_left ht]
      exact ⟨Real.sqrt t, 0, (Real.sq_sqrt ht).symm, by norm_num, by norm_num⟩
    · have hneg : t ≤ 0 := le_of_lt (lt_of_not_ge ht)
      rw [max_eq_right hneg]
      exact ⟨0, Real.sqrt (-t), by norm_num, by simpa using
        (Real.sq_sqrt (neg_nonneg.mpr hneg)).symm, by norm_num⟩

theorem softmax_order (zi zj mass : ℝ) (hm : 0 < mass) :
    Real.exp zi / mass < Real.exp zj / mass ↔ zi < zj := by
  rw [div_lt_div_iff_of_pos_right hm, Real.exp_lt_exp]

theorem sigmoid_threshold (t theta : ℝ) (h0 : 0 < theta) (h1 : theta < 1) :
    theta ≤ Real.exp t / (1 + Real.exp t) ↔ Real.log (theta / (1 - theta)) ≤ t := by
  have hp := Real.exp_pos t
  have hcomp : 0 < 1 - theta := sub_pos.mpr h1
  have hratio : 0 < theta / (1 - theta) := div_pos h0 hcomp
  have hcriterion : Real.log (theta / (1 - theta)) ≤ t ↔
      theta / (1 - theta) ≤ Real.exp t := by
    rw [← Real.exp_le_exp, Real.exp_log hratio]
  rw [le_div_iff₀ (by linarith : 0 < 1 + Real.exp t)]
  rw [hcriterion, div_le_iff₀ hcomp]
  constructor <;> intro h <;> nlinarith

theorem binary_softmax_identity (a b : ℝ) :
    Real.exp a / (Real.exp a + Real.exp b) =
      Real.exp (a - b) / (1 + Real.exp (a - b)) := by
  rw [Real.exp_sub]
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  have hd : 0 < 1 + Real.exp a / Real.exp b := by positivity
  field_simp [ne_of_gt (add_pos ha hb), ne_of_gt hb, ne_of_gt hd]
  ring

theorem attention_margin (u : ℝ) :
    (u ^ 2 + 1) / (u ^ 2 + u + 1) - 2 / 3 =
      (u - 1) ^ 2 / (3 * (u ^ 2 + u + 1)) := by
  have hd : 0 < u ^ 2 + u + 1 := by nlinarith [sq_nonneg (u + 1 / 2)]
  field_simp [ne_of_gt hd]
  ring

theorem sigmoid_agreement_margin (u : ℝ) (hu : 0 < u) :
    (u ^ 2 + 1) / (1 + u) ^ 2 - 1 / 2 =
      (u - 1) ^ 2 / (2 * (1 + u) ^ 2) := by
  have hd : 1 + u ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem product_threshold (threshold : ℝ) (ht : 0 ≤ threshold) (values : List ℝ)
    (h : ∀ v ∈ values, threshold ≤ v) :
    threshold ^ values.length ≤ values.prod := by
  induction values with
  | nil => simp
  | cons v rest ih =>
    have hv : threshold ≤ v := h v (by simp)
    have hr : threshold ^ rest.length ≤ rest.prod := ih (by
      intro w hw
      exact h w (by simp [hw]))
    simpa [pow_succ', List.prod_cons] using
      mul_le_mul hv hr (pow_nonneg ht _) (le_trans ht hv)

end ActivationCertificates

#print axioms ActivationCertificates.relu_polynomial_constraints
#print axioms ActivationCertificates.softmax_order
#print axioms ActivationCertificates.sigmoid_threshold
#print axioms ActivationCertificates.binary_softmax_identity
#print axioms ActivationCertificates.attention_margin
#print axioms ActivationCertificates.sigmoid_agreement_margin
#print axioms ActivationCertificates.product_threshold
