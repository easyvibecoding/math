import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace PostNormAttention

/-- Scalar output of two-position softmax with logits `(t, 0)` and values `(1, 0)`. -/
noncomputable def logistic (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

theorem logistic_eq_softmax (t : ℝ) :
    logistic t = Real.exp t / (Real.exp t + Real.exp 0) := by
  have hp : 0 < Real.exp t := Real.exp_pos _
  have hq : 0 < 1 + (Real.exp t)⁻¹ := by positivity
  have hr : 0 < Real.exp t + 1 := by positivity
  unfold logistic
  rw [Real.exp_neg, Real.exp_zero]
  field_simp [hp.ne', hq.ne', hr.ne']

theorem logistic_mono : Monotone logistic := by
  intro a b hab
  unfold logistic
  exact one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Real.exp_le_exp.mpr (neg_le_neg hab)) 1)

private theorem logistic_nonneg (t : ℝ) : 0 ≤ logistic t := by
  unfold logistic
  positivity

private theorem logistic_le_one (t : ℝ) : logistic t ≤ 1 := by
  unfold logistic
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [Real.exp_pos (-t)]

theorem doubling_gap (t : ℝ) : |logistic (2 * t) - logistic t| ≤ 1 / 6 := by
  let d := 2 * logistic t - 1
  have hd : |d| ≤ 1 := by
    apply abs_le.mpr
    dsimp [d]
    constructor <;> linarith [logistic_nonneg t, logistic_le_one t]
  have hexp : Real.exp (-(2 * t)) = (Real.exp (-t)) ^ 2 := by
    rw [show -(2 * t) = -t + -t by ring, Real.exp_add, pow_two]
  have hid : logistic (2 * t) - logistic t = d * (1 - d ^ 2) / (2 * (1 + d ^ 2)) := by
    dsimp [d, logistic]
    rw [hexp]
    have h1 : 0 < 1 + Real.exp (-t) := by positivity
    have h2 : 0 < 1 + Real.exp (-t) ^ 2 := by positivity
    have h3 : 0 < 1 + (2 * (1 / (1 + Real.exp (-t))) - 1) ^ 2 := by positivity
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  have hs : 0 ≤ 1 - d ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw [sq_abs] at hsq
    linarith
  have hden : 0 < 2 * (1 + d ^ 2) := by positivity
  rw [hid, abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos hden, ← sq_abs d]
  apply (div_le_iff₀ (by positivity)).mpr
  have hpoly : 0 ≤ (1 - 2 * |d|) ^ 2 + |d| * ((1 - |d|) ^ 3 + |d| ^ 3) := by
    have hsub : 0 ≤ 1 - |d| := sub_nonneg.mpr hd
    positivity
  nlinarith

theorem shared_gap (t a : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    |logistic t - logistic (a * t)| ≤ 1 / 6 := by
  have hb := doubling_gap t
  by_cases ht : 0 ≤ t
  · have h₁ : logistic t ≤ logistic (a * t) := logistic_mono
      (by simpa using mul_le_mul_of_nonneg_right ha1 ht)
    have h₂ : logistic (a * t) ≤ logistic (2 * t) := logistic_mono
      (mul_le_mul_of_nonneg_right ha2 ht)
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith [(abs_le.mp hb).2]
  · have hn : t ≤ 0 := le_of_not_ge ht
    have h₁ : logistic (a * t) ≤ logistic t := logistic_mono
      (by simpa using mul_le_mul_of_nonpos_right ha1 hn)
    have h₂ : logistic (2 * t) ≤ logistic (a * t) := logistic_mono
      (mul_le_mul_of_nonpos_right ha2 hn)
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [(abs_le.mp hb).1]

noncomputable def residualFirst (t a : ℝ) : ℝ :=
  1 / 4 + logistic t - logistic (a * t)

noncomputable def mean3 (x y z : ℝ) : ℝ := (x + y + z) / 3

noncomputable def variance3PlusEpsilon (x y z : ℝ) : ℝ :=
  let mean := mean3 x y z
  ((x - mean) ^ 2 + (y - mean) ^ 2 + (z - mean) ^ 2) / 3 + 1 / 16

/-- Population variance for the residual vector `(z, 0, 1/16)`, plus epsilon. -/
noncomputable def variancePlusEpsilon (z : ℝ) : ℝ :=
  variance3PlusEpsilon z 0 (1 / 16)

noncomputable def logit3 (x y z coordinate : ℝ) : ℝ :=
  (coordinate - mean3 x y z) / Real.sqrt (variance3PlusEpsilon x y z)

/-- Identity final classifier with LayerNorm gain one and bias zero. -/
noncomputable def logit (z coordinate : ℝ) : ℝ := logit3 z 0 (1 / 16) coordinate

private theorem denom3_pos (x y z : ℝ) : 0 < Real.sqrt (variance3PlusEpsilon x y z) := by
  apply Real.sqrt_pos.2
  unfold variance3PlusEpsilon
  positivity

private theorem denom_pos (z : ℝ) : 0 < Real.sqrt (variancePlusEpsilon z) := by
  exact denom3_pos z 0 (1 / 16)

theorem robust_margin (t a : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2) :
    1 / 20 < logit (residualFirst t a) (residualFirst t a) - logit (residualFirst t a) 0 ∧
    1 / 20 < logit (residualFirst t a) (residualFirst t a) - logit (residualFirst t a) (1 / 16) := by
  let z := residualFirst t a
  have hgap := abs_le.mp (shared_gap t a ha1 ha2)
  have hzlo : 1 / 12 ≤ z := by dsimp [z, residualFirst]; linarith [hgap.1]
  have hzhi : z ≤ 5 / 12 := by dsimp [z, residualFirst]; linarith [hgap.2]
  have hzp : 0 ≤ z := by linarith
  have hzsq : z ^ 2 ≤ (5 / 12 : ℝ) ^ 2 := pow_le_pow_left₀ hzp hzhi 2
  have hV : variancePlusEpsilon z < (2 / 5 : ℝ) ^ 2 := by
    unfold variancePlusEpsilon variance3PlusEpsilon mean3
    nlinarith [sq_nonneg ((z + 1 / 16) / 3)]
  have hsqrt := (Real.sqrt_lt' (show (0 : ℝ) < 2 / 5 by norm_num)).2 hV
  change 1 / 20 < logit z z - logit z 0 ∧
    1 / 20 < logit z z - logit z (1 / 16)
  unfold logit logit3
  constructor <;> rw [← sub_div] <;> apply (lt_div_iff₀ (denom_pos z)).2 <;> linarith

/-- The same margin persists after a bounded additive branch at the final pre-LayerNorm interface. -/
theorem robust_margin_with_residual_edit (t a d0 d1 d2 : ℝ) (ha1 : 1 ≤ a) (ha2 : a ≤ 2)
    (hd0 : |d0| ≤ 1 / 1000) (hd1 : |d1| ≤ 1 / 1000) (hd2 : |d2| ≤ 1 / 1000) :
    let x := residualFirst t a + d0
    let y := d1
    let z := 1 / 16 + d2
    1 / 20 < logit3 x y z x - logit3 x y z y ∧
    1 / 20 < logit3 x y z x - logit3 x y z z := by
  dsimp only
  set x := residualFirst t a + d0 with hx
  set z := 1 / 16 + d2 with hz
  have hgap := abs_le.mp (shared_gap t a ha1 ha2)
  have h1 := abs_le.mp hd0
  have h2 := abs_le.mp hd1
  have h3 := abs_le.mp hd2
  have hxlo : 1 / 12 - 1 / 1000 ≤ x := by rw [hx, residualFirst]; linarith [hgap.1, h1.1]
  have hxhi : x ≤ 5 / 12 + 1 / 1000 := by rw [hx, residualFirst]; linarith [hgap.2, h1.2]
  have hzlo : 1 / 16 - 1 / 1000 ≤ z := by rw [hz]; linarith [h3.1]
  have hzhi : z ≤ 1 / 16 + 1 / 1000 := by rw [hz]; linarith [h3.2]
  have hxsq := pow_le_pow_left₀ (show 0 ≤ x by linarith) hxhi 2
  have hysq := pow_le_pow_left₀ (abs_nonneg d1) hd1 2
  rw [sq_abs] at hysq
  have hzpos : 0 ≤ z := le_trans (show (0 : ℝ) ≤ 1 / 16 - 1 / 1000 by norm_num) hzlo
  have hzsq := pow_le_pow_left₀ hzpos hzhi 2
  have hV : variance3PlusEpsilon x d1 z < (9 / 25 : ℝ) ^ 2 := by
    unfold variance3PlusEpsilon mean3
    nlinarith [sq_nonneg ((x + d1 + z) / 3)]
  have hsqrt := (Real.sqrt_lt' (show (0 : ℝ) < 9 / 25 by norm_num)).2 hV
  unfold logit3
  constructor <;> rw [← sub_div] <;> apply (lt_div_iff₀ (denom3_pos x d1 z)).2 <;>
    linarith [h2.2]

theorem key_edit_counterexample :
    logit (residualFirst (-7 / 8) 0) (residualFirst (-7 / 8) 0) <
      logit (residualFirst (-7 / 8) 0) (1 / 16) := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 7 / 8 by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  have hexp : (7 / 3 : ℝ) < Real.exp (7 / 8) := by linarith
  have hlo : logistic (-7 / 8) < 3 / 10 := by
    unfold logistic
    rw [show (-(-7 / 8) : ℝ) = 7 / 8 by ring]
    apply (div_lt_iff₀ (by positivity)).2
    linarith
  have hzero : logistic 0 = 1 / 2 := by norm_num [logistic, Real.exp_zero]
  have hz : residualFirst (-7 / 8) 0 < 1 / 16 := by
    unfold residualFirst
    rw [zero_mul, hzero]
    linarith
  unfold logit logit3
  exact (div_lt_div_iff_of_pos_right (denom_pos _)).2 (by linarith)

/-- The Cartesian product of the separately attainable head outputs contains a bad point. -/
theorem independent_box_counterexample :
    let z := 1 / 4 + logistic (-1) - logistic 2
    logit z z < logit z 0 := by
  have hExp1 : (2 : ℝ) < Real.exp 1 := by
    have h := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
    linarith
  have hExp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp 1 - 2)]
  have hFirst : logistic (-1) < (1 / 3 : ℝ) := by
    unfold logistic
    rw [neg_neg]
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hSecond : (4 / 5 : ℝ) < logistic 2 := by
    rw [logistic_eq_softmax, Real.exp_zero]
    exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
  dsimp
  unfold logit logit3
  exact (div_lt_div_iff_of_pos_right (denom_pos _)).2 (by linarith)

end PostNormAttention

#print axioms PostNormAttention.robust_margin
#print axioms PostNormAttention.robust_margin_with_residual_edit
#print axioms PostNormAttention.key_edit_counterexample
#print axioms PostNormAttention.independent_box_counterexample
