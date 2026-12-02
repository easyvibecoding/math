import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

open Set
open scoped BigOperators

namespace AttentionMinimum

/-- Directional second derivative of an unnormalised exponential score. -/
theorem exp_score_second (logit : ℝ → ℝ)
    (h₁ : Differentiable ℝ logit) (h₂ : Differentiable ℝ (deriv logit)) (t : ℝ) :
    deriv (deriv (fun s => Real.exp (logit s))) t =
      Real.exp (logit t) * ((deriv logit t) ^ 2 + deriv (deriv logit) t) := by
  have hexp (s : ℝ) : HasDerivAt (fun a => Real.exp (logit a))
      (Real.exp (logit s) * deriv logit s) s :=
    (Real.hasDerivAt_exp (logit s)).comp s (h₁ s).hasDerivAt
  have heq := funext fun t => (hexp t).deriv
  rw [heq]
  rw [((hexp t).mul (h₂ t).hasDerivAt).deriv]
  ring

/-- The lower Taylor estimate on a normalised line segment. -/
theorem lower_taylor_on_unit_segment (f : ℝ → ℝ) (curvature : ℝ)
    (h₁ : Differentiable ℝ f) (h₂ : Differentiable ℝ (deriv f))
    (hcurve : ∀ s ∈ Icc (0 : ℝ) 1, curvature ≤ deriv (deriv f) s) :
    f 0 + deriv f 0 + curvature / 2 ≤ f 1 := by
  let adjusted : ℝ → ℝ := fun s => f s - (curvature / 2) * s ^ 2
  have hfirst : deriv adjusted = fun s => deriv f s - curvature * s := by
    funext s
    dsimp [adjusted]
    rw [deriv_sub (h₁ s) (by fun_prop), deriv_const_mul_field, deriv_pow]
    norm_num
    ring
  have hsecond (s : ℝ) : deriv (deriv adjusted) s = deriv (deriv f) s - curvature := by
    rw [hfirst, deriv_sub (h₂ s) (by fun_prop), deriv_const_mul_field]
    simp
  have hadj : Differentiable ℝ adjusted := by
    unfold adjusted
    fun_prop
  have hderiv : Differentiable ℝ (deriv adjusted) := by
    rw [hfirst]
    fun_prop
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) adjusted :=
    convexOn_of_deriv2_nonneg' (convex_Icc 0 1) hadj.differentiableOn
      hderiv.differentiableOn fun s hs => by
        change 0 ≤ deriv (deriv adjusted) s
        rw [hsecond]
        exact sub_nonneg.mpr (hcurve s hs)
  have hslope := hconv.deriv_le_slope
    (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) zero_lt_one (hadj 0)
  rw [hfirst] at hslope
  simp [slope_def_field, adjusted] at hslope
  linarith

/-- A rational row bound suffices for a symmetric two-by-two Hessian. -/
theorem curvature_of_rows (a b d h x y : ℝ)
    (ha : h + |b| ≤ a) (hd : h + |b| ≤ d) :
    h * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2 := by
  have cross := neg_abs_le (b * x * y)
  rw [abs_mul, abs_mul] at cross
  have am : 2 * |x| * |y| ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have crossBound := mul_le_mul_of_nonneg_left am (abs_nonneg b)
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg x),
    mul_le_mul_of_nonneg_right hd (sq_nonneg y)]

theorem lower_from_point_and_slope (g gx gy h x y : ℝ) (hh : 0 < h)
    (hgap : (gx ^ 2 + gy ^ 2) / (2 * h) ≤ g) :
    0 ≤ g + gx * x + gy * y + (h / 2) * (x ^ 2 + y ^ 2) := by
  have denom : 0 < 2 * h := by positivity
  have hidentity :
      g + gx * x + gy * y + (h / 2) * (x ^ 2 + y ^ 2) =
        (g - (gx ^ 2 + gy ^ 2) / (2 * h)) +
          ((h * x + gx) ^ 2 + (h * y + gy) ^ 2) / (2 * h) := by
    field_simp [hh.ne']
    ring
  rw [hidentity]
  exact add_nonneg (sub_nonneg.mpr hgap)
    (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) denom.le)

/-- Convert the numerator growth along a segment to growth of the readout. -/
theorem readout_growth_on_segment (g : ℝ → ℝ) (h distanceSq beta mass cap : ℝ)
    (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (g0 : g 0 = 0) (slope0 : deriv g 0 = 0)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, h * distanceSq ≤ deriv (deriv g) s)
    (hd : 0 ≤ distanceSq) (hb : 0 ≤ beta)
    (hMass : 0 < mass) (hCap : mass ≤ cap) (hBeta : beta * cap ≤ h / 2) :
    beta * distanceSq ≤ g 1 / mass := by
  have ht := lower_taylor_on_unit_segment g (h * distanceSq) hg hg' hs
  have hbm : beta * mass ≤ h / 2 :=
    (mul_le_mul_of_nonneg_left hCap hb).trans hBeta
  apply (le_div_iff₀ hMass).2
  calc
    _ = (beta * mass) * distanceSq := by ring
    _ ≤ (h / 2) * distanceSq := mul_le_mul_of_nonneg_right hbm hd
    _ ≤ g 1 := by rw [g0, slope0] at ht; linarith

theorem rejected_box_radius (lower floor gap beta distanceSq c radiusSq eps : ℝ)
    (hf : 0 < floor) (hb : 0 < beta) (hround : eps ≤ floor * gap)
    (hlo : floor * (gap + beta * distanceSq) - 2 * c * radiusSq - eps ≤ lower)
    (hreject : lower < 0) :
    distanceSq < (2 * c * radiusSq) / (floor * beta) := by
  apply (lt_div_iff₀ (mul_pos hf hb)).2
  nlinarith

theorem small_box_accepted (lower floor gap c radiusSq eps : ℝ)
    (hlo : floor * gap - 2 * c * radiusSq - eps ≤ lower)
    (hstop : 2 * c * radiusSq + eps ≤ floor * gap) :
    0 ≤ lower := by
  linarith

/-- A binary subdivision evaluates at most two children per rejected parent. -/
theorem visits_of_bounded_levels (rejected : ℕ → ℕ) (depth cap : ℕ)
    (h : ∀ level < depth, rejected level ≤ cap) :
    1 + ∑ level ∈ Finset.range depth, 2 * rejected level ≤ 1 + 2 * cap * depth := by
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ level ∈ Finset.range depth, 2 * cap := by
      exact Finset.sum_le_sum fun level hm =>
        Nat.mul_le_mul_left 2 (h level (Finset.mem_range.mp hm))
    _ = 2 * cap * depth := by simp [Nat.mul_comm]

end AttentionMinimum
