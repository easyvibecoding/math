import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic

open Complex Metric Set
open scoped Real NNReal

namespace CouplingTube

/-- A radius-independent circle estimate for the normalized Taylor coefficient. -/
theorem norm_cauchy_coefficient (f : ℂ → ℂ) (c : ℂ) {r M : ℝ}
    (hr : 0 < r) (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖cauchyPowerSeries f c r k‖ ≤ M * r⁻¹ ^ k := by
  rw [cauchyPowerSeries, ContinuousMultilinearMap.norm_mkPiRing]
  have bound (z : ℂ) (hz : z ∈ sphere c r) :
      ‖(z - c)⁻¹ ^ k • (z - c)⁻¹ • f z‖ ≤ r⁻¹ ^ k * r⁻¹ * M := by
    have hz' : ‖z - c‖ = r := by simpa [mem_sphere, dist_eq_norm] using hz
    simp only [norm_smul, norm_pow, norm_inv, hz']
    have h := mul_le_mul_of_nonneg_left (hM z hz)
      (mul_nonneg (pow_nonneg (inv_nonneg.mpr hr.le) k) (inv_nonneg.mpr hr.le))
    simpa only [mul_assoc] using h
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le bound
  calc
    _ ≤ r * (r⁻¹ ^ k * r⁻¹ * M) := h
    _ = M * r⁻¹ ^ k := by
      calc
        _ = (r * r⁻¹) * (r⁻¹ ^ k * M) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hr.ne', one_mul, mul_comm]

/-- Cauchy's all-order derivative estimate at the center of a disk. -/
theorem norm_iterated_derivative (f : ℂ → ℂ) (c : ℂ) {r : ℝ≥0} {M : ℝ}
    (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball c r))
    (hM : ∀ z ∈ sphere c r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f c‖ ≤ (k.factorial : ℝ) * (M * (r : ℝ)⁻¹ ^ k) := by
  have hCoef := norm_cauchy_coefficient f c (by exact_mod_cast hr) hM k
  have hSeries := hf.hasFPowerSeriesOnBall hr
  have hDeriv := hSeries.factorial_smul (1 : ℂ) k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at hDeriv
  simp only [Finset.prod_const, one_pow, one_smul] at hDeriv
  have hMap := (cauchyPowerSeries f c r k).le_opNorm (fun _ => (1 : ℂ))
  simp only [norm_one, Finset.prod_const, one_pow, mul_one] at hMap
  rw [← hDeriv, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hMap.trans hCoef) (Nat.cast_nonneg k.factorial)

/-- A common complex radius makes every fixed derivative order absolutely summable. -/
theorem summable_derivatives (f : ℕ → ℂ → ℂ) (c : ℂ)
    {r : ℝ≥0} (hr : 0 < r) (M : ℕ → ℝ) (hM : Summable M)
    (hf : ∀ n, DiffContOnCl ℂ (f n) (ball c r))
    (hCircle : ∀ n z, z ∈ sphere c r → ‖f n z‖ ≤ M n) (k : ℕ) :
    Summable (fun n => iteratedDeriv k (f n) c) := by
  let C : ℝ := (k.factorial : ℝ) * (r : ℝ)⁻¹ ^ k
  refine (hM.mul_left C).of_norm_bounded _ ?_
  intro n
  calc
    _ ≤ (k.factorial : ℝ) * (M n * (r : ℝ)⁻¹ ^ k) :=
      norm_iterated_derivative (f n) c hr (hf n) (hCircle n) k
    _ = C * M n := by dsimp [C]; ring

/-- The quadratic displacement of the centered density spends a separate tree budget. -/
def ratio (cap radius alpha4 alpha2 patch : ℚ) : ℚ :=
  243 * alpha4 * (cap + radius) + (alpha2 / 5) * radius + patch

theorem retained_rate_ratio :
    ratio (71 / 200000000) (1 / 10^16) 11455 45400000000000 (1 / 100) =
      1998147150556713 / 2000000000000000 ∧
    ratio (71 / 200000000) (1 / 10^16) 11455 45400000000000 (1 / 100) < 1 := by
  norm_num [ratio]

theorem lower_rate_ratio :
    ratio (1 / 2000000) (1 / 10^15) 8158 18200000000000 (1 / 200) =
      499918500991197 / 500000000000000 ∧
    ratio (1 / 2000000) (1 / 10^15) 8158 18200000000000 (1 / 200) < 1 := by
  norm_num [ratio]

theorem real_displacement_gap_slack :
    (2249 / 10000 : ℚ) < 9 / 40 - 2 * (71 / 200000000 + 1 / 10^16) / 30 ∧
    (2249 / 10000 : ℚ) < 9 / 40 - 2 * (1 / 2000000 + 1 / 10^15) / 30 := by
  norm_num

end CouplingTube

#print axioms CouplingTube.norm_iterated_derivative
#print axioms CouplingTube.summable_derivatives
#print axioms CouplingTube.retained_rate_ratio
#print axioms CouplingTube.lower_rate_ratio
#print axioms CouplingTube.real_displacement_gap_slack
