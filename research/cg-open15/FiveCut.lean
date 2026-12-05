import OrthogonalEmbeddability
import Mathlib.Data.Real.Irrational

namespace CGOpen15.FiveCut

open Matrix OrthogonalEmbeddability
open scoped Matrix

variable {K : Type*} [Field K]

theorem determinant_signature (x y z w : K) :
    (x + y) * (x - y) - (z + w) * (z - w) = x^2 + w^2 - y^2 - z^2 := by
  ring

/-- A rank-one contact matrix has zero determinant. -/
theorem rank_one_contact (p q r s : K) :
    (p * r) * (q * s) - (p * s) * (q * r) = 0 := by
  ring

/-- At a radical zero, adding a scaled null direction stays on the cone. -/
theorem radical_motion (a b c d e f g h t : K)
    (h₀ : a * d - b * c = 0) (h₁ : a * h + d * e - b * g - c * f = 0)
    (h₂ : e * h - f * g = 0) :
    (a + t * e) * (d + t * h) - (b + t * f) * (c + t * g) = 0 := by
  linear_combination h₀ + t * h₁ + t^2 * h₂

theorem monic_remainder_preserves_value (t b c q r₀ r₁ : K)
    (ht : t^2 + b * t + c = 0) :
    q * (t^2 + b * t + c) + (r₀ + r₁ * t) = r₀ + r₁ * t := by
  rw [ht, mul_zero, zero_add]

theorem six_contact_forces_golden (x y z : K)
    (h₁ : x + y = 1) (h₂ : x * z + 1 = 0) (h₃ : z + y - 2 * y * z = 0) :
    x^2 + x - 1 = 0 := by
  linear_combination -x * h₃ + (1 - 2 * y) * h₂ + (x + 2) * h₁

theorem no_rational_golden_root (x : ℚ) (hx : x^2 + x - 1 = 0) : False := by
  have hs : IsSquare (5 : ℚ) := ⟨2 * x + 1, by linear_combination -4 * hx⟩
  have hn : ¬ IsSquare (5 : ℕ) := by decide
  exact hn ((Rat.isSquare_natCast_iff (n := 5)).mp hs)

theorem real_golden_root_exists : ∃ x : ℝ, x^2 + x - 1 = 0 := by
  refine ⟨(Real.sqrt 5 - 1) / 2, ?_⟩
  linear_combination (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)) / 4

def goldenFirst (x : K) : VecOver K := ![0, 1 - x, x]

def goldenSecond (x : K) : VecOver K := ![-x - 1, 0, 1]

def goldenThird : VecOver K := ![1, 1, 0]

def goldenNormal (x : K) (n : VecOver K) : VecOver K :=
  n 0 • (goldenSecond x ×₃ goldenThird) +
    n 1 • (goldenThird ×₃ goldenFirst x) +
    n 2 • (goldenFirst x ×₃ goldenSecond x)

theorem golden_matrix_determinant (x : K) (hx : x^2 + x - 1 = 0) :
    goldenFirst x ⬝ᵥ (goldenSecond x ×₃ goldenThird) = -x := by
  simp [goldenFirst, goldenSecond, goldenThird, vec3_dotProduct, cross_apply, cons_val]
  linear_combination -hx

theorem golden_normal_evaluations (x : K) (hx : x^2 + x - 1 = 0) :
    goldenNormal x ![1, 1, 1] = ![0, -x, -x] ∧
    goldenNormal x ![1, 0, 1] = ![-x, 0, -1] ∧
    goldenNormal x ![1, 1, 2] = ![1 - x, -1 - x, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    simp [goldenNormal, goldenFirst, goldenSecond, goldenThird, cross_apply,
      cons_val, Pi.smul_apply] <;>
    first | linear_combination -hx | linear_combination -2 * hx | ring

#print axioms determinant_signature
#print axioms rank_one_contact
#print axioms radical_motion
#print axioms monic_remainder_preserves_value
#print axioms six_contact_forces_golden
#print axioms no_rational_golden_root
#print axioms real_golden_root_exists
#print axioms golden_matrix_determinant
#print axioms golden_normal_evaluations

end CGOpen15.FiveCut
