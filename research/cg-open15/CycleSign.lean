import OrthogonalEmbeddability

namespace CGOpen15.CycleSign

open Matrix OrthogonalEmbeddability
open scoped Matrix

variable {K : Type*} [Field K]

/-- The area multiplier of central projection onto a target line. -/
theorem projection_area (target center u v : VecOver K) :
    (target ×₃ (center ×₃ u)) ×₃ (target ×₃ (center ×₃ v)) =
      ((target ⬝ᵥ center) * (center ⬝ᵥ (u ×₃ v))) • target := by
  rw [vec3_dotProduct target center, vec3_dotProduct center (u ×₃ v)]
  funext i
  fin_cases i <;>
    simp [cross_apply, cons_val, Pi.smul_apply] <;> ring

theorem return_discriminant (a b c d : K) :
    (d - a) ^ 2 + 4 * b * c = (a + d) ^ 2 - 4 * (a * d - b * c) := by
  ring

theorem negative_determinant_two_root_discriminant (a b c d : ℝ)
    (h : a * d - b * c < 0) : 0 < (d - a) ^ 2 + 4 * b * c := by
  rw [return_discriminant]
  nlinarith [sq_nonneg (a + d)]

/-- In a chart where a fixed direction is the first basis axis, the second
factor is the linear form that remains even for a repeated fixed ray. -/
theorem triangular_fixed_factors (b d x y : K) :
    x * (d * y) - y * (b * y) = y * (d * x - b * y) := by
  ring

/-- Alignment of the second root of the infinitesimal return with the
intersection of the fixed outside line and the source carrier. -/
theorem pencil_second_root (a c da dc r s d : K)
    (hline : r * a + s + d * c = 0) (htangent : r * da + d * dc = 0) :
    dc * s - r * (c * da - a * dc) = 0 := by
  linear_combination dc * hline - c * htangent

/-- For a projective map with a fixed first axis, simplicity at that axis
is equivalent to its determinant differing from the square of the eigenvalue. -/
theorem simple_axis_iff (a d : K) (ha : a ≠ 0) :
    d - a ≠ 0 ↔ a * d ≠ a ^ 2 := by
  have he : a * d - a ^ 2 = a * (d - a) := by ring
  calc
    d - a ≠ 0 ↔ a * (d - a) ≠ 0 := by simp [ha]
    _ ↔ a * d ≠ a ^ 2 := by rw [← he, sub_ne_zero]

#print axioms projection_area
#print axioms return_discriminant
#print axioms negative_determinant_two_root_discriminant
#print axioms triangular_fixed_factors
#print axioms pencil_second_root
#print axioms simple_axis_iff

end CGOpen15.CycleSign
