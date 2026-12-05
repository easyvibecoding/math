import OrthogonalEmbeddability

namespace CGOpen15.QuadrilateralPorts

open Matrix OrthogonalEmbeddability
open scoped Matrix

variable {K : Type*} [Field K]

/-- The linear combination of the six contact rows in the normalized frame.
The three axis contacts come first, followed by contacts 14, 24 and 34. -/
def contactCombination (a b c u v w x y z α β γ r s t : K)
    (m11 m12 m13 m21 m22 m23 m31 m32 m33 : K) : K :=
  α * (u * m13 + v * m23) + β * (w * m12 + x * m32) + γ * (y * m21 + z * m31) +
  r * ((1 + a) * (m12 - m13) + (m22 - m23) + (m32 - m33)) +
  s * ((m11 - m13) + (1 + b) * (m21 - m23) + (m31 - m33)) +
  t * ((m11 - m12) + (m21 - m22) + (1 + c) * (m31 - m32))

/-- A row dependence forces the three axis normals to be proportional to
the corresponding differences, as soon as a nonaxis coefficient is nonzero. -/
theorem dependent_contact_coefficients (a b c u v w x y z α β γ r s t : K)
    (h : ∀ m11 m12 m13 m21 m22 m23 m31 m32 m33,
      contactCombination a b c u v w x y z α β γ r s t
        m11 m12 m13 m21 m22 m23 m31 m32 m33 = 0) :
    s = -r ∧ t = r ∧
      α * u = r * a ∧ α * v = -r * b ∧
      β * w = -r * a ∧ β * x = r * c ∧
      γ * y = r * b ∧ γ * z = -r * c := by
  have hdiag1 : s + t = 0 := by
    simpa [contactCombination] using h 1 0 0 0 0 0 0 0 0
  have hdiag2 := h 0 0 0 0 1 0 0 0 0
  simp [contactCombination] at hdiag2
  have ht : t = r := by linear_combination -hdiag2
  have hs : s = -r := by linear_combination hdiag1 - (ht : t = r)
  rw [hs, ht] at h
  have h13 := h 0 0 1 0 0 0 0 0 0
  have h23 := h 0 0 0 0 0 1 0 0 0
  have h12 := h 0 1 0 0 0 0 0 0 0
  have h32 := h 0 0 0 0 0 0 0 1 0
  have h21 := h 0 0 0 1 0 0 0 0 0
  have h31 := h 0 0 0 0 0 0 1 0 0
  simp [contactCombination] at h13 h23 h12 h32 h21 h31
  refine ⟨hs, ht, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linear_combination h13
  · linear_combination h23
  · linear_combination h12
  · linear_combination h32
  · linear_combination h21
  · linear_combination h31

theorem difference_triangle_concurrence (a b c : VecOver K) :
    ((a - b) ×₃ (b - c)) ⬝ᵥ (a - c) = 0 := by
  rw [vec3_dotProduct]
  simp only [cross_apply, cons_val, Pi.sub_apply]
  ring

/-- The four height equations at abscissas 0, 1, 2, 4, 8, 16 only allow affine
heights over the rationals. -/
theorem pinned_heights_collinear (u v w x y z : ℚ)
    (h1 : -u + 2 * v - w = 0)
    (h2 : -4 * u + 8 * x - 4 * y = 0)
    (h3 : -12 * v + 15 * x - 3 * z = 0)
    (h4 : -8 * w + 14 * y - 6 * z = 0) :
    w = 2 * v - u ∧ x = 4 * v - 3 * u ∧ y = 8 * v - 7 * u ∧ z = 16 * v - 15 * u := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms dependent_contact_coefficients
#print axioms difference_triangle_concurrence
#print axioms pinned_heights_collinear

end CGOpen15.QuadrilateralPorts
