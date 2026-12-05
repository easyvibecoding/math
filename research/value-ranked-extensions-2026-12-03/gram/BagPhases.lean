import Mathlib.Algebra.Group.Basic

namespace BagPhases

variable {ι G : Type*} [Group G]

/-- Equality of the anchored relative phases is exactly compatibility under a common rotation. -/
theorem overlap_agreement (p q : ι → G) (S : Set ι) (a : ι) (ha : a ∈ S) :
    (∀ v ∈ S, (p a)⁻¹ * p v = (q a)⁻¹ * q v) ↔
      (∃ r : G, ∀ v ∈ S, p v = r * q v) := by
  constructor
  · intro agreement
    refine ⟨p a * (q a)⁻¹, ?_⟩
    intro v hv
    simpa only [mul_assoc, mul_inv_cancel_left] using
      congrArg (fun x => p a * x) (agreement v hv)
  · rintro ⟨r, rotates⟩ v hv
    rw [rotates a ha, rotates v hv, mul_inv_rev]
    simp only [mul_assoc, inv_mul_cancel_left]

/-- Rotating a full bag preserves every relative phase in it. -/
theorem relative_invariant (r x y : G) : (r * x)⁻¹ * (r * y) = x⁻¹ * y := by
  rw [mul_inv_rev]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- A compatible second bag extends an assignment while preserving its internal measurements. -/
theorem glue_two_bags (p q : ι → G) (A B : Set ι)
    (compatible : ∃ r : G, ∀ v, v ∈ A → v ∈ B → p v = r * q v) :
    ∃ f : ι → G, (∀ v ∈ A, f v = p v) ∧
      (∀ u ∈ B, ∀ v ∈ B, (f u)⁻¹ * f v = (q u)⁻¹ * q v) := by
  classical
  obtain ⟨r, agreement⟩ := compatible
  let f (v : ι) : G := if v ∈ A then p v else r * q v
  have rotated (v : ι) (hv : v ∈ B) : f v = r * q v := by
    by_cases hA : v ∈ A
    · simpa only [f, if_pos hA] using agreement v hA hv
    · simp only [f, if_neg hA]
  refine ⟨f, ?_, ?_⟩
  · intro v hv
    simp only [f, if_pos hv]
  · intro u hu v hv
    rw [rotated u hu, rotated v hv]
    exact relative_invariant r (q u) (q v)

#print axioms overlap_agreement
#print axioms relative_invariant
#print axioms glue_two_bags

end BagPhases
