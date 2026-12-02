import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic

open scoped InnerProductSpace

namespace CircleMesh

noncomputable def hx (t : ℝ) := (1 - t ^ 2) / (1 + t ^ 2)

noncomputable def hy (t : ℝ) := (2 * t) / (1 + t ^ 2)

theorem parameter_on_circle (t : ℝ) : hx t ^ 2 + hy t ^ 2 = 1 := by
  have ht : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  unfold hx hy
  field_simp
  ring

/-- The rational circle parametrization is 2-Lipschitz in chord distance. -/
theorem squared_chord_bound (s t : ℝ) :
    (hx s - hx t) ^ 2 + (hy s - hy t) ^ 2 ≤ 4 * (s - t) ^ 2 := by
  have hs : 0 < 1 + s ^ 2 := by positivity
  have ht : 0 < 1 + t ^ 2 := by positivity
  have hprod : 1 ≤ (1 + s ^ 2) * (1 + t ^ 2) :=
    one_le_mul_of_one_le_of_one_le
      (by nlinarith [sq_nonneg s]) (by nlinarith [sq_nonneg t])
  have identity : (hx s - hx t) ^ 2 + (hy s - hy t) ^ 2 =
      4 * (s - t) ^ 2 / ((1 + s ^ 2) * (1 + t ^ 2)) := by
    unfold hx hy
    field_simp [hs.ne', ht.ne']
    ring
  rw [identity]
  exact div_le_self (by positivity) hprod

/-- Replacing two unit endpoints within δ perturbs their Gram entry by at most 2δ. -/
theorem entry_change {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a a' b b' : E) (δ : ℝ) (ha : ‖a‖ = 1) (hb' : ‖b'‖ = 1)
    (ha' : ‖a - a'‖ ≤ δ) (hb : ‖b - b'‖ ≤ δ) :
    |(⟪a, b⟫_ℝ) - (⟪a', b'⟫_ℝ)| ≤ 2 * δ := by
  have identity : ⟪a, b⟫_ℝ - ⟪a', b'⟫_ℝ =
      ⟪a, b - b'⟫_ℝ + ⟪a - a', b'⟫_ℝ := by
    rw [inner_sub_right, inner_sub_left]
    ring
  rw [identity]
  calc
    _ ≤ |⟪a, b - b'⟫_ℝ| + |⟪a - a', b'⟫_ℝ| := abs_add_le ..
    _ ≤ ‖a‖ * ‖b - b'‖ + ‖a - a'‖ * ‖b'‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ 2 * δ := by
      rw [ha, hb', one_mul, mul_one]
      linarith

end CircleMesh

#print axioms CircleMesh.parameter_on_circle
#print axioms CircleMesh.squared_chord_bound
#print axioms CircleMesh.entry_change
