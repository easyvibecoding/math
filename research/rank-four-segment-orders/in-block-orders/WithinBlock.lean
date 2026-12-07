import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourWithinBlock

noncomputable def affineValue (offset slope t : ℝ) : ℝ := offset + slope*t

theorem affineBlend (offset slope u v t : ℝ) (h : u < v) :
    affineValue offset slope t =
      ((v-t)/(v-u))*affineValue offset slope u +
        ((t-u)/(v-u))*affineValue offset slope v := by
  unfold affineValue
  field_simp [sub_ne_zero.mpr (ne_of_gt h)]
  ring

theorem triangleForcesFirst (x₀ x₁ y₀ y₁ p₁ p₂ p₃ : ℝ)
    (h₂₃ : p₂ < p₃) (h₁₃ : p₁ < p₃) (hne : p₁ ≠ p₂)
    (hx₂ : 0 < affineValue x₀ x₁ p₂) (hy₂ : affineValue y₀ y₁ p₂ = 0)
    (hx₃ : affineValue x₀ x₁ p₃ = 0) (hy₃ : 0 < affineValue y₀ y₁ p₃)
    (hside : affineValue x₀ x₁ p₁ + affineValue y₀ y₁ p₁ = 1)
    (houtside : ¬ (0 ≤ affineValue x₀ x₁ p₁ ∧ affineValue x₀ x₁ p₁ ≤ 1)) :
    p₁ < p₂ := by
  by_contra! h₂₁
  have h₂₁' : p₂ < p₁ := lt_of_le_of_ne h₂₁ hne.symm
  have hden : 0 < p₃-p₂ := sub_pos.mpr h₂₃
  have hleft : 0 < (p₃-p₁)/(p₃-p₂) := div_pos (sub_pos.mpr h₁₃) hden
  have hright : 0 < (p₁-p₂)/(p₃-p₂) := div_pos (sub_pos.mpr h₂₁') hden
  have hx₁ : 0 < affineValue x₀ x₁ p₁ := by
    rw [affineBlend x₀ x₁ p₂ p₃ p₁ h₂₃, hx₃, mul_zero, add_zero]
    exact mul_pos hleft hx₂
  have hy₁ : 0 < affineValue y₀ y₁ p₁ := by
    rw [affineBlend y₀ y₁ p₂ p₃ p₁ h₂₃, hy₂, mul_zero, zero_add]
    exact mul_pos hright hy₃
  exact houtside ⟨hx₁.le, by linarith⟩

theorem exclusiveOrder {l₁ r₁ l₂ r₂ p q : ℝ}
    (hleft : l₁ ≤ l₂) (hp : p ≤ r₁) (hq : q ∈ Set.Icc l₂ r₂)
    (hexclusive : q ∉ Set.Icc l₁ r₁) : p < q := by
  have hq' : r₁ < q := by
    by_contra! hr
    exact hexclusive ⟨hleft.trans hq.1, hr⟩
  exact lt_of_le_of_lt hp hq'

theorem chooseBothSides {l p u : ℝ} (hl : l < p) (hu : p < u) :
    ∃ x y : ℝ, l < x ∧ x < p ∧ p < y ∧ y < u := by
  exact ⟨(l+p)/2, (p+u)/2, by linarith, by linarith, by linarith, by linarith⟩

#print axioms triangleForcesFirst
#print axioms exclusiveOrder
#print axioms chooseBothSides

end RankFourWithinBlock
