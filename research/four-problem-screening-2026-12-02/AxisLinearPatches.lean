import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace AxisLinearPatches

def patch (separator radius target : ℝ) : ℝ :=
  max 0 (separator + radius + target) - max 0 (separator - radius + target) -
    max 0 (separator + radius) + max 0 (separator - radius)

theorem patch_of_center {separator radius target : ℝ}
    (h : |separator| + |target| < radius) : patch separator radius target = target := by
  have ht : 0 ≤ separator + radius + target := by
    linarith [neg_le_abs separator, neg_le_abs target]
  have hb : separator - radius + target ≤ 0 := by
    linarith [le_abs_self separator, le_abs_self target]
  have hp : 0 ≤ separator + radius := by
    linarith [neg_le_abs separator, abs_nonneg target]
  have hn : separator - radius ≤ 0 := by
    linarith [le_abs_self separator, abs_nonneg target]
  rw [patch, max_eq_right ht, max_eq_left hb, max_eq_right hp, max_eq_left hn]
  ring

theorem patch_of_zero_radius (separator target : ℝ) : patch separator 0 target = 0 := by
  simp [patch]

theorem patch_of_far {separator radius target : ℝ} (hr : 0 ≤ radius)
    (h : radius + |target| < |separator|) : patch separator radius target = 0 := by
  by_cases hs : 0 ≤ separator
  · rw [abs_of_nonneg hs] at h
    have ht : 0 ≤ separator + radius + target := by linarith [neg_le_abs target]
    have hb : 0 ≤ separator - radius + target := by linarith [neg_le_abs target]
    have hp : 0 ≤ separator + radius := by linarith
    have hn : 0 ≤ separator - radius := by linarith [abs_nonneg target]
    rw [patch, max_eq_right ht, max_eq_right hb, max_eq_right hp, max_eq_right hn]
    ring
  · rw [abs_of_nonpos (le_of_not_ge hs)] at h
    have ht : separator + radius + target ≤ 0 := by linarith [le_abs_self target]
    have hb : separator - radius + target ≤ 0 := by linarith [le_abs_self target]
    have hp : separator + radius ≤ 0 := by linarith [abs_nonneg target]
    have hn : separator - radius ≤ 0 := by linarith [abs_nonneg target]
    rw [patch, max_eq_left ht, max_eq_left hb, max_eq_left hp, max_eq_left hn]
    ring

theorem sum_patches_on_site {ι X : Type*} [DecidableEq ι]
    (sites : Finset ι) (i : ι) (hi : i ∈ sites)
    (separator radius target : ι → X → ℝ) (x : X)
    (center : |separator i x| + |target i x| < radius i x)
    (others : ∀ j ∈ sites, j ≠ i → radius j x = 0 ∨
      (0 ≤ radius j x ∧ radius j x + |target j x| < |separator j x|)) :
    (∑ j ∈ sites, patch (separator j x) (radius j x) (target j x)) = target i x := by
  rw [Finset.sum_eq_single i, patch_of_center center]
  · intro j hj hji
    rcases others j hj hji with hzero | ⟨hnonneg, hfar⟩
    · rw [hzero, patch_of_zero_radius]
    · exact patch_of_far hnonneg hfar
  · exact fun h => (h hi).elim

def intLayer {ι κ : Type*} [Fintype ι] (weights : κ → ι → ℤ) (x : ι → ℤ) :
    κ → ℤ :=
  fun j => max 0 (∑ i, weights j i * x i)

def realLayer {ι κ : Type*} [Fintype ι] (weights : κ → ι → ℤ) (x : ι → ℝ) :
    κ → ℝ :=
  fun j => max 0 (∑ i, (weights j i : ℝ) * x i)

theorem layer_on_scaled_lattice {ι κ : Type*} [Fintype ι] (weights : κ → ι → ℤ)
    (x : ι → ℤ) {s : ℝ} (hs : 0 ≤ s) :
    realLayer weights (fun i => s * (x i : ℝ)) = fun j => s * (intLayer weights x j : ℝ) := by
  funext j
  unfold realLayer intLayer
  have hsum : (∑ i, (weights j i : ℝ) * (s * (x i : ℝ))) =
      s * (↑(∑ i, weights j i * x i) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  by_cases hpos : 0 ≤ ∑ i, weights j i * x i
  · have hreal : (0 : ℝ) ≤ (↑(∑ i, weights j i * x i) : ℝ) := by exact_mod_cast hpos
    rw [max_eq_right hpos, max_eq_right (mul_nonneg hs hreal)]
  · have hneg : (∑ i, weights j i * x i) ≤ (0 : ℤ) := le_of_not_ge hpos
    have hreal : (↑(∑ i, weights j i * x i) : ℝ) ≤ 0 := by exact_mod_cast hneg
    rw [max_eq_left hneg, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hs hreal)]
    simp

#print axioms patch_of_center
#print axioms patch_of_far
#print axioms sum_patches_on_site
#print axioms layer_on_scaled_lattice

end AxisLinearPatches
