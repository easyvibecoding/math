import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace GroundedResidual

variable {V : Type*} [Fintype V]

/-- Weighted graph Laplacian with uniform grounding. -/
def groundedLaplacian (μ : ℝ) (weight : V → V → ℝ) (x : V → ℝ) (v : V) : ℝ :=
  μ * x v + ∑ w, weight v w * (x v - x w)

/-- A uniform bound on the grounded Laplacian bounds the absolute value
    at every vertex. Only the row weights used by the operator need be nonnegative. -/
theorem abs_le_of_groundedLaplacian_abs_le
    {μ R : ℝ} {weight : V → V → ℝ} {x : V → ℝ}
    (hμ : 0 < μ) (hweight : ∀ v w, 0 ≤ weight v w)
    (hbound : ∀ v, |groundedLaplacian μ weight x v| ≤ R) (v : V) :
    |x v| ≤ R / μ := by
  obtain ⟨m, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun w => |x w|)
    (⟨v, Finset.mem_univ v⟩ : (Finset.univ : Finset V).Nonempty)
  have hmax' (w : V) : |x w| ≤ |x m| := hmax w (Finset.mem_univ w)
  refine (hmax' v).trans ((le_div_iff₀ hμ).2 ?_)
  by_cases hm : 0 ≤ x m
  · have hsum : 0 ≤ ∑ w, weight m w * (x m - x w) := by
      apply Finset.sum_nonneg
      intro w _
      exact mul_nonneg (hweight m w)
        (sub_nonneg.mpr ((le_abs_self (x w)).trans (abs_of_nonneg hm ▸ hmax' w)))
    have hrow : μ * x m ≤ groundedLaplacian μ weight x m :=
      le_add_of_nonneg_right hsum
    rw [abs_of_nonneg hm, mul_comm]
    exact hrow.trans ((le_abs_self _).trans (hbound m))
  · have hm' : x m < 0 := lt_of_not_ge hm
    have hsum : (∑ w, weight m w * (x m - x w)) ≤ 0 := by
      apply Finset.sum_nonpos
      intro w _
      have hmw : x m ≤ x w := by
        have hneg : -x w ≤ -x m :=
          (neg_le_abs (x w)).trans (abs_of_neg hm' ▸ hmax' w)
        exact neg_le_neg_iff.mp hneg
      exact mul_nonpos_of_nonneg_of_nonpos (hweight m w) (sub_nonpos.mpr hmw)
    have hrow : groundedLaplacian μ weight x m ≤ μ * x m :=
      add_le_of_nonpos_right hsum
    rw [abs_of_neg hm', neg_mul, mul_comm (x m) μ]
    exact (neg_le_neg hrow).trans ((neg_le_abs _).trans (hbound m))

theorem groundedLaplacian_sub
    (μ : ℝ) (weight : V → V → ℝ) (x y : V → ℝ) (v : V) :
    groundedLaplacian μ weight (fun w => x w - y w) v =
      groundedLaplacian μ weight x v - groundedLaplacian μ weight y v := by
  unfold groundedLaplacian
  have hrow (w : V) : weight v w * (x v - y v - (x w - y w)) =
      weight v w * (x v - x w) - weight v w * (y v - y w) := by ring
  simp only [hrow, Finset.sum_sub_distrib]
  ring

/-- A residual bounded by R certifies pointwise error at most R / μ. -/
theorem abs_error_le_of_residual
    {μ R : ℝ} {weight : V → V → ℝ} {b x approx : V → ℝ}
    (hμ : 0 < μ) (hweight : ∀ v w, 0 ≤ weight v w)
    (hexact : ∀ v, groundedLaplacian μ weight x v = b v)
    (hresidual : ∀ v, |b v - groundedLaplacian μ weight approx v| ≤ R) (v : V) :
    |x v - approx v| ≤ R / μ := by
  apply abs_le_of_groundedLaplacian_abs_le hμ hweight _ v
  intro w
  rw [groundedLaplacian_sub, hexact]
  exact hresidual w

/-- A weight-preserving permutation translates both a vector and its grounded Laplacian. -/
theorem groundedLaplacian_comp_perm
    (μ : ℝ) (weight : V → V → ℝ) (x : V → ℝ) (perm : Equiv.Perm V)
    (hperm : ∀ v w, weight (perm v) (perm w) = weight v w) (v : V) :
    groundedLaplacian μ weight (x ∘ perm) v = groundedLaplacian μ weight x (perm v) := by
  unfold groundedLaplacian
  simp only [Function.comp_apply]
  congr 1
  refine Fintype.sum_equiv perm _ _ ?_
  intro w
  rw [hperm]

theorem groundedLaplacian_sum_affine
    {I : Type*} (μ offset : ℝ) (weight : V → V → ℝ) (support : Finset I)
    (a : I → ℝ) (x : I → V → ℝ) (v : V) :
    groundedLaplacian μ weight (fun w => offset + ∑ i ∈ support, a i * x i w) v =
      μ * offset + ∑ i ∈ support, a i * groundedLaplacian μ weight (x i) v := by
  unfold groundedLaplacian
  have hrow (w : V) :
      weight v w * ((offset + ∑ i ∈ support, a i * x i v) -
        (offset + ∑ i ∈ support, a i * x i w)) =
      ∑ i ∈ support, a i * (weight v w * (x i v - x i w)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [hrow, mul_add, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := support), add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A common Green-kernel residual transfers to a sparse sum of translated columns.
    The residual bound adds the base-kernel error, scaled by the effective source
    magnitudes, to the pointwise discrepancy of the proposed defect currents. -/
theorem abs_residual_le_of_translated_kernel
    {I : Type*} {μ R defectBound offset : ℝ} {weight editedWeight : V → V → ℝ}
    {kernel projectedSource b defect : V → ℝ} {support : Finset I} {a : I → ℝ}
    (perm : I → Equiv.Perm V)
    (hperm : ∀ i v w, weight (perm i v) (perm i w) = weight v w)
    (hkernel : ∀ v, |projectedSource v - groundedLaplacian μ weight kernel v| ≤ R)
    (v : V)
    (hb : b v = μ * offset + (∑ i ∈ support, a i * projectedSource (perm i v)) + defect v) :
    let approx := fun w => offset + ∑ i ∈ support, a i * kernel (perm i w)
    |defect v - (groundedLaplacian μ editedWeight approx v -
      groundedLaplacian μ weight approx v)| ≤ defectBound →
    |b v - groundedLaplacian μ editedWeight approx v| ≤
      R * (∑ i ∈ support, |a i|) + defectBound := by
  let approx := fun w : V => offset + ∑ i ∈ support, a i * kernel (perm i w)
  change |defect v - (groundedLaplacian μ editedWeight approx v -
    groundedLaplacian μ weight approx v)| ≤ defectBound → _
  intro hdefect
  let r := fun w => projectedSource w - groundedLaplacian μ weight kernel w
  have hbase : groundedLaplacian μ weight approx v =
      μ * offset + ∑ i ∈ support, a i * groundedLaplacian μ weight kernel (perm i v) := by
    calc
      groundedLaplacian μ weight approx v =
          μ * offset + ∑ i ∈ support, a i * groundedLaplacian μ weight (kernel ∘ perm i) v :=
        groundedLaplacian_sum_affine μ offset weight support a (fun i => kernel ∘ perm i) v
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [groundedLaplacian_comp_perm μ weight kernel (perm i) (hperm i)]
  have hsum :
      (∑ i ∈ support, a i * r (perm i v)) =
        (∑ i ∈ support, a i * projectedSource (perm i v)) -
        (∑ i ∈ support, a i * groundedLaplacian μ weight kernel (perm i v)) := by
    simp only [r, mul_sub, Finset.sum_sub_distrib]
  have hsplit : b v - groundedLaplacian μ editedWeight approx v =
      (∑ i ∈ support, a i * r (perm i v)) +
      (defect v - (groundedLaplacian μ editedWeight approx v -
        groundedLaplacian μ weight approx v)) := by
    rw [hb, hsum, hbase]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ hdefect)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul, mul_comm R]
    exact mul_le_mul_of_nonneg_left (hkernel (perm i v)) (abs_nonneg _)

end GroundedResidual

#print axioms GroundedResidual.abs_le_of_groundedLaplacian_abs_le
#print axioms GroundedResidual.abs_error_le_of_residual
#print axioms GroundedResidual.abs_residual_le_of_translated_kernel
