import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic

namespace PatchRank

open scoped Matrix BigOperators

/-- Eliminating the static exterior preserves the remaining equations and
recovers the eliminated voltages uniquely. -/
theorem eliminate_static {p o : Type*} [Fintype p] [Fintype o] [DecidableEq o]
    (A : Matrix p p ℝ) (B : Matrix p o ℝ) (C : Matrix o p ℝ)
    (D Dinv : Matrix o o ℝ) (x : p → ℝ) (y : o → ℝ) (b : p → ℝ)
    (left : Dinv * D = 1) (right : D * Dinv = 1) :
    (A.mulVec x + B.mulVec y = b ∧ C.mulVec x + D.mulVec y = 0) ↔
    ((A - B * Dinv * C).mulVec x = b ∧ y = -(Dinv * C).mulVec x) := by
  constructor
  · rintro ⟨hx, hy⟩
    have eliminated := congrArg (fun v => Dinv.mulVec v) hy
    change Dinv.mulVec (C.mulVec x + D.mulVec y) = Dinv.mulVec 0 at eliminated
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, left,
      Matrix.one_mulVec, Matrix.mulVec_zero] at eliminated
    have value : y = -(Dinv * C).mulVec x := by
      rw [eq_neg_iff_add_eq_zero]
      simpa only [add_comm] using eliminated
    refine ⟨?_, value⟩
    rw [value, Matrix.mulVec_neg, Matrix.mulVec_mulVec] at hx
    rw [Matrix.sub_mulVec, sub_eq_add_neg]
    simpa only [Matrix.mul_assoc] using hx
  · rintro ⟨hx, rfl⟩
    constructor
    · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← sub_eq_add_neg, ← Matrix.sub_mulVec]
      simpa only [Matrix.mul_assoc] using hx
    · rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, right, Matrix.one_mul, add_neg_cancel]

/-- Every feasible update has a port response headed by the same baseline transfer
matrix, even with mixed signs or large changes. -/
theorem update_factors_through_baseline {n p k : Type*}
    [Fintype n] [Fintype p] [Fintype k] [DecidableEq n]
    (baseline revised baseInverse newInverse : Matrix n n ℝ)
    (ports : Matrix n p ℝ) (edits : Matrix n k ℝ) (D : Matrix k k ℝ)
    (hb : baseInverse * baseline = 1) (hr : revised * newInverse = 1)
    (change : revised = baseline + edits * D * editsᵀ) :
    let transfer := portsᵀ * baseInverse * edits
    let response := portsᵀ * (baseInverse - newInverse) * ports
    (∃ tail : Matrix k p ℝ, response = transfer * tail) ∧ response.rank ≤ transfer.rank := by
  have resolvent : baseInverse - newInverse = baseInverse * (revised - baseline) * newInverse := by
    rw [mul_sub, sub_mul, mul_assoc baseInverse revised newInverse, hr, hb, mul_one, one_mul]
  have delta : revised - baseline = edits * D * editsᵀ := by rw [change, add_sub_cancel_left]
  dsimp only
  rw [resolvent, delta]
  let transfer := portsᵀ * baseInverse * edits
  let tail := D * editsᵀ * newInverse * ports
  have factor : portsᵀ * (baseInverse * (edits * D * editsᵀ) * newInverse) * ports =
      transfer * tail := by simp only [transfer, tail, Matrix.mul_assoc]
  rw [factor]
  exact ⟨⟨tail, rfl⟩, Matrix.rank_mul_le_left transfer tail⟩

/-- A strictly positive middle quadratic form makes the rank bound tight. -/
theorem coherent_update_rank {p k : Type*} [Fintype p] [Fintype k]
    (transfer : Matrix p k ℝ) (middle : Matrix k k ℝ)
    (positive : ∀ v : k → ℝ, v ≠ 0 → 0 < dotProduct v (middle.mulVec v)) :
    (transfer * middle * transferᵀ).rank = transfer.rank := by
  let correction := transfer * middle * transferᵀ
  have equalKernel : LinearMap.ker correction.mulVecLin = LinearMap.ker transferᵀ.mulVecLin := by
    ext x
    simp only [correction, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    constructor
    · intro zero
      by_contra nonzero
      have h := congrArg (dotProduct x) zero
      rw [Matrix.dotProduct_mulVec, dotProduct_zero, ← Matrix.mulVec_transpose] at h
      exact (ne_of_gt (positive _ nonzero)) h
    · intro h
      rw [h, Matrix.mulVec_zero, Matrix.mulVec_zero]
  have hrank : correction.rank = transferᵀ.rank := by
    unfold Matrix.rank
    have hi := LinearMap.finrank_range_add_finrank_ker correction.mulVecLin
    have hj := LinearMap.finrank_range_add_finrank_ker transferᵀ.mulVecLin
    rw [equalKernel] at hi
    omega
  exact hrank.trans (Matrix.rank_transpose transfer)

/-- A nonzero forest coefficient is a witness even with arbitrary other signs. -/
theorem distinct_monomial_witness {σ : Type*} [DecidableEq σ]
    (degrees : Finset (σ →₀ ℕ)) (orientation : (σ →₀ ℕ) → ℝ)
    (d : σ →₀ ℕ) (member : d ∈ degrees) (nonzero : orientation d ≠ 0) :
    (∑ k ∈ degrees, MvPolynomial.monomial k (orientation k)) ≠ (0 : MvPolynomial σ ℝ) := by
  intro zero
  have h := congrArg (MvPolynomial.coeff d) zero
  apply nonzero
  simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, member] using h

end PatchRank

#print axioms PatchRank.eliminate_static
#print axioms PatchRank.update_factors_through_baseline
#print axioms PatchRank.coherent_update_rank
#print axioms PatchRank.distinct_monomial_witness
