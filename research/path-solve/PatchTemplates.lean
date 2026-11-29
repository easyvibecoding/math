import Mathlib.Data.Matrix.Rank
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace PatchTemplates

open scoped BigOperators Matrix

variable {n ι : Type*} [Fintype n]

/-- A regular affine pencil of order q has a determinant of degree at most q. -/
theorem affine_pencil_degree [DecidableEq n] (M : Matrix n n (MvPolynomial ι ℝ))
    (affine : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ Fintype.card n := by
  classical
  rw [Matrix.det_apply']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro p _
  have h := MvPolynomial.totalDegree_mul
    ((Equiv.Perm.sign p : ℤ) : MvPolynomial ι ℝ) (∏ i, M (p i) i)
  rw [← map_intCast (MvPolynomial.C : ℝ →+* MvPolynomial ι ℝ),
    MvPolynomial.totalDegree_C, zero_add] at h
  refine h.trans ((MvPolynomial.totalDegree_finset_prod _ _).trans ?_)
  simpa using Finset.sum_le_sum (s := (Finset.univ : Finset n)) (fun i _ => affine (p i) i)

/-- In coordinates with unit baseline energy, add independent rank-one edits. -/
def shifted (w : ι → n → ℝ) (a : ι → ℝ) (s : Finset ι) (x : n → ℝ) : n → ℝ :=
  x + ∑ i ∈ s, (a i * dotProduct (w i) x) • w i

private theorem dot_sum (v : n → ℝ) (s : Finset ι) (f : ι → n → ℝ) :
    dotProduct v (∑ i ∈ s, f i) = ∑ i ∈ s, dotProduct v (f i) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem shifted_sub (w : ι → n → ℝ) (a : ι → ℝ) (s : Finset ι) (x y : n → ℝ) :
    shifted w a s (x - y) = shifted w a s x - shifted w a s y := by
  simp only [shifted, dotProduct_sub, mul_sub, sub_smul, Finset.sum_sub_distrib]
  abel

theorem shifted_injective (w : ι → n → ℝ) (a : ι → ℝ) (s : Finset ι)
    (ha : ∀ i ∈ s, 0 ≤ a i) : Function.Injective (shifted w a s) := by
  intro x y heq
  have hzero : shifted w a s (x - y) = 0 := by
    rw [shifted_sub, heq, sub_self]
  have h := congrArg (dotProduct (x - y)) hzero
  simp only [shifted, dotProduct_add, dot_sum, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h
  have hsum : 0 ≤ ∑ i ∈ s, a i * dotProduct (w i) (x - y) * dotProduct (x - y) (w i) := by
    apply Finset.sum_nonneg
    intro i hi
    rw [dotProduct_comm (x - y) (w i), mul_assoc]
    exact mul_nonneg (ha i hi) (mul_self_nonneg _)
  have hself : 0 ≤ dotProduct (x - y) (x - y) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((x - y) i)
  exact sub_eq_zero.mp (dotProduct_self_eq_zero.mp (by linarith))

/-- A shortest path from an initially visible edit has these orthogonality
conditions. Its successive prefix solves force every edit vector on the path
into any fixed subspace containing the voltage corrections. -/
theorem chordless_path_certificate
    (w : ℕ → n → ℝ) (a : ℕ → ℝ) (b : n → ℝ) (d : ℕ)
    (positive : ∀ j ≤ d, 0 < a j)
    (visible : dotProduct (w 0) b ≠ 0)
    (quiet : ∀ j, 0 < j → j ≤ d → dotProduct (w j) b = 0)
    (adjacent : ∀ j < d, dotProduct (w (j + 1)) (w j) ≠ 0)
    (chordless : ∀ j ≤ d, ∀ i, i + 1 < j → dotProduct (w j) (w i) = 0)
    (x : ℕ → n → ℝ)
    (solves : ∀ j ≤ d + 1, shifted w a (Finset.range j) (x j) = b)
    (U : Submodule ℝ (n → ℝ)) (contained : ∀ j ≤ d + 1, x j - b ∈ U) :
    ∀ j ≤ d, w j ∈ U := by
  have lastActive (j : ℕ) (hj : j ≤ d) (old : dotProduct (w j) (x j) ≠ 0) :
      dotProduct (w j) (x (j + 1)) ≠ 0 := by
    intro vanished
    have hnew := solves (j + 1) (by omega)
    simp only [shifted, Finset.sum_range_succ, vanished, mul_zero, zero_smul, add_zero] at hnew
    have same : x (j + 1) = x j := shifted_injective w a (Finset.range j)
      (fun i hi => (positive i (by have := Finset.mem_range.mp hi; omega)).le)
      (hnew.trans (solves j (by omega)).symm)
    exact old (same ▸ vanished)
  have active (j : ℕ) (hj : j ≤ d) : dotProduct (w j) (x j) ≠ 0 := by
    induction j with
    | zero =>
      have h := solves 0 (by omega)
      simp only [shifted, Finset.range_zero, Finset.sum_empty, add_zero] at h
      simpa only [h] using visible
    | succ j ih =>
      have h := congrArg (dotProduct (w (j + 1))) (solves (j + 1) (by omega))
      simp only [shifted, Finset.sum_range_succ, dotProduct_add, dot_sum, dotProduct_smul,
        smul_eq_mul] at h
      have earlier : (∑ i ∈ Finset.range j,
          a i * dotProduct (w i) (x (j + 1)) * dotProduct (w (j + 1)) (w i)) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [chordless (j + 1) hj i (by omega), mul_zero]
      rw [earlier, zero_add, quiet (j + 1) (by omega) hj] at h
      intro vanished
      rw [vanished, zero_add] at h
      exact (mul_ne_zero (mul_ne_zero (ne_of_gt (positive j (by omega)))
        (lastActive j (by omega) (ih (by omega)))) (adjacent j (by omega))) h
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    let earlierSum := ∑ i ∈ Finset.range j, (a i * dotProduct (w i) (x (j + 1))) • w i
    let c := a j * dotProduct (w j) (x (j + 1))
    have hp : earlierSum ∈ U := U.sum_mem fun i hi =>
      U.smul_mem _ (ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega))
    have hs : x (j + 1) + (earlierSum + c • w j) = b := by
      simpa only [shifted, Finset.sum_range_succ, earlierSum, c] using solves (j + 1) (by omega)
    have hrearrange : c • w j = -(x (j + 1) - b) - earlierSum := by
      calc
        c • w j = -(x (j + 1) - (x (j + 1) + (earlierSum + c • w j))) - earlierSum := by abel
        _ = _ := by rw [hs]
    have hmul : c • w j ∈ U := hrearrange ▸ U.sub_mem
      (U.neg_mem (contained (j + 1) (by omega))) hp
    have hc : c ≠ 0 := mul_ne_zero (ne_of_gt (positive _ hj)) (lastActive _ hj (active _ hj))
    exact (U.smul_mem_iff hc).mp hmul

/-- Under the two orthogonality conditions of a closed component union,
solving with only those edits gives the full solution. The correction belongs
to any space containing its edit vectors. -/
theorem omit_invisible {ι : Type*} [DecidableEq ι]
    (w : ι → n → ℝ) (a : ι → ℝ) (all kept : Finset ι) (subset : kept ⊆ all)
    (ha : ∀ i ∈ all, 0 ≤ a i) (b x reduced : n → ℝ)
    (quiet : ∀ i ∈ all \ kept, dotProduct (w i) b = 0)
    (separate : ∀ i ∈ all \ kept, ∀ j ∈ kept, dotProduct (w i) (w j) = 0)
    (full : shifted w a all x = b) (localSolve : shifted w a kept reduced = b)
    (U : Submodule ℝ (n → ℝ)) (keptMem : ∀ j ∈ kept, w j ∈ U) :
    x = reduced ∧ x - b ∈ U := by
  have inner (i : ι) (hi : i ∈ all \ kept) : dotProduct (w i) reduced = 0 := by
    have h := congrArg (dotProduct (w i)) localSolve
    simp only [shifted, dotProduct_add, dot_sum, dotProduct_smul, quiet _ hi, smul_eq_mul] at h
    have hzeros : (∑ j ∈ kept, a j * dotProduct (w j) reduced * dotProduct (w i) (w j)) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [separate i hi j hj, mul_zero]
    simpa only [hzeros, add_zero] using h
  have hlocalAll : shifted w a all reduced = b := by
    have hzeros : (∑ i ∈ all \ kept, (a i * dotProduct (w i) reduced) • w i) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [inner i hi, mul_zero, zero_smul]
    have hsum := Finset.sum_sdiff (f := fun i => (a i * dotProduct (w i) reduced) • w i) subset
    rw [hzeros, zero_add] at hsum
    simpa only [shifted, ← hsum] using localSolve
  have same := shifted_injective w a all ha (full.trans hlocalAll.symm)
  refine ⟨same, ?_⟩
  rw [same, ← localSolve]
  have hsumMem : (∑ i ∈ kept, (a i * dotProduct (w i) reduced) • w i) ∈ U :=
    U.sum_mem fun i hi => U.smul_mem _ (keptMem i hi)
  convert U.neg_mem hsumMem using 1
  unfold shifted
  abel

/-- A diagonalized reference with an inverse change of basis has the stated
inverse for every parameter value with nonzero diagonal. -/
theorem modal_inverse [DecidableEq n] (A V W : Matrix n n ℝ) (d : n → ℝ)
    (right : V * W = 1) (diag : Vᵀ * A * V = Matrix.diagonal d)
    (nonzero : ∀ i, d i ≠ 0) :
    A * (V * Matrix.diagonal (fun i => (d i)⁻¹) * Vᵀ) = 1 := by
  have tr : Wᵀ * Vᵀ = 1 := by
    have h := congrArg (fun M : Matrix n n ℝ => Mᵀ) right
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using h
  have av : A * V = Wᵀ * Matrix.diagonal d := by
    rw [← diag, ← Matrix.mul_assoc Wᵀ (Vᵀ * A) V, ← Matrix.mul_assoc Wᵀ Vᵀ A,
      tr, Matrix.one_mul]
  have dd : Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (nonzero i))
  calc
    _ = ((A * V) * Matrix.diagonal (fun i => (d i)⁻¹)) * Vᵀ := by
      simp only [Matrix.mul_assoc]
    _ = Wᵀ * Vᵀ := by rw [av, Matrix.mul_assoc Wᵀ, dd, Matrix.mul_one]
    _ = 1 := tr

/-- The signed correction solves only on the overridden edges. With an
orthogonal sign matrix, this is the exact updated voltage equation. -/
theorem signed_override_exact {k : Type*} [Fintype k] [DecidableEq n] [DecidableEq k]
    (A R : Matrix n n ℝ) (B : Matrix n k ℝ) (S : Matrix k k ℝ) (b : n → ℝ) (c : k → ℝ)
    (inverse : A * R = 1) (signs : S * S = 1)
    (coeff : (S + Bᵀ * R * B).mulVec c = (Bᵀ * R).mulVec b) :
    (A + B * S * Bᵀ).mulVec (R.mulVec (b - B.mulVec c)) = b := by
  let x := R.mulVec (b - B.mulVec c)
  have ax : A.mulVec x = b - B.mulVec c := by
    dsimp only [x]
    rw [Matrix.mulVec_mulVec, inverse, Matrix.one_mulVec]
  have bx : Bᵀ.mulVec x = S.mulVec c := by
    simp only [x, Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    rw [Matrix.add_mulVec] at coeff
    apply sub_eq_iff_eq_add.mpr
    simpa only [Matrix.mul_assoc, add_comm] using coeff.symm
  have sc : S.mulVec (S.mulVec c) = c := by
    rw [Matrix.mulVec_mulVec, signs, Matrix.one_mulVec]
  have correction : (B * S * Bᵀ).mulVec x = B.mulVec c := by
    rw [← Matrix.mulVec_mulVec, bx, ← Matrix.mulVec_mulVec (S.mulVec c) B S, sc]
  change (A + B * S * Bᵀ).mulVec x = b
  rw [Matrix.add_mulVec, ax, correction, sub_add_cancel]

/-- The prepared shared-scale solve with arbitrary signed overrides satisfies
the original equations after a solve indexed only by the overrides. -/
theorem shared_scale_exact {k : Type*} [Fintype k] [DecidableEq n] [DecidableEq k]
    (A₀ A₁ V W : Matrix n n ℝ) (eigenvalue : n → ℝ)
    (nonnegative : ∀ i, 0 ≤ eigenvalue i) (s : ℝ) (hs : 0 ≤ s)
    (right : V * W = 1) (floor : Vᵀ * A₀ * V = 1)
    (slope : Vᵀ * A₁ * V = Matrix.diagonal eigenvalue)
    (B : Matrix n k ℝ) (S : Matrix k k ℝ) (signs : S * S = 1) (b : n → ℝ) (c : k → ℝ)
    (coeff :
      let R := V * Matrix.diagonal (fun i => (1 + s * eigenvalue i)⁻¹) * Vᵀ
      (S + Bᵀ * R * B).mulVec c = (Bᵀ * R).mulVec b) :
    let R := V * Matrix.diagonal (fun i => (1 + s * eigenvalue i)⁻¹) * Vᵀ
    (A₀ + s • A₁ + B * S * Bᵀ).mulVec (R.mulVec (b - B.mulVec c)) = b := by
  have hdiag : Vᵀ * (A₀ + s • A₁) * V = Matrix.diagonal (fun i => 1 + s * eigenvalue i) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, floor, slope]
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [Matrix.one_apply, Matrix.diagonal_apply, h]
  have hinverse := modal_inverse (A₀ + s • A₁) V W _ right hdiag (fun i =>
    ne_of_gt (by have h := mul_nonneg hs (nonnegative i); linarith))
  exact signed_override_exact _ _ B S b c hinverse signs coeff

end PatchTemplates

#print axioms PatchTemplates.affine_pencil_degree
#print axioms PatchTemplates.chordless_path_certificate
#print axioms PatchTemplates.omit_invisible
#print axioms PatchTemplates.modal_inverse
#print axioms PatchTemplates.signed_override_exact
#print axioms PatchTemplates.shared_scale_exact
