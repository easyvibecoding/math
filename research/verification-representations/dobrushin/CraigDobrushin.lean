import Mathlib.Data.Matrix.Block
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic

/-!
# Finite Majorana algebra and scalar checks for the Craig–Dobrushin bridge

The matrix identities below cover the finite block change of basis used in the
analytic proof. The scalar lemmas check the proposed comparison constants once
the analytic bounds for the cutoff and the interaction have been obtained.
-/

namespace CraigDobrushin

open Matrix
open scoped Matrix ComplexConjugate

variable {ι : Type*}

/-- Number-conserving Hermitian kernel in the Majorana coordinates
`(a + a†, i(a† − a))`. -/
def majoranaKernel (H : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let A := H.map fun z : ℂ => (z.re : ℂ)
  let B := H.map fun z : ℂ => (z.im : ℂ)
  fromBlocks (Complex.I • B) (Complex.I • A) (-(Complex.I • A)) (Complex.I • B)

theorem majoranaKernel_realPart_zero (H : Matrix ι ι ℂ) (i j : ι ⊕ ι) :
    (majoranaKernel H i j).re = 0 := by
  cases i <;> cases j <;>
    simp [majoranaKernel, Matrix.smul_apply, smul_eq_mul, Complex.mul_re]

theorem majoranaKernel_conj_eq_neg (H : Matrix ι ι ℂ) (i j : ι ⊕ ι) :
    conj (majoranaKernel H i j) = -(majoranaKernel H i j) := by
  apply Complex.ext
  · simp [majoranaKernel_realPart_zero]
  · simp

theorem majoranaKernel_hermitian (H : Matrix ι ι ℂ) (hH : Hᴴ = H) :
    (majoranaKernel H)ᴴ = majoranaKernel H := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      have h : conj (H j i) = H i j := congrFun (congrFun hH i) j
      apply Complex.ext <;> simp [majoranaKernel, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, ← h]
    | inr j =>
      have h : conj (H j i) = H i j := congrFun (congrFun hH i) j
      apply Complex.ext <;> simp [majoranaKernel, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, ← h]
  | inr i =>
    cases j with
    | inl j =>
      have h : conj (H j i) = H i j := congrFun (congrFun hH i) j
      apply Complex.ext <;> simp [majoranaKernel, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, ← h]
    | inr j =>
      have h : conj (H j i) = H i j := congrFun (congrFun hH i) j
      apply Complex.ext <;> simp [majoranaKernel, Matrix.smul_apply, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, ← h]

section Finite

variable [Fintype ι] [DecidableEq ι]

/-- The particle-hole change of coordinates, before scaling by `1 / √2`. -/
def particleHoleBasis : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  fromBlocks 1 (Complex.I • (1 : Matrix ι ι ℂ)) 1 ((-Complex.I) • (1 : Matrix ι ι ℂ))

theorem particleHole_intertwines (H : Matrix ι ι ℂ) :
    particleHoleBasis * majoranaKernel H =
      fromBlocks H 0 0 (-(H.map conj)) * particleHoleBasis := by
  simp only [particleHoleBasis, majoranaKernel, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_inj, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;>
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply,
      Matrix.neg_apply, smul_eq_mul] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem particleHole_gram :
    (particleHoleBasis : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ᴴ * particleHoleBasis =
      (2 : ℂ) • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) := by
  simp only [particleHoleBasis, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_inj]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    ext i j <;>
    by_cases h : i = j <;>
    simp [h, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.I_mul_I] <;> ring

/-- Dividing the intertwiner by `√2` gives an isometry. -/
noncomputable def particleHoleIsometry : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  ((↑((Real.sqrt 2)⁻¹) : ℂ)) • particleHoleBasis

theorem particleHoleIsometry_gram :
    (particleHoleIsometry : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ)ᴴ * particleHoleIsometry = 1 := by
  have h : ((Real.sqrt 2)⁻¹)^2 * 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hC : (↑((Real.sqrt 2)⁻¹) : ℂ) * ↑((Real.sqrt 2)⁻¹) * 2 = 1 := by
    exact_mod_cast (by simpa only [pow_two] using h)
  simp only [particleHoleIsometry, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul, particleHole_gram]
  rw [smul_smul, smul_smul, hC, one_smul]

theorem particleHoleIsometry_intertwines (H : Matrix ι ι ℂ) :
    particleHoleIsometry * majoranaKernel H =
      fromBlocks H 0 0 (-(H.map conj)) * particleHoleIsometry := by
  simp only [particleHoleIsometry, Matrix.smul_mul, Matrix.mul_smul,
    particleHole_intertwines]

/-- Finite unitary block diagonalization of the Majorana kernel. -/
theorem particleHole_diagonalizes (H : Matrix ι ι ℂ) :
    particleHoleIsometry * majoranaKernel H * particleHoleIsometryᴴ =
      fromBlocks H 0 0 (-(H.map conj)) := by
  have h := Matrix.mul_eq_one_comm.mp (particleHoleIsometry_gram (ι := ι))
  rw [particleHoleIsometry_intertwines, mul_assoc, h, mul_one]

end Finite

/-- Craig's Wilson symbol has squared norm at most (49) using
`d_μ = 1 - cos k_μ ∈ [0,2]` and the scalar Clifford identity. -/
theorem wilson_squared_bound (a b c d : ℝ)
    (ha : a ∈ Set.Icc (0 : ℝ) 2) (hb : b ∈ Set.Icc (0 : ℝ) 2)
    (hc : c ∈ Set.Icc (0 : ℝ) 2) (hd : d ∈ Set.Icc (0 : ℝ) 2) :
    1 + 2 * (a*b + a*c + a*d + b*c + b*d + c*d) ≤ 7^2 := by
  have mulBound {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 2)
      (hy : y ∈ Set.Icc (0 : ℝ) 2) : x*y ≤ 4 := by
    calc
      x*y ≤ 2*2 := mul_le_mul hx.2 hy.2 hy.1 (by norm_num)
      _ = 4 := by norm_num
  linarith [mulBound ha hb, mulBound ha hc, mulBound ha hd,
    mulBound hb hc, mulBound hb hd, mulBound hc hd]

theorem gap_input_and_cutoff :
    (0 : ℚ) < 4504/10000 ∧ (3/4 : ℚ) * (4504/10000) < 40/100 ∧
      (42/100 : ℚ) < 4504/10000 ∧ (4504/10000 : ℚ) < 7 := by
  norm_num

theorem light_cone_scalar :
    Real.sqrt (2 * (12 * 16 * 324) : ℝ) < 400 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 400)]
  norm_num

/-- The Dyadic smallness condition of BST Lemma 4.8 follows from the
stated correction bound and the explicit upper bound on the normalized coupling. -/
theorem comparison_smallness (u correction : ℝ)
    (hu : u ≤ 1 / (2 : ℝ)^1460)
    (hcorrection : correction ≤ (2 : ℝ)^623 * Real.sqrt u) :
    correction ≤ 1 / (32 * 648 * (1 + (2 : ℝ)^80)) := by
  have hroot : Real.sqrt u ≤ 1 / (2 : ℝ)^730 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hu
  calc
    correction ≤ (2 : ℝ)^623 * Real.sqrt u := hcorrection
    _ ≤ (2 : ℝ)^623 * (1 / (2 : ℝ)^730) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ 1 / (32 * 648 * (1 + (2 : ℝ)^80)) := by norm_num

theorem locality_prefactor :
    (4 * 648 * (1 + (2 : ℚ)^80) * (2 : ℚ)^278) ≤ (2 : ℚ)^380 := by
  norm_num

theorem light_cone_scalar_full_color :
    Real.sqrt (2 * (12 * 16 * 4860) : ℝ) < 1400 := by
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1400)]
  norm_num

/-- The same scalar check for all fifteen color copies. -/
theorem comparison_smallness_full_color (u correction : ℝ)
    (hu : u ≤ 1 / (2 : ℝ)^1580)
    (hcorrection : correction ≤ (2 : ℝ)^683 * Real.sqrt u) :
    correction ≤ 1 / (32 * 9720 * (1 + (2 : ℝ)^80)) := by
  have hroot : Real.sqrt u ≤ 1 / (2 : ℝ)^790 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, one_pow, ← pow_mul]
    exact hu
  calc
    correction ≤ (2 : ℝ)^683 * Real.sqrt u := hcorrection
    _ ≤ (2 : ℝ)^683 * (1 / (2 : ℝ)^790) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ 1 / (32 * 9720 * (1 + (2 : ℝ)^80)) := by norm_num

theorem locality_prefactor_full_color :
    (4 * 9720 * (1 + (2 : ℚ)^80) * (2 : ℚ)^302) ≤ (2 : ℚ)^400 := by
  norm_num

end CraigDobrushin
