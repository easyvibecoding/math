import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

namespace SharedInterventions

variable {ι n : Type*}

abbrev Channel (n : Type*) := Matrix n n ℝ

/-- Columns carry different early anchor conditions; rows carry different
late readouts. The recursion evaluates all boundary conditions together. -/
def response [Fintype n] (out : ι → Channel n) (transfer : ι → ι → Channel n)
    (amount : ι → ℝ) : List ι → (ι → Channel n) → Channel n
  | [], _ => 0
  | i :: rest, inputs =>
    let emitted := amount i • inputs i
    out i * emitted +
      response out transfer amount rest (fun j => inputs j + transfer j i * emitted)

def single [Fintype n] (out : ι → Channel n) (transfer : ι → ι → Channel n)
    (input : ι → Channel n) (i : ι) : Channel n :=
  response out transfer (fun _ => 1) [i] input

def pair [Fintype n] (out : ι → Channel n) (transfer : ι → ι → Channel n)
    (input : ι → Channel n) (i j : ι) : Channel n :=
  response out transfer (fun _ => 1) [i, j] input -
    single out transfer input i - single out transfer input j

private theorem single_eq [Fintype n] (out : ι → Channel n) (transfer : ι → ι → Channel n)
    (input : ι → Channel n) (i : ι) :
    single out transfer input i = out i * input i := by
  simp [single, response]

private theorem pair_eq [Fintype n] (out : ι → Channel n) (transfer : ι → ι → Channel n)
    (input : ι → Channel n) (i j : ι) :
    pair out transfer input i j = out j * transfer j i * input i := by
  simp only [pair, single_eq, response, one_smul, add_zero, mul_add, Matrix.mul_assoc]
  abel

private theorem normalize [Fintype n] [DecidableEq n]
    (out : ι → Channel n) (transfer : ι → ι → Channel n)
    (basis : ι → Channel n) (basisUnit : ∀ i, IsUnit (basis i).det)
    (amount : ι → ℝ) (order : List ι) (input : ι → Channel n) :
    response out transfer amount order (fun i => basis i * input i) =
      response (fun i => out i * basis i)
        (fun j i => (basis j)⁻¹ * transfer j i * basis i) amount order input := by
  induction order generalizing input with
  | nil => rfl
  | cons i rest ih =>
    simp only [response]
    have update :
        (fun j => basis j * input j + transfer j i * (amount i • (basis i * input i))) =
        fun j => basis j * (input j + ((basis j)⁻¹ * transfer j i * basis i) *
          (amount i • input i)) := by
      funext j
      simp only [mul_add, mul_smul_comm]
      have cancel : basis j * ((basis j)⁻¹ * transfer j i * basis i * input i) =
          transfer j i * (basis i * input i) := by
        simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (basisUnit j), one_mul]
      rw [cancel]
    rw [update, ih]
    congr 1
    simp only [mul_smul_comm, Matrix.mul_assoc]

/-- If every measured singleton context matrix is invertible, the measured
singleton and pair context matrices determine the joint response at all
amplitudes and for every ordered list. -/
theorem recover_from_contexts [Fintype n] [DecidableEq n]
    (out input : ι → Channel n) (transfer : ι → ι → Channel n)
    (visible : ∀ i, IsUnit (single out transfer input i).det)
    (amount : ι → ℝ) (order : List ι) :
    response out transfer amount order input =
      response (single out transfer input)
        (fun j i => (single out transfer input j)⁻¹ * pair out transfer input i j)
        amount order (fun _ => 1) := by
  have productUnit (j : ι) : IsUnit (out j * input j).det := by
    simpa only [single_eq] using visible j
  have inputUnit (j : ι) : IsUnit (input j).det := by
    have h := productUnit j
    rw [Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have normalized (j i : ι) : (input j)⁻¹ * transfer j i * input i =
      (single out transfer input j)⁻¹ * pair out transfer input i j := by
    rw [single_eq, pair_eq]
    have cancel : (out j * input j)⁻¹ * out j = (input j)⁻¹ := by
      calc
        _ = (out j * input j)⁻¹ * out j * (input j * (input j)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ (inputUnit j), mul_one]
        _ = ((out j * input j)⁻¹ * (out j * input j)) * (input j)⁻¹ := by
          simp only [Matrix.mul_assoc]
        _ = _ := by rw [Matrix.nonsing_inv_mul _ (productUnit j), one_mul]
    simp only [← Matrix.mul_assoc]
    rw [cancel]
  have changeBasis := normalize out transfer input inputUnit amount order (fun _ => 1)
  simpa only [mul_one, ← single_eq out transfer input, normalized] using changeBasis

/-- A four-edit term can vary while every at-most-three edit query agrees,
at arbitrary magnitudes on the chosen support. -/
theorem fourth_order_invisible (support : Finset (Fin 4)) (h : support.card ≤ 3)
    (amount : Fin 4 → ℝ) :
    ∏ i : Fin 4, (if i ∈ support then amount i else 0) = 0 := by
  by_contra product
  have present (i : Fin 4) : i ∈ support := by
    by_contra missing
    have hnonzero := Finset.prod_ne_zero_iff.mp product i (Finset.mem_univ i)
    exact hnonzero (if_neg missing)
  rw [Finset.eq_univ_of_forall present] at h
  norm_num at h

/-- Exact residual identity used to propagate context measurement error. -/
theorem context_solve_error [Fintype n] (H measuredH T measuredT G measuredG : Channel n)
    (exactEq : H * T = G) (measuredEq : measuredH * measuredT = measuredG) :
    H * (T - measuredT) = (G - measuredG) - (H - measuredH) * measuredT := by
  rw [mul_sub, sub_mul, exactEq, measuredEq]
  abel

/-- Place the chosen edit before the held-fixed suffix. -/
def difference (i : ι) (f : List ι → ℝ) (background : List ι) : ℝ :=
  f (i :: background) - f background

/-- Sum all interactions of the given order evaluated at the empty background. -/
def centered : List ι → ℕ → (List ι → ℝ) → ℝ
  | _, 0, f => f []
  | [], _ + 1, _ => 0
  | i :: rest, d + 1, f => centered rest (d + 1) f + centered rest d (difference i f)

/-- Sum differences of a fixed order, each evaluated with the edits after
the final selected edit still enabled. -/
def withBackground : List ι → ℕ → (List ι → ℝ) → ℝ
  | s, 0, f => f s
  | [], _ + 1, _ => 0
  | i :: rest, d + 1, f =>
    withBackground rest (d + 1) f + withBackground rest d (difference i f)

private theorem background_zero (s : List ι) (f : List ι → ℝ) :
    withBackground s 0 f = f s := by cases s <;> rfl

private theorem centered_zero (s : List ι) (f : List ι → ℝ) :
    centered s 0 f = f [] := by cases s <;> rfl

private theorem split_order (s : List ι) (d : ℕ) (f : List ι → ℝ) :
    withBackground s d f = centered s d f + withBackground s (d + 1) f := by
  induction s generalizing d f with
  | nil =>
    cases d <;> simp [withBackground, centered]
  | cons i rest ih =>
    cases d with
    | zero =>
      have hrest := ih 0 f
      simp only [background_zero, centered_zero, Nat.zero_add] at hrest
      simp only [background_zero, centered_zero, Nat.zero_add, withBackground, difference]
      linarith only [hrest]
    | succ d =>
      simp only [withBackground, centered]
      rw [ih (d + 1) f, ih d (difference i f)]
      ring

/-- Finite pair reconstruction leaves one conditional third difference
per triple of positions. The statement applies to any response function. -/
theorem finite_pair_remainder (s : List ι) (f : List ι → ℝ) :
    f s = centered s 0 f + centered s 1 f + centered s 2 f + withBackground s 3 f := by
  calc
    f s = withBackground s 0 f := (background_zero s f).symm
    _ = centered s 0 f + withBackground s 1 f := split_order s 0 f
    _ = _ := by rw [split_order s 1 f, split_order s 2 f]; ring

/-- The first coordinate of a hard top-one mask applied to two
nonnegative scores. -/
noncomputable def topOneReadout (x y : ℝ) : ℝ :=
  if y ≤ x then x else 0

/-- Three arbitrarily small equal changes cross a hard gate while all
proper subsets keep the baseline output. -/
theorem hard_mask_jump (ε : ℝ) (positive : 0 < ε) :
    (∀ k : ℕ, k ≤ 2 → topOneReadout 1 (1 - (5 / 2) * ε + (k : ℝ) * ε) = 1) ∧
      topOneReadout 1 (1 - (5 / 2) * ε + 3 * ε) = 0 := by
  constructor
  · intro k hk
    have leReal : (k : ℝ) ≤ 2 := by exact_mod_cast hk
    have h : 1 - (5 / 2) * ε + (k : ℝ) * ε ≤ 1 := by nlinarith
    simp [topOneReadout, h]
  · have h : ¬ (1 - (5 / 2) * ε + 3 * ε ≤ 1) := by linarith
    simp [topOneReadout, h]

end SharedInterventions

#print axioms SharedInterventions.recover_from_contexts
#print axioms SharedInterventions.fourth_order_invisible
#print axioms SharedInterventions.context_solve_error
#print axioms SharedInterventions.finite_pair_remainder
#print axioms SharedInterventions.hard_mask_jump
