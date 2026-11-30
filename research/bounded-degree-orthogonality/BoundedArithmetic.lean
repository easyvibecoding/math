import CountableOrthogonality
import OrthogonalChain
import Mathlib.NumberTheory.SumFourSquares

namespace BoundedArithmetic

open Matrix OrthogonalEmbeddability CountableOrthogonality
open OrthogonalChain (Pin triple crossRatio)
open scoped Matrix

/-- The midpoint reference sets the output scale to one half. -/
theorem collinear_addition (x y z : ℝ)
    (h : (![0, x, 1] ×₃ ![2, y, 1]) ⬝ᵥ ![1, z / 2, 1] = 0) :
    z = x + y := by
  change (crossProduct ![0, x, 1] ![2, y, 1]) ⬝ᵥ ![1, z / 2, 1] = 0 at h
  simp [cross_apply, vec3_dotProduct, cons_val, Matrix.vecHead, Matrix.vecTail] at h
  linear_combination h

/-- The normalized Menelaus incidence is multiplication. -/
theorem collinear_multiplication (x y z : ℝ)
    (h : (![0, 1, x] ×₃ ![y, 0, 1]) ⬝ᵥ ![z, -1, 0] = 0) :
    z = x * y := by
  simp [cross_apply, vec3_dotProduct, cons_val, Matrix.vecHead, Matrix.vecTail] at h
  linear_combination h

/-- Exchange the zero and one marks while retaining infinity and the value. -/
def swapReferences : Pin → Pin
  | .zero => .one
  | .one => .zero
  | .infinity => .infinity
  | .value => .value

/-- A wire with the zero and one matches exchanged transmits the complement.
The determinant calculation is valid for arbitrary homogeneous representatives. -/
theorem swapped_crossRatio (p : Pin → Vec) (c : Vec)
    (hvi : triple (p .value) (p .infinity) c ≠ 0)
    (h10 : triple (p .one) (p .zero) c ≠ 0) :
    crossRatio (fun a => p (swapReferences a)) c = 1 - crossRatio p c := by
  let D (a b : Pin) := triple (p a) (p b) c
  have swap : D .zero .one = -(D .one .zero) := by
    simp only [D, triple, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
      Matrix.vecHead, Matrix.vecTail]
    ring
  have plucker :
      D .value .one * D .zero .infinity =
        D .value .zero * D .one .infinity - D .value .infinity * D .one .zero := by
    simp only [D, triple, cross_apply, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
      Matrix.vecHead, Matrix.vecTail]
    ring
  change D .value .one * D .zero .infinity / (D .value .infinity * D .zero .one) =
    1 - D .value .zero * D .one .infinity / (D .value .infinity * D .one .zero)
  rw [swap, plucker, mul_neg, div_neg, ← neg_div, neg_sub, sub_div,
    div_self (mul_ne_zero hvi h10)]

/-- Two multiplication constraints recover addition once one input is complemented. -/
theorem sum_from_products {K : Type*} [Field K] {x y z u : K}
    (hx : x = z * u) (hy : y = z * (1 - u)) : z = x + y := by
  rw [hx, hy]
  ring

/-- The split has no degenerate marks for positive summands, over either
the reals or the rationals. -/
theorem positive_sum_witness {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {x y : K} (hx : 0 < x) (hy : 0 < y) :
    ∃ u : K, 0 < u ∧ u < 1 ∧
      x = (x + y) * u ∧ y = (x + y) * (1 - u) := by
  have sum_pos : 0 < x + y := add_pos hx hy
  refine ⟨x / (x + y), div_pos hx sum_pos, (div_lt_one sum_pos).mpr ?_, ?_, ?_⟩
  · simpa using add_lt_add_left hy x
  · field_simp
  · field_simp

/-- The local geometric soundness of the replacement for addition.
The two triples are in the normalized charts of the multiplication cells. -/
theorem addition_from_collinear_products (x y z u v : ℝ) (hv : v = 1 - u)
    (hx : (![0, 1, z] ×₃ ![u, 0, 1]) ⬝ᵥ ![x, -1, 0] = 0)
    (hy : (![0, 1, z] ×₃ ![v, 0, 1]) ⬝ᵥ ![y, -1, 0] = 0) :
    z = x + y := by
  have right := collinear_multiplication z v y hy
  rw [hv] at right
  exact sum_from_products (collinear_multiplication z u x hx) right

/-- Calibration by any nondegenerate collinear reference triple gives the
same multiplication equation in the normalized scalar coordinates. -/
theorem calibrated_multiplication (a b c x y z : ℝ) (hc : c ≠ 0)
    (ref : (![0, 1, a] ×₃ ![b, 0, 1]) ⬝ᵥ ![c, -1, 0] = 0)
    (val : (![0, 1, a * x] ×₃ ![b * y, 0, 1]) ⬝ᵥ ![c * z, -1, 0] = 0) :
    z = x * y := by
  have ref_eq := collinear_multiplication a b c ref
  have val_eq := collinear_multiplication (a * x) (b * y) (c * z) val
  rw [ref_eq] at val_eq
  apply mul_left_cancel₀ hc
  rw [ref_eq]
  simpa only [mul_assoc, mul_left_comm] using val_eq

section Bridge

variable (p₀ p₁ q₀ q₁ : Vec)

private def framePoint (x₀ x₁ : Vec) (t : ℝ) : Vec := x₀ + t • x₁

/-- Two perspectivities factor the prescribed marked-line projectivity.
These identities place each middle pin on its two connector lines. -/
theorem two_center_identities (a b lam t : ℝ) :
    let p := framePoint p₀ p₁
    let q := framePoint q₀ q₁
    let middle := (b - t) • p a - (lam * (t - a)) • q b
    middle = (b - a) • p t - (t - a) • (p b + lam • q b) ∧
    middle = (b - t) • (p a + lam • q a) - (lam * (b - a)) • q t := by
  dsimp [framePoint]
  constructor <;> funext i <;>
    simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring

end Bridge

/-- An expanded positive-only circuit enforces the shifted square. -/
theorem shifted_square (x t : ℝ) (h : x + 4 * t = 6 + t ^ 2) :
    x = 2 + (t - 2) ^ 2 := by
  linear_combination h

/-- The positive arithmetic inequality gadget excludes each integer mark. -/
theorem exclude_integer_mark (x u v k : ℝ)
    (h : 2 * x * u + 2 * k * v = 2 * x * v + 2 * k * u + 4) : x ≠ k := by
  intro eq
  subst x
  linarith

/-- Expansion of the interval polynomial into two positive-only expressions. -/
theorem split_interval_factor (x w a : ℝ) :
    2 * (w ^ 2 * ((x - a) * (x - a - 1))) =
      w ^ 2 * (2 * x ^ 2 + 2 * a * (a + 1)) - w ^ 2 * (2 * (2 * a + 1) * x) := by
  ring

/-- Expanded squares impose a positive margin using only sums and products. -/
theorem positive_square_slack (left right : ℝ) (p q : Fin 4 → ℝ)
    (h : left + ∑ i, 2 * p i * q i = right + 2 + ∑ i, (p i ^ 2 + q i ^ 2)) :
    0 < left - right := by
  have expand :
      (∑ i, (p i - q i) ^ 2) =
        (∑ i, (p i ^ 2 + q i ^ 2)) - ∑ i, 2 * p i * q i := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have nonnegative : 0 ≤ ∑ i, (p i - q i) ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg (p i - q i)
  linarith

/-- The margin can be represented by four rational squares. -/
theorem rational_four_squares (a b : ℕ) (hb : b ≠ 0) :
    ∃ p : Fin 4 → ℚ, (∑ i, p i ^ 2) = (a : ℚ) / b := by
  obtain ⟨c, d, e, f, h⟩ := Nat.sum_four_squares (a * b)
  have hq : (c : ℚ) ^ 2 + (d : ℚ) ^ 2 + (e : ℚ) ^ 2 + (f : ℚ) ^ 2 = (a : ℚ) * b := by
    exact_mod_cast h
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  refine ⟨![(c : ℚ) / b, (d : ℚ) / b, (e : ℚ) / b, (f : ℚ) / b], ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val, div_pow, ← add_div, hq]
  field_simp
  ring

/-- The forbidden-prefix inequalities force the sequence of floors to be a branch,
including when a digit lies on an interval endpoint. -/
theorem branch_of_positive_sums (T : ∀ n, (Fin n → ℕ) → Prop) (x : ℕ → ℝ)
    (hx : ∀ i, 0 ≤ x i)
    (h : ∀ n (σ : Fin n → ℕ), ¬ T n σ →
      ∃ w : Fin n → ℝ, 0 < ∑ i, w i ^ 2 * intervalProduct (x i) (σ i)) :
    ∀ n, T n (fun i => ⌊x i⌋₊) := by
  intro n
  apply Classical.byContradiction
  intro rejected
  obtain ⟨w, hw⟩ := h n _ rejected
  have nonpositive (i : Fin n) : intervalProduct (x i) ⌊x i⌋₊ ≤ 0 := by
    have bounds := (Nat.floor_eq_iff (hx i)).mp rfl
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bounds.1) (by linarith [bounds.2])
  exact (not_lt_of_ge (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (nonpositive i))) hw

end BoundedArithmetic
