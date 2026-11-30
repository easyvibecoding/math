import CountableOrthogonality
import Mathlib.NumberTheory.SumFourSquares

namespace BoundedArithmetic

open Matrix OrthogonalEmbeddability CountableOrthogonality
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
