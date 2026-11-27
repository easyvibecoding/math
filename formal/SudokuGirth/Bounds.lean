import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! Quantitative inequalities used to turn girth into a branching bound and
to choose a polynomial subdivision length. -/

namespace SudokuGirth

open scoped BigOperators

def subdivisionPairs (a c : Nat) := (71 * c) ^ (2 * a)
def expandedOrder (c r : Nat) := (23 + 48 * r) * c

theorem subdivision_budget {a b c : Nat} (ha : 1 ≤ a) (hb : 2 * a < b) (hc : 1 ≤ c) :
    let r := subdivisionPairs a c
    let m := expandedOrder c r
    3 ≤ r ∧ m ≤ (71 * c) ^ (2 * a + 1) ∧ (m * m) ^ a < (2 * r + 1) ^ b := by
  dsimp only
  let r := subdivisionPairs a c
  let m := expandedOrder c r
  have hbase : 71 ≤ 71 * c := by omega
  have hr : 3 ≤ r := by
    change 3 ≤ (71 * c) ^ (2 * a)
    have h : (71 * c) ^ 1 ≤ (71 * c) ^ (2 * a) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using (show 3 ≤ (71 * c) ^ 1 by simpa using (show 3 ≤ 71 * c by omega)).trans h
  have hm : m ≤ 71 * c * r := by
    change (23 + 48 * r) * c ≤ (71 * c) * r
    calc
      (23 + 48 * r) * c ≤ (71 * r) * c := Nat.mul_le_mul_right _ (by omega)
      _ = (71 * c) * r := by ring
  refine ⟨hr, ?_, ?_⟩
  · calc
      m ≤ 71 * c * r := hm
      _ = (71 * c) ^ (2 * a + 1) := by simp [r, subdivisionPairs, pow_succ, Nat.mul_comm]
  · calc
      (m * m) ^ a = m ^ (2 * a) := by rw [pow_mul, pow_two]
      _ ≤ ((71 * c) * r) ^ (2 * a) := Nat.pow_le_pow_left hm _
      _ = r ^ (2 * a + 1) := by
        rw [mul_pow, pow_succ]
        change r * r ^ (2 * a) = r ^ (2 * a) * r
        exact Nat.mul_comm _ _
      _ ≤ r ^ b := Nat.pow_le_pow_right (by omega) (by omega)
      _ < (2 * r + 1) ^ b := Nat.pow_lt_pow_left (by omega) (by omega)

theorem log_one_add_half {x : ℝ} (nonneg : 0 ≤ x) (atMostOne : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have pos : 0 < 1 + x := by linarith
  have hs := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at hs
  have eq : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp
  rw [eq] at hs
  have hr : x / 2 ≤ x / (1 + x) := by
    apply (le_div_iff₀ pos).mpr
    nlinarith [mul_nonneg nonneg (sub_nonneg.mpr atMostOne)]
  linarith

theorem geometric_tail (x : ℝ) (hx : 1 ≤ x) (l : Nat) :
    (l : ℝ) * x ^ (l / 2) ≤ 2 * ∑ i ∈ Finset.range l, x ^ i := by
  have range : Finset.Ico (l / 2) l ⊆ Finset.range l := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have tail : ((l - l / 2 : Nat) : ℝ) * x ^ (l / 2) ≤ ∑ i ∈ Finset.Ico (l / 2) l, x ^ i := by
    rw [← Nat.card_Ico, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun i hi => pow_le_pow_right₀ hx (Finset.mem_Ico.mp hi).1
  have rest : (∑ i ∈ Finset.Ico (l / 2) l, x ^ i) ≤ ∑ i ∈ Finset.range l, x ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg range (fun _ _ _ => pow_nonneg (by linarith) _)
  have length : (l : ℝ) ≤ 2 * ((l - l / 2 : Nat) : ℝ) := by exact_mod_cast (show l ≤ 2 * (l - l / 2) by omega)
  have nonneg : 0 ≤ x ^ (l / 2) := pow_nonneg (by linarith) _
  nlinarith [mul_le_mul_of_nonneg_right length nonneg]

/- Alon–Hoory–Linial supplies `moore` from the graph hypotheses in the paper. -/
theorem branching_from_moore {n a : ℝ} {l : Nat} (hn : 0 < n) (ha : 0 ≤ a) (han : a ≤ n)
    (hl : 2 ≤ l) (moore : 2 * ∑ i ∈ Finset.range l, (1 + a / n) ^ i ≤ n) :
    (l : ℝ) * a ≤ 6 * n * Real.log (n / l) := by
  have hq : 0 ≤ a / n := div_nonneg ha hn.le
  have hq1 : a / n ≤ 1 := (div_le_one hn).mpr han
  have hp : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hx : 0 < 1 + a / n := by linarith
  have tail := (geometric_tail (1 + a / n) (by linarith) l).trans moore
  have hpow : (1 + a / n) ^ (l / 2) ≤ n / l := by
    apply (le_div_iff₀ hp).mpr
    simpa [mul_comm] using tail
  have hlLog := Real.log_le_log (pow_pos hx _) hpow
  rw [Real.log_pow] at hlLog
  have lo := log_one_add_half hq hq1
  have kBound : (l : ℝ) ≤ 3 * ((l / 2 : Nat) : ℝ) := by exact_mod_cast (show l ≤ 3 * (l / 2) by omega)
  have hmul := mul_le_mul_of_nonneg_left lo (show 0 ≤ ((l / 2 : Nat) : ℝ) by positivity)
  have hratio : (l : ℝ) * (a / n) ≤ 6 * Real.log (n / l) := by
    nlinarith [mul_le_mul_of_nonneg_right kBound hq]
  calc
    (l : ℝ) * a = ((l : ℝ) * (a / n)) * n := by field_simp
    _ ≤ (6 * Real.log (n / l)) * n := mul_le_mul_of_nonneg_right hratio hn.le
    _ = 6 * n * Real.log (n / l) := by ring

end SudokuGirth
