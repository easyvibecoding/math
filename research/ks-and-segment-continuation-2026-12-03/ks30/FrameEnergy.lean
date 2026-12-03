import Mathlib.Tactic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace KS30

abbrev V3 := Fin 3 → ℝ

def dot3 (u v : V3) : ℝ := ∑ i, u i * v i

noncomputable def deviator (u : V3) : Fin 5 → ℝ :=
  ![Real.sqrt 2 / 2 * (u 0 ^ 2 - u 1 ^ 2),
    Real.sqrt 6 / 6 * (u 0 ^ 2 + u 1 ^ 2 - 2 * u 2 ^ 2),
    Real.sqrt 2 * (u 0 * u 1), Real.sqrt 2 * (u 0 * u 2), Real.sqrt 2 * (u 1 * u 2)]

/-- Coordinates of the projection of an outer product onto trace-zero symmetric matrices. -/
theorem deviator_pair (u v : V3) :
    (∑ i, deviator u i * deviator v i) =
      dot3 u v ^ 2 - dot3 u u * dot3 v v / 3 := by
  simp only [dot3, deviator, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one]
  rw [show (1 : Fin 2).succ = (2 : Fin 3) by decide]
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h6 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)
  ring_nf
  rw [h2, h6]
  ring

theorem positive_miss_count {k : ℝ} (hk : 1 ≤ k) (h10 : k ≤ 10) :
    1 ≤ k - k * (k - 1) / 10 := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr h10)]

theorem weighted_miss_count {k e : ℝ} (hk : 1 ≤ k) (h10 : k ≤ 10)
    (h : e ≤ k * (k - 1) / 2) : 1 ≤ k - e / 5 := by
  linarith only [positive_miss_count hk h10, h]

/-- The Gram energy has the same value whether we form the moment across
the rows or across the columns. -/
theorem gram_energy_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → κ → ℝ) :
    (∑ s, ∑ t, (∑ k, x s k * x t k) ^ 2) =
      ∑ k, ∑ l, (∑ s, x s k * x s l) ^ 2 := by
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ s, ∑ k, ∑ t, ∑ l, (x s k * x t k) * (x s l * x t l) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = ∑ k, ∑ s, ∑ t, ∑ l, (x s k * x t k) * (x s l * x t l) := Finset.sum_comm
    _ = ∑ k, ∑ s, ∑ l, ∑ t, (x s k * x t k) * (x s l * x t l) := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring

/-- Rank-five frame-potential bound in coordinates. -/
theorem five_dimensional_energy {ι : Type*} [Fintype ι] (x : ι → Fin 5 → ℝ) :
    (∑ s, ∑ k, x s k ^ 2) ^ 2 / 5 ≤
      ∑ s, ∑ t, (∑ k, x s k * x t k) ^ 2 := by
  let A (k l : Fin 5) := ∑ s, x s k * x s l
  have diag : (∑ s, ∑ k, x s k ^ 2) = ∑ k, A k k := by
    simp only [A, pow_two]
    exact Finset.sum_comm
  have c := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A k k) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at c
  rw [diag, gram_energy_transpose x]
  calc
    _ ≤ ∑ k, (A k k) ^ 2 := by norm_num at c; linarith only [c]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro k _
      exact Finset.single_le_sum (fun l _ => sq_nonneg (A k l)) (Finset.mem_univ k)

/-- The thirty ray--basis incidences may repeat representatives. Parseval's
sum of squared overlaps from each unit representative is ten. -/
theorem ten_basis_fourth_moment (rays : Fin 30 → V3)
    (unit : ∀ s, dot3 (rays s) (rays s) = 1)
    (parseval : ∀ s, ∑ t, dot3 (rays s) (rays t) ^ 2 = 10) :
    180 ≤ ∑ s, ∑ t, dot3 (rays s) (rays t) ^ 4 := by
  have trace : (∑ s, ∑ k, deviator (rays s) k ^ 2) = 20 := by
    calc
      _ = ∑ _ : Fin 30, (2 / 3 : ℝ) := by
        apply Finset.sum_congr rfl
        intro s _
        simp_rw [pow_two]
        rw [deviator_pair, unit s]
        norm_num
      _ = _ := by norm_num [Finset.sum_const, Fintype.card_fin]
  have energy := five_dimensional_energy (fun s => deviator (rays s))
  simp only [trace, deviator_pair, unit, one_mul] at energy
  have expand (s : Fin 30) :
      (∑ t, (dot3 (rays s) (rays t) ^ 2 - 1 / 3) ^ 2) =
        (∑ t, dot3 (rays s) (rays t) ^ 4) - 10 / 3 := by
    calc
      _ = ∑ t, (dot3 (rays s) (rays t) ^ 4 -
                (2 / 3 : ℝ) * dot3 (rays s) (rays t) ^ 2 + 1 / 9) := by
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, parseval s]
        norm_num [Finset.sum_const, Fintype.card_fin]
        ring
  simp_rw [expand] at energy
  rw [Finset.sum_sub_distrib] at energy
  norm_num [Finset.sum_const, Fintype.card_fin] at energy
  linarith only [energy]

/-- Removing a pair from the energy sum costs at most two, whether the
pair is empty or its bases intersect. -/
theorem occupied_pair_energy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (occupied : Finset ι) (tau : ι → ℝ) (pairs : Fintype.card ι = 45)
    (total : 30 ≤ ∑ i, tau i) (pairBound : ∀ i, tau i ≤ 2) :
    30 - 2 * (45 - (occupied.card : ℝ)) ≤ ∑ i ∈ occupied, tau i := by
  have count := occupied.card_le_univ
  rw [pairs] at count
  have unoccupied : (∑ i ∈ occupiedᶜ, tau i) ≤ 2 * (45 - (occupied.card : ℝ)) := by
    calc
      _ ≤ ∑ i ∈ occupiedᶜ, (2 : ℝ) :=
        Finset.sum_le_sum fun i _ => pairBound i
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_compl, pairs, Nat.cast_sub count]
        norm_num
        ring
  linarith only [total, unoccupied, occupied.sum_add_sum_compl tau]

/-- Combines the counted failure bound with each occupied pair's certified
gain. The occupied set is an arbitrary subset of the 45 basis pairs. -/
theorem failure_bound_from_occupied_pairs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (occupied : Finset ι) (tau gain : ι → ℝ) {fail p q slope intercept : ℝ}
    (pairs : Fintype.card ι = 45) (total : 30 ≤ ∑ i, tau i)
    (pairBound : ∀ i, tau i ≤ 2) (positiveSlope : 0 ≤ slope)
    (tile : ∀ i ∈ occupied, slope * tau i + intercept ≤ gain i)
    (failure : fail ≤ 10*p + (occupied.card : ℝ)*q - ∑ i ∈ occupied, gain i) :
    fail ≤ 10*p + (occupied.card : ℝ)*(q-intercept) -
      slope * (30 - 2 * (45 - (occupied.card : ℝ))) := by
  have energy := occupied_pair_energy occupied tau pairs total pairBound
  have localSum := Finset.sum_le_sum tile
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at localSum
  linarith only [localSum, failure, mul_le_mul_of_nonneg_left energy positiveSlope]

/-- The analytic bound covers every empty-pair count if the coefficient
of defects is nonpositive and the zero-defect value is below one. -/
theorem all_defect_counts {d p q intercept slope : ℝ} (hd : 0 ≤ d)
    (zero : 10*p + 45*(q-intercept) - 30*slope < 1)
    (coefficient : -q+intercept+2*slope ≤ 0) :
    10*p + (45-d)*(q-intercept) - slope*(30-2*d) < 1 := by
  nlinarith only [zero, mul_nonpos_of_nonneg_of_nonpos hd coefficient]

/-- Scalar check using conservative decimal enclosures of the primary certificate. -/
theorem primary_certificate_arithmetic {d root pair intercept : ℝ}
    (hd : 0 ≤ d) (h45 : d ≤ 45)
    (hroot : root ≤ 68190909 / 100000000)
    (hpair : pair ≤ 797936 / 100000000)
    (hintercept : -113225 / 100000000 ≤ intercept) :
    10*(3*root-2+3*pair) + (45-d)*(pair-intercept) - (57/16000)*(30-2*d) < 1 := by
  have comparison :=
    mul_le_mul_of_nonneg_left
      (show pair-intercept ≤ (797936 - -113225 : ℝ) / 100000000 by linarith)
      (sub_nonneg.mpr h45)
  have result := all_defect_counts hd
    (p := 3 * (68190909 / 100000000) - 2 + 3 * (797936 / 100000000))
    (q := 797936 / 100000000) (intercept := -113225 / 100000000) (slope := 57 / 16000)
    (by norm_num) (by norm_num)
  nlinarith only [comparison, result, hroot, hpair]

end KS30

#print axioms KS30.deviator_pair
#print axioms KS30.weighted_miss_count
#print axioms KS30.five_dimensional_energy
#print axioms KS30.ten_basis_fourth_moment
#print axioms KS30.occupied_pair_energy
#print axioms KS30.failure_bound_from_occupied_pairs
#print axioms KS30.primary_certificate_arithmetic
