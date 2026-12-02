import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Order and rational certificates for the covariance geometry

These lemmas verify the supersolution iteration, the two-type example and
its scalar obstruction, and selected arithmetic for the endpoint estimate.
-/

namespace CraigGeometry

open Filter
open scoped Topology

/-- A monotone map preserves the interval below a supersolution along the
iteration from any initial point below it. -/
theorem iterate_le_of_supersolution {α : Type*} [Preorder α]
    {F : α → α} (hF : Monotone F) {start R : α}
    (hstart : start ≤ R) (hR : F R ≤ R) (n : ℕ) :
    (F^[n]) start ≤ R := by
  induction n with
  | zero => simpa using hstart
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hF ih).trans hR

/-- If the map preserves suprema of increasing sequences, the iterates have
the least fixed point above the initial point, and it lies below all the
supersolutions above that point. -/
theorem least_fixed_point_of_iterates {α : Type*} [ConditionallyCompleteLattice α]
    {F : α → α} (hF : Monotone F)
    (hcont : ∀ s : ℕ → α, Monotone s → BddAbove (Set.range s) →
      F (⨆ n, s n) = ⨆ n, F (s n))
    {start R : α} (hstart : start ≤ F start) (hstartR : start ≤ R) (hR : F R ≤ R) :
    let L := ⨆ n : ℕ, (F^[n]) start
    F L = L ∧ start ≤ L ∧ ∀ R : α, start ≤ R → F R ≤ R → L ≤ R := by
  let s (n : ℕ) := (F^[n]) start
  have hs (n : ℕ) : F (s n) = s (n + 1) := by
    simp [s, Function.iterate_succ_apply']
  have hinc (n : ℕ) : s n ≤ s (n + 1) := by
    induction n with
    | zero => simpa [s] using hstart
    | succ n ih =>
      rw [← hs n, ← hs (n + 1)]
      exact hF ih
  have hmon : Monotone s := monotone_nat_of_le_succ hinc
  have hle (n : ℕ) : s n ≤ R := iterate_le_of_supersolution hF hstartR hR n
  have hbdd : BddAbove (Set.range s) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hle n
  have hbdd_shift : BddAbove (Set.range (fun j => s (j + 1))) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hle (n + 1)
  change F (⨆ n, s n) = (⨆ n, s n) ∧
    start ≤ (⨆ n, s n) ∧ ∀ R : α, start ≤ R → F R ≤ R → (⨆ n, s n) ≤ R
  refine ⟨?_, ?_, ?_⟩
  · rw [hcont s hmon hbdd]
    simp only [hs]
    refine le_antisymm (ciSup_le fun n => le_ciSup hbdd (n + 1)) ?_
    exact ciSup_le fun n => (hinc n).trans (le_ciSup hbdd_shift n)
  · simpa [s] using (le_ciSup hbdd 0)
  · intro S hstartS hS
    exact ciSup_le (iterate_le_of_supersolution hF hstartS hS)

def phiA (x y : ℚ) : ℚ := (3 / 4) * x * y ^ 2
def phiB (x y : ℚ) : ℚ := (3 / 4000) * y * x ^ 2

theorem two_type_supersolution :
    1 + phiA 5 (103 / 100) < 5 ∧
    1 + phiB 5 (103 / 100) < 103 / 100 := by
  constructor <;> norm_num [phiA, phiB]

/-- The nonnegative two-type constraint map is monotone in both coordinates. -/
theorem two_type_monotone {x₁ x₂ y₁ y₂ : ℚ}
    (hx : 0 ≤ x₁) (hy : 0 ≤ y₁) (hxx : x₁ ≤ x₂) (hyy : y₁ ≤ y₂) :
    phiA x₁ y₁ ≤ phiA x₂ y₂ ∧ phiB x₁ y₁ ≤ phiB x₂ y₂ := by
  unfold phiA phiB
  have hx₂ := hx.trans hxx
  have hy₂ := hy.trans hyy
  constructor <;> gcongr

/-- Polynomial first-order coefficients and all remainder terms for the
first component. -/
theorem phiA_increment (x y dx dy : ℚ) :
    phiA (x + dx) (y + dy) - phiA x y =
      (3 / 4) * y ^ 2 * dx + (3 / 2) * x * y * dy +
        (3 / 4) * x * dy ^ 2 + (3 / 2) * y * dx * dy + (3 / 4) * dx * dy ^ 2 := by
  unfold phiA
  ring

theorem phiB_increment (x y dx dy : ℚ) :
    phiB (x + dx) (y + dy) - phiB x y =
      (3 / 2000) * x * y * dx + (3 / 4000) * x ^ 2 * dy +
        (3 / 4000) * y * dx ^ 2 + (3 / 2000) * x * dx * dy + (3 / 4000) * dx ^ 2 * dy := by
  unfold phiB
  ring

/-- Weighted absolute Jacobian row sums at a nonnegative pair. -/
def rowA (x y wx wy : ℚ) : ℚ :=
  (3 / 4) * y ^ 2 + (3 / 2) * x * y * (wy / wx)

def rowB (x y wx wy : ℚ) : ℚ :=
  (3 / 2000) * x * y * (wx / wy) + (3 / 4000) * x ^ 2

theorem two_type_weighted_rows :
    max (rowA 5 (103 / 100) 1 (1 / 50))
      (rowB 5 (103 / 100) 1 (1 / 50)) < 24 / 25 := by
  apply max_lt_iff.mpr
  constructor <;> norm_num [rowA, rowB]

theorem two_type_weighted_rows_on_rectangle {x y : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : x ≤ 5) (hY : y ≤ 103 / 100) :
    max (rowA x y 1 (1 / 50)) (rowB x y 1 (1 / 50)) < 24 / 25 := by
  apply lt_of_le_of_lt _ two_type_weighted_rows
  apply max_le_max
  · unfold rowA
    gcongr
  · unfold rowB
    gcongr

theorem scalar_derivative_at_one : (3 : ℚ) * (1 / 5) * 1 ^ 2 < 1 := by
  norm_num

theorem scalar_cubic_identity (f : ℝ) :
    4 * f ^ 3 - 27 * f + 27 = (f - 3 / 2) ^ 2 * (4 * f + 12) := by
  ring

/-- The derivative test at the initial value alone cannot guarantee a finite
nonnegative solution of the scalar fixed-point equation. -/
theorem scalar_no_fixed_point_above_one {f : ℝ} (hf : 1 ≤ f) :
    f ≠ 1 + f ^ 3 / 5 := by
  intro h
  have hprod : 0 ≤ (f - 3 / 2) ^ 2 * (4 * f + 12) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  rw [← scalar_cubic_identity] at hprod
  have hf_eq : f = 1 := by linarith
  subst f
  norm_num at h

theorem endpoint_shift :
    (12 / 37 : ℚ) + 14 / 100000 < 13 / 40 := by
  norm_num

theorem endpoint_time_margin :
    (2 : ℚ) / (99 / 100 - 65 / 100) = 100 / 17 := by
  norm_num

theorem endpoint_spatial_sum :
    (1 / (13 / 200 : ℚ) + 13 / 200) ^ 2 < 240 := by
  norm_num

theorem endpoint_integrated_majorant :
    (100 / 99 : ℚ) +
      (10 / 7) * 240 * (100 / 17) * 15 * (100 / 99) / 100000 < 33 / 25 := by
  norm_num

theorem endpoint_pointwise_majorant :
    (99 / 100 : ℚ) / (99 / 100 - 2 * (4 / 99 + 14 / 100000)) < 11 / 10 := by
  norm_num

theorem endpoint_tree_ratio :
    (27 / 4 : ℚ) * (33 / 25) * (1 / 10) = 891 / 1000 := by
  norm_num

theorem endpoint_density_prefactor :
    9 * (11 / 10 : ℚ) / (1 - 891 / 1000) < 91 := by
  norm_num

/-- The matched quartic channels and the analytic gauge perturbation fit
within the same geometric-series budget. -/
theorem matched_scale_tree_ratio :
    (27 / 4 : ℚ) * 11600 * (4 * (1 / 4000000)) * 9 = 7047 / 10000 ∧
      (7047 / 10000 : ℚ) + 1 / 8 = 8297 / 10000 ∧ (8297 / 10000 : ℚ) < 1 := by
  norm_num

/-- The refinement step at level `n` in the scale estimates. -/
noncomputable def refinementScale (n : ℕ) : ℝ := (1 / 3 : ℝ) ^ n

/-- Any positive power of the refinement scale beats any polynomial in
the refinement level, even including a constant factor. -/
theorem summable_refinement_majorant (p k : ℕ) (hp : 0 < p) (C : ℝ) :
    Summable (fun n : ℕ => C * (refinementScale n) ^ p * ((n : ℝ) + 1) ^ k) := by
  let a : ℝ := (1 / 3 : ℝ) ^ p
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by
    dsimp [a]
    exact pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hp)
  have ha : ‖a‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos ha₀]
  have h : Summable (fun n : ℕ => (n : ℝ) ^ k * a ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k ha
  have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ k * a ^ (n + 1)) :=
    (summable_nat_add_iff 1).2 h
  convert hs.mul_left (C / a) using 1
  funext n
  have hpow : (refinementScale n) ^ p = a ^ n := by
    dsimp [refinementScale, a]
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  rw [hpow, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [ha₀.ne']
  ring

/-- Conditional on the derived bounds, both scale series are summable in
the complete norms in which the bounds hold. Finitely many early levels
may be omitted by the estimates. -/
theorem scale_tail_summable {E G : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [NormedAddCommGroup G] [CompleteSpace G] (B : ℕ → E) (curvature : ℕ → G) (C₁ C₂ : ℝ)
    (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ C₁ * (refinementScale n) ^ 4 * ((n : ℝ) + 1) ^ 8)
    (hcurv : ∀ᶠ n in atTop, ‖curvature n‖ ≤ C₂ * (refinementScale n) ^ 2 * ((n : ℝ) + 1) ^ 7) :
    Summable B ∧ Summable curvature := by
  exact ⟨Summable.of_norm_bounded_eventually_nat _ (summable_refinement_majorant 4 8 (by decide) C₁) hB,
    Summable.of_norm_bounded_eventually_nat _ (summable_refinement_majorant 2 7 (by decide) C₂) hcurv⟩

/-- A finite sum of the supplied levelwise Ward identities telescopes. -/
theorem finite_ward_telescope {E : Type*} [AddCommGroup E] (current moment : ℕ → E)
    (hWard : ∀ n, current n = moment n - moment (n + 1)) (N : ℕ) :
    (∑ n ∈ Finset.range N, current n) = moment 0 - moment N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, hWard N]
    abel

/-- The summed Ward identity follows when the current is summable
and the fine-scale moment tends to zero. -/
theorem ward_tsum_of_moment_tends_to_zero {E : Type*} [NormedAddCommGroup E]
    (current moment : ℕ → E) (hWard : ∀ n, current n = moment n - moment (n + 1))
    (hs : Summable current) (hzero : Tendsto moment atTop (𝓝 0)) :
    (∑' n, current n) = moment 0 := by
  have hlimit : Tendsto (fun N => ∑ n ∈ Finset.range N, current n) atTop (𝓝 (moment 0)) := by
    simp_rw [finite_ward_telescope current moment hWard]
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  exact tendsto_nhds_unique hs.hasSum.tendsto_sum_nat hlimit

/-- The current and moment majorants suffice for the infinite Ward identity. -/
theorem scale_ward_tsum_of_majorants {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (current moment : ℕ → E) (C₁ C₂ : ℝ)
    (hWard : ∀ n, current n = moment n - moment (n + 1))
    (hcurrent : ∀ᶠ n in atTop, ‖current n‖ ≤ C₁ * (refinementScale n) ^ 4 * ((n : ℝ) + 1) ^ 8)
    (hmoment : ∀ᶠ n in atTop, ‖moment n‖ ≤ C₂ * (refinementScale n) ^ 4 * ((n : ℝ) + 1) ^ 4) :
    (∑' n, current n) = moment 0 := by
  have hs := Summable.of_norm_bounded_eventually_nat _
    (summable_refinement_majorant 4 8 (by decide) C₁) hcurrent
  have hm := Summable.of_norm_bounded_eventually_nat _
    (summable_refinement_majorant 4 4 (by decide) C₂) hmoment
  exact ward_tsum_of_moment_tends_to_zero current moment hWard hs hm.tendsto_atTop_zero

end CraigGeometry
