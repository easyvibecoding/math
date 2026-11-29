import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic

namespace PatchReferences

open scoped BigOperators

variable {Edge Scenario : Type*} [Fintype Scenario] [Nonempty Scenario]

/-- The greatest coordinatewise lower reference for a nonempty family. -/
noncomputable def floorWeights (w : Scenario → Edge → ℝ) (e : Edge) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun s => w s e)

theorem floor_le (w : Scenario → Edge → ℝ) (s : Scenario) (e : Edge) :
    floorWeights w e ≤ w s e :=
  Finset.inf'_le _ (Finset.mem_univ s)

theorem reference_le_floor (w : Scenario → Edge → ℝ) (r : Edge → ℝ)
    (admissible : ∀ s e, r e ≤ w s e) (e : Edge) : r e ≤ floorWeights w e := by
  rw [floorWeights, Finset.le_inf'_iff]
  exact fun s _ => admissible s e

theorem floor_nonnegative (w : Scenario → Edge → ℝ) (positive : ∀ s e, 0 ≤ w s e)
    (e : Edge) : 0 ≤ floorWeights w e :=
  reference_le_floor w (fun _ => 0) positive e

/-- A coordinate changed from the floor must also change from any lower reference. -/
theorem floor_support_subset (w : Scenario → Edge → ℝ) (r : Edge → ℝ)
    (admissible : ∀ s e, r e ≤ w s e) (s : Scenario) (e : Edge)
    (active : floorWeights w e < w s e) : r e < w s e :=
  (reference_le_floor w r admissible e).trans_lt active

variable [Fintype Edge]

/-- Coordinates at which a stored reference differs from a scenario. -/
noncomputable def mismatchSet (reference weights : Edge → ℝ) : Finset Edge := by
  classical
  exact Finset.univ.filter fun e => reference e ≠ weights e

/-- Every nominal mismatch still needs an update unless the request writes that edge. -/
theorem mismatch_bound (reference nominal proposed : Edge → ℝ) (writes : Finset Edge)
    (unchanged : ∀ e ∉ writes, nominal e = proposed e) :
    (mismatchSet reference nominal).card ≤ (mismatchSet reference proposed).card + writes.card := by
  classical
  have subset : mismatchSet reference nominal ⊆ mismatchSet reference proposed ∪ writes := by
    intro e old
    by_cases edited : e ∈ writes
    · exact Finset.mem_union.mpr (Or.inr edited)
    · apply Finset.mem_union.mpr
      left
      unfold mismatchSet at old ⊢
      have differs := (Finset.mem_filter.mp old).2
      rw [unchanged e edited] at differs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, differs⟩
  exact (Finset.card_le_card subset).trans (Finset.card_union_le _ _)

theorem skip_reference (reference nominal proposed : Edge → ℝ) (writes : Finset Edge)
    (unchanged : ∀ e ∉ writes, nominal e = proposed e) (limit : ℕ)
    (gap : limit + writes.card < (mismatchSet reference nominal).card) :
    limit < (mismatchSet reference proposed).card := by
  have h := mismatch_bound reference nominal proposed writes unchanged
  omega

/-- Any coordinatewise count can be updated using only the written indices.
The router uses this for both mismatches and ineligible conductances. -/
theorem count_after_writes {α : Type*} [DecidableEq α]
    (before after writes : Finset α)
    (unchanged : ∀ e ∉ writes, e ∈ before ↔ e ∈ after) :
    after.card + (before ∩ writes).card = before.card + (after ∩ writes).card := by
  have outside : before \ writes = after \ writes := by
    ext e
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨old, h⟩
      exact ⟨(unchanged e h).mp old, h⟩
    · rintro ⟨new, h⟩
      exact ⟨(unchanged e h).mpr new, h⟩
  have h₁ := Finset.card_sdiff_add_card_inter before writes
  have h₂ := Finset.card_sdiff_add_card_inter after writes
  rw [outside] at h₁
  omega

/-- A patch energy with a fixed contribution and one term per editable edge. -/
def energy (fixed : ℝ) (w drop : Edge → ℝ) : ℝ :=
  fixed + ∑ e, w e * (drop e)^2

theorem split_energy (fixed : ℝ) (w r drop : Edge → ℝ) :
    energy fixed w drop = energy fixed r drop + energy 0 (fun e => w e - r e) drop := by
  unfold energy
  simp only [zero_add, sub_mul, Finset.sum_sub_distrib]
  ring

theorem floor_energy_dominates (fixed : ℝ) (w : Scenario → Edge → ℝ)
    (r drop : Edge → ℝ) (admissible : ∀ s e, r e ≤ w s e) :
    energy fixed r drop ≤ energy fixed (floorWeights w) drop := by
  unfold energy
  exact add_le_add_left (Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_right (reference_le_floor w r admissible e) (sq_nonneg _)) _

/-- For each direction, taking the floor minimizes the updated-to-reference
energy ratio among admissible references with positive energy. -/
theorem floor_minimizes_relative_energy (fixed : ℝ) (w : Scenario → Edge → ℝ)
    (r drop : Edge → ℝ) (admissible : ∀ s e, r e ≤ w s e) (s : Scenario)
    (reference_positive : 0 < energy fixed r drop) (scenario_nonnegative : 0 ≤ energy fixed (w s) drop) :
    energy fixed (w s) drop / energy fixed (floorWeights w) drop ≤
      energy fixed (w s) drop / energy fixed r drop :=
  div_le_div_of_nonneg_left scenario_nonnegative reference_positive
    (floor_energy_dominates fixed w r drop admissible)

/-- Bound the represented weight when a rounded difference is added
mathematically to its exact stored reference. -/
theorem subtraction_enclosure (r w d ε γ : ℝ)
    (unit_nonnegative : 0 ≤ ε) (relative_change : |w - r| ≤ γ * w)
    (rounded : |d - (w - r)| ≤ ε * |w - r|) :
    (1 - ε * γ) * w ≤ r + d ∧ r + d ≤ (1 + ε * γ) * w := by
  have error := rounded.trans (mul_le_mul_of_nonneg_left relative_change unit_nonnegative)
  rcases abs_le.mp error with ⟨lo, hi⟩
  constructor <;> nlinarith only [lo, hi]

/-- The lower reference gives a relative bound on every revised conductance,
including the zero case. This assumes the usual relative subtraction model. -/
theorem floor_subtraction_enclosure (r w d ε : ℝ)
    (unit_nonnegative : 0 ≤ ε) (nonnegative : 0 ≤ r) (lower : r ≤ w)
    (rounded : |d - (w - r)| ≤ ε * |w - r|) :
    (1 - ε) * w ≤ r + d ∧ r + d ≤ (1 + ε) * w := by
  have relative : |w - r| ≤ 1 * w := by
    rw [abs_of_nonneg (sub_nonneg.mpr lower), one_mul]
    linarith
  simpa using subtraction_enclosure r w d ε 1 unit_nonnegative relative rounded

/-- A per-edge relative bound gives a bound on the entire energy without
a graph-size or dynamic-range factor. -/
theorem energy_enclosure (fixed ρ : ℝ) (original represented drop : Edge → ℝ)
    (fixed_nonnegative : 0 ≤ fixed) (rho_nonnegative : 0 ≤ ρ)
    (edge_bound : ∀ e, (1 - ρ) * original e ≤ represented e ∧
      represented e ≤ (1 + ρ) * original e) :
    (1 - ρ) * energy fixed original drop ≤ energy fixed represented drop ∧
      energy fixed represented drop ≤ (1 + ρ) * energy fixed original drop := by
  have low_fixed : (1 - ρ) * fixed ≤ fixed := by nlinarith
  have high_fixed : fixed ≤ (1 + ρ) * fixed := by nlinarith
  unfold energy
  simp only [mul_add, Finset.mul_sum, ← mul_assoc]
  exact ⟨add_le_add low_fixed (Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (edge_bound e).1 (sq_nonneg _)),
    add_le_add high_fixed (Finset.sum_le_sum fun e _ =>
      mul_le_mul_of_nonneg_right (edge_bound e).2 (sq_nonneg _))⟩

theorem floor_rounding_energy (fixed ε : ℝ) (w r d drop : Edge → ℝ)
    (fixed_nonnegative : 0 ≤ fixed) (unit_nonnegative : 0 ≤ ε)
    (lower : ∀ e, 0 ≤ r e ∧ r e ≤ w e)
    (rounded : ∀ e, |d e - (w e - r e)| ≤ ε * |w e - r e|) :
    (1 - ε) * energy fixed w drop ≤ energy fixed (fun e => r e + d e) drop ∧
      energy fixed (fun e => r e + d e) drop ≤ (1 + ε) * energy fixed w drop :=
  energy_enclosure fixed ε w (fun e => r e + d e) drop fixed_nonnegative unit_nonnegative
    fun e => floor_subtraction_enclosure (r e) (w e) (d e) ε unit_nonnegative
      (lower e).1 (lower e).2 (rounded e)

/-- The two directional inequalities of a symmetric matrix sandwich imply
the squared bilinear voltage bound. The letters are coefficients of the
quadratic forms at the plus and minus combinations of two directions. -/
theorem voltage_radius_squared (a b c u v z : ℝ)
    (upper_plus : ∀ t : ℝ,
      u * (t * t) + 2 * z * t + v ≤ a * (t * t) + 2 * c * t + b)
    (lower_minus : ∀ t : ℝ,
      -(a * (t * t) - 2 * c * t + b) ≤ u * (t * t) - 2 * z * t + v) :
    z * z ≤ a * b := by
  have nonnegative (t : ℝ) : 0 ≤ a * (t * t) + (-2 * z) * t + b := by
    linarith only [upper_plus t, lower_minus t]
  have bound := discrim_le_zero nonnegative
  unfold discrim at bound
  nlinarith only [bound]

/-- Edgewise lower bounds are stricter than energy domination. Two
strengthened arms can compensate for a weaker edge between their tips. -/
theorem triangle_signed_increment_nonnegative (a b : ℝ) :
    0 ≤ -(a - b)^2 + 2 * a^2 + 2 * b^2 := by
  nlinarith [sq_nonneg (a + b)]

end PatchReferences

#print axioms PatchReferences.floor_support_subset
#print axioms PatchReferences.floor_minimizes_relative_energy
#print axioms PatchReferences.floor_rounding_energy
#print axioms PatchReferences.skip_reference
#print axioms PatchReferences.count_after_writes
#print axioms PatchReferences.voltage_radius_squared
