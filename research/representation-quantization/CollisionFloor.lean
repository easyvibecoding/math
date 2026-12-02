import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Basic

namespace CollisionFloor

/-- A deterministic binary head makes one prediction for an entire code group. -/
def groupErrors (prediction : Bool) (negative positive : ℕ) : ℕ :=
  if prediction then negative else positive

/-- Ties can be assigned to either label, here the negative label. -/
def majority (negative positive : ℕ) : Bool :=
  decide (negative < positive)

theorem min_le_groupErrors (prediction : Bool) (negative positive : ℕ) :
    min negative positive ≤ groupErrors prediction negative positive := by
  cases prediction
  · exact min_le_right negative positive
  · exact min_le_left negative positive

theorem majority_errors_eq_min (negative positive : ℕ) :
    groupErrors (majority negative positive) negative positive = min negative positive := by
  by_cases h : negative < positive
  · simp [majority, groupErrors, h, min_eq_left (Nat.le_of_lt h)]
  · simp [majority, groupErrors, h, min_eq_right (Nat.le_of_not_gt h)]

/-- Summing groupwise minority counts gives a lower bound on evaluation errors. -/
theorem empirical_floor_le {Code : Type*} (codes : Finset Code)
    (negative positive : Code → ℕ) (prediction : Code → Bool) :
    (∑ code ∈ codes, min (negative code) (positive code)) ≤
      ∑ code ∈ codes, groupErrors (prediction code) (negative code) (positive code) := by
  exact Finset.sum_le_sum fun code _ =>
    min_le_groupErrors (prediction code) (negative code) (positive code)

/-- The evaluation-label majority oracle attains the bound. -/
theorem empirical_floor_attained {Code : Type*} (codes : Finset Code)
    (negative positive : Code → ℕ) :
    (∑ code ∈ codes, groupErrors (majority (negative code) (positive code))
        (negative code) (positive code)) =
      ∑ code ∈ codes, min (negative code) (positive code) := by
  simp only [majority_errors_eq_min]

theorem merge_pair_floor_le (a b c d : ℕ) :
    min a b + min c d ≤ min (a + c) (b + d) := by
  exact le_min (Nat.add_le_add (min_le_left a b) (min_le_left c d))
    (Nat.add_le_add (min_le_right a b) (min_le_right c d))

/-- Combining finitely many fine groups into one coarse group can only raise the floor. -/
theorem merge_finset_floor_le {Code : Type*} (fine : Finset Code)
    (negative positive : Code → ℕ) :
    (∑ code ∈ fine, min (negative code) (positive code)) ≤
      min (∑ code ∈ fine, negative code) (∑ code ∈ fine, positive code) := by
  exact le_min
    (Finset.sum_le_sum fun code _ => min_le_left (negative code) (positive code))
    (Finset.sum_le_sum fun code _ => min_le_right (negative code) (positive code))

/-- Sum the merge inequality over the coarse groups of a fixed partition. -/
theorem coarsening_floor_le {Fine Coarse : Type*} (coarse : Finset Coarse)
    (fineGroups : Coarse → Finset Fine) (negative positive : Fine → ℕ) :
    (∑ bin ∈ coarse, ∑ code ∈ fineGroups bin, min (negative code) (positive code)) ≤
      ∑ bin ∈ coarse, min (∑ code ∈ fineGroups bin, negative code)
        (∑ code ∈ fineGroups bin, positive code) := by
  exact Finset.sum_le_sum fun bin _ => merge_finset_floor_le (fineGroups bin) negative positive

/-- A deterministic coarsening map partitions the fine groups into actual fibres. -/
theorem map_floor_le {Fine Coarse : Type*} [DecidableEq Coarse] (fine : Finset Fine)
    (coarsen : Fine → Coarse) (negative positive : Fine → ℕ) :
    (∑ code ∈ fine, min (negative code) (positive code)) ≤
      ∑ bin ∈ fine.image coarsen, min (∑ code ∈ fine with coarsen code = bin, negative code)
        (∑ code ∈ fine with coarsen code = bin, positive code) := by
  calc
    _ = ∑ bin ∈ fine.image coarsen, ∑ code ∈ fine with coarsen code = bin,
          min (negative code) (positive code) :=
      (Finset.sum_fiberwise_of_maps_to
        (fun _ membership => Finset.mem_image_of_mem coarsen membership)
        (fun code => min (negative code) (positive code))).symm
    _ ≤ _ := coarsening_floor_le (fine.image coarsen)
      (fun bin => fine.filter fun code => coarsen code = bin) negative positive

#print axioms empirical_floor_le
#print axioms empirical_floor_attained
#print axioms merge_pair_floor_le
#print axioms map_floor_le

end CollisionFloor
