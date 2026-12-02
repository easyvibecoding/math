import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace FailureDepth

theorem untouched_branch {k : ℕ} (closed : Finset (Fin k × Bool))
    (small : closed.card < k) :
    ∃ j : Fin k, (j, false) ∉ closed ∧ (j, true) ∉ closed := by
  classical
  by_contra absent
  have covered : (Finset.univ : Finset (Fin k)) ⊆ closed.image Prod.fst := by
    intro j _
    by_cases left : (j, false) ∈ closed
    · exact Finset.mem_image.mpr ⟨(j, false), left, rfl⟩
    · have right : (j, true) ∈ closed := by
        by_contra noRight
        exact absent ⟨j, left, noRight⟩
      exact Finset.mem_image.mpr ⟨(j, true), right, rfl⟩
  exact (not_le_of_gt small)
    (by simpa using (Finset.card_le_card covered).trans Finset.card_image_le)

theorem two_cells_require_two_budgets {Edge : Type*} [DecidableEq Edge]
    (k : ℕ) (a b closed : Finset Edge) (separate : Disjoint a b)
    (aClosed : a ⊆ closed) (bClosed : b ⊆ closed)
    (aCost : k ≤ a.card) (bCost : k ≤ b.card) :
    2 * k ≤ closed.card := by
  calc
    2 * k = k + k := by omega
    _ ≤ a.card + b.card := Nat.add_le_add aCost bCost
    _ = (a ∪ b).card := (Finset.card_union_of_disjoint separate).symm
    _ ≤ closed.card := Finset.card_le_card (Finset.union_subset aClosed bClosed)

theorem exact_coordinate_readout {Code : Type*} [Fintype Code]
    {n alphabet : ℕ} (encode : (Fin n → Fin alphabet) → Code)
    (read : Code → Fin n → ℕ) (offset : Fin n → ℕ)
    (correct : ∀ x j, read (encode x) j = offset j + (x j).val) :
    alphabet ^ n ≤ Fintype.card Code := by
  have injective : Function.Injective encode := by
    intro a b same
    funext j
    apply Fin.ext
    have eq : offset j + (a j).val = offset j + (b j).val := by
      rw [← correct a j, ← correct b j, same]
    exact Nat.add_left_cancel eq
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode injective

theorem additive_coordinate_packing {Code : Type*} [Fintype Code]
    {n anchors : ℕ} (encode : (Fin n → Fin anchors) → Code)
    (estimate : Code → Fin n → ℝ) (offset : Fin n → ℝ)
    (epsilon step : ℝ) (noise : 0 ≤ epsilon) (spacing : 2 * epsilon < step)
    (correct : ∀ x j,
      |estimate (encode x) j - (offset j + step * ((x j).val : ℝ))| ≤ epsilon) :
    anchors ^ n ≤ Fintype.card Code := by
  have stepPos : 0 < step := by linarith
  have separation {a b : Fin anchors} (lt : a.val < b.val) (mid base : ℝ)
      (ac : |mid - (base + step * (a.val : ℝ))| ≤ epsilon)
      (bc : |mid - (base + step * (b.val : ℝ))| ≤ epsilon) : False := by
    have gap : (a.val : ℝ) + 1 ≤ (b.val : ℝ) := by
      exact_mod_cast (show a.val + 1 ≤ b.val by omega)
    have mul := mul_le_mul_of_nonneg_left gap stepPos.le
    have al := (abs_le.mp ac).2
    have bl := (abs_le.mp bc).1
    linarith
  have injective : Function.Injective encode := by
    intro a b same
    funext j
    apply Fin.ext
    rcases lt_trichotomy (a j).val (b j).val with lt | eq | gt
    · have bc := correct b j
      rw [← same] at bc
      exact False.elim (separation lt _ _ (correct a j) bc)
    · exact eq
    · have ac := correct a j
      rw [same] at ac
      exact False.elim (separation gt _ _ (correct b j) ac)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective encode injective

theorem midpoint_error (lo hi value epsilon : ℝ)
    (lower : lo ≤ value) (upper : value ≤ hi)
    (diameter : hi - lo ≤ 2 * epsilon) :
    |(lo + hi) / 2 - value| ≤ epsilon := by
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end FailureDepth

#print axioms FailureDepth.untouched_branch
#print axioms FailureDepth.two_cells_require_two_budgets
#print axioms FailureDepth.exact_coordinate_readout
#print axioms FailureDepth.additive_coordinate_packing
#print axioms FailureDepth.midpoint_error
