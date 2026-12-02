import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

open scoped BigOperators

namespace ContextBudget

/-- Eliminating the third ray in a private context leaves an at-most-one constraint. -/
theorem private_completion_iff (a b : Bool) :
    (∃ c : Bool, a.toNat + b.toNat + c.toNat = 1) ↔ ¬ (a = true ∧ b = true) := by
  cases a <;> cases b <;> decide

/-- A private context is live under two of the three coordinate-axis choices. -/
def liveCount {n : ℕ} (live : Fin n → Fin 3 → Bool) (a : Fin 3) : ℕ :=
  ∑ e, (live e a).toNat

/-- The certificate's per-axis bound implies at least 36 private contexts. -/
theorem private_bound {n : ℕ} (live : Fin n → Fin 3 → Bool)
    (live_twice : ∀ e, (∑ a : Fin 3, (live e a).toNat) = 2)
    (axis_bound : ∀ a, 24 ≤ liveCount live a) :
    36 ≤ n := by
  have h : 72 ≤ ∑ a : Fin 3, (∑ e : Fin n, (live e a).toNat) := by
    calc
      72 = ∑ _a : Fin 3, (24 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun a _ ↦ axis_bound a)
  rw [Finset.sum_comm] at h
  simp_rw [live_twice] at h
  simp at h
  omega

/-- Both budgets are saturated if a contradiction uses at most 50 contexts. -/
theorem equality_case {core added : ℕ} (core_bound : 14 ≤ core)
    (added_bound : 36 ≤ added) (total : core + added ≤ 50) :
    core = 14 ∧ added = 36 := by
  omega

/-- The optional-core frontier also bounds the number of distinct rays used. -/
theorem ray_budget {planes support added rays : ℕ}
    (frontier : (planes = 7 ∧ 12 ≤ support) ∨ (planes = 8 ∧ 8 ≤ support) ∨
      (planes = 9 ∧ 4 ≤ support))
    (added_bound : 36 ≤ added) (disjoint_rays : 3 + 2 * planes + 3 * support + added ≤ rays) :
    69 ≤ rays ∧ (rays = 69 → planes = 9 ∧ support = 4 ∧ added = 36) := by
  rcases frontier with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega

end ContextBudget

#print axioms ContextBudget.private_completion_iff
#print axioms ContextBudget.private_bound
#print axioms ContextBudget.equality_case
#print axioms ContextBudget.ray_budget
