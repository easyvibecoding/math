import RankTwoPSDCompletion

namespace ArithmeticBalance

open scoped BigOperators

/-- In one integer coordinate, fixing the balancing phase to have negative sign
makes zero signed sum equivalent to solving the subset target. Apply to each
coordinate separately for the vector reduction. -/
theorem weighted_sign_balance {E : Type*} [DecidableEq E]
    (items selected : Finset E) (value : E → ℤ) (target : ℤ) :
    (∑ e ∈ items, (if e ∈ selected then -value e else value e)) -
      ((∑ e ∈ items, value e) - 2 * target) = 0 ↔
      (∑ e ∈ items with e ∈ selected, value e) = target := by
  have weighted :
      (∑ e ∈ items, (if e ∈ selected then -value e else value e)) =
        ∑ e ∈ items, (value e - 2 * (if e ∈ selected then value e else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> omega
  rw [weighted, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  omega

end ArithmeticBalance

#print axioms ArithmeticBalance.weighted_sign_balance
