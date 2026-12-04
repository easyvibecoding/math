import Lean

namespace LostReceipt

def effectCount (alreadyApplied retry : Bool) : Nat :=
  (if alreadyApplied then 1 else 0) + (if retry then 1 else 0)

theorem no_local_exactly_once {View : Type} (retry : View → Bool)
    (notSent sentButUnconfirmed : View) (indistinguishable : notSent = sentButUnconfirmed) :
    ¬ (effectCount false (retry notSent) = 1 ∧ effectCount true (retry sentButUnconfirmed) = 1) := by
  subst sentButUnconfirmed
  cases h : retry notSent <;> simp [effectCount, h]

/-- The abstract receiver changes the effect and its durable seen bit in one step. -/
def durableReceive (seen : Bool) : Bool × Nat :=
  if seen then (true, 0) else (true, 1)

theorem durable_retry_does_not_repeat (seen : Bool) :
    (durableReceive (durableReceive seen).1).2 = 0 := by
  cases seen <;> decide

theorem unseen_then_retried_has_one_effect :
    (durableReceive false).2 + (durableReceive (durableReceive false).1).2 = 1 := by
  decide

#print axioms no_local_exactly_once
#print axioms durable_retry_does_not_repeat
#print axioms unseen_then_retried_has_one_effect

end LostReceipt
