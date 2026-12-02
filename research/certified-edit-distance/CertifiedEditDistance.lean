import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic

namespace CertifiedEditDistance

/-- Each edit can change the difference of consumed lengths by at most one. -/
theorem offset_band (d delta : ℤ) (before after budget : ℕ)
    (hprefix : |d| ≤ (before : ℤ)) (hsuffix : |delta - d| ≤ (after : ℤ))
    (hbudget : before + after ≤ budget) :
    |d| + |delta - d| ≤ (budget : ℤ) := by
  exact (add_le_add hprefix hsuffix).trans (by exact_mod_cast hbudget)

/-- The checked blocks outnumber the available disruptions. An injective
assignment of disrupted blocks to edit events therefore leaves an intact one. -/
theorem some_block_survives {Block Edit : Type*} (blocks : Finset Block)
    (events : Finset Edit) (intact : Block → Prop) (disruption : Block → Edit)
    (hc : events.card < blocks.card)
    (hit : ∀ b ∈ blocks, ¬ intact b → disruption b ∈ events)
    (disjoint : ∀ b ∈ blocks, ∀ c ∈ blocks, ¬ intact b → ¬ intact c →
      disruption b = disruption c → b = c) :
    ∃ b ∈ blocks, intact b := by
  by_contra h
  have miss : ∀ b ∈ blocks, ¬ intact b := fun b hb hi => h ⟨b, hb, hi⟩
  exact (not_le_of_gt hc) (Finset.card_le_card_of_injOn disruption
    (fun b hb => hit b hb (miss b hb))
    (by
      intro b hb c hc hbc
      exact disjoint b hb c hc (miss b hb) (miss c hc) hbc))

/-- Once an optimal path meets a certified cut, its two parts supply a matching
lower bound. The constant-cost premise moves that meeting point within the
equal run using common-prefix and common-suffix invariance. -/
theorem distance_splits_at_certified_run {Block Edit : Type*}
    (blocks : Finset Block) (events : Finset Edit)
    (intact : Block → Prop) (disruption : Block → Edit)
    (aligned : Block → Prop) (leftAt rightAt : Block → ℕ) (opt left right : ℕ)
    (hc : events.card < blocks.card)
    (hit : ∀ b ∈ blocks, ¬ intact b → disruption b ∈ events)
    (disjoint : ∀ b ∈ blocks, ∀ c ∈ blocks, ¬ intact b → ¬ intact c →
      disruption b = disruption c → b = c)
    (unique : ∀ b ∈ blocks, intact b → aligned b)
    (lower : ∀ b ∈ blocks, aligned b → leftAt b + rightAt b ≤ opt)
    (sameRun : ∀ b ∈ blocks, aligned b → leftAt b = left ∧ rightAt b = right)
    (concat : opt ≤ left + right) :
    opt = left + right := by
  obtain ⟨b, hb, hi⟩ := some_block_survives blocks events intact disruption hc hit disjoint
  have ha := unique b hb hi
  obtain ⟨hl, hr⟩ := sameRun b hb ha
  have bound := lower b hb ha
  rw [hl, hr] at bound
  exact Nat.le_antisymm concat bound

end CertifiedEditDistance
