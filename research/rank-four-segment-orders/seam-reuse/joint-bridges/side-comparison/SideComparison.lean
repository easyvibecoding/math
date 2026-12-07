import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace RankFourSideComparison

/-- The order of two labelled blocks, up to reversal of the support line. -/
def BlocksSeparate (a b c d : ℝ) : Prop :=
  (a < c ∧ a < d ∧ b < c ∧ b < d) ∨
  (c < a ∧ d < a ∧ c < b ∧ d < b)

def ClosedInterval (l r x : ℝ) : Prop := l ≤ x ∧ x ≤ r

def Exclusive (l r l' r' x : ℝ) : Prop :=
  ClosedInterval l r x ∧ ¬ ClosedInterval l' r' x

/-- The exclusive marks of two literal collinear segments cannot interleave. -/
theorem splitOrderFromClosedIntervals {l r l' r' a b c d : ℝ}
    (ha : Exclusive l r l' r' a) (hb : Exclusive l r l' r' b)
    (hc : Exclusive l' r' l r c) (hd : Exclusive l' r' l r d) :
    BlocksSeparate a b c d := by
  unfold Exclusive ClosedInterval at *
  rcases le_total l l' with hl | hl
  · have hr : r < r' := by
      by_contra! h
      exact hc.2 ⟨hl.trans hc.1.1, hc.1.2.trans h⟩
    have xa : a < l' := lt_of_not_ge fun h => ha.2 ⟨h, ha.1.2.trans hr.le⟩
    have xb : b < l' := lt_of_not_ge fun h => hb.2 ⟨h, hb.1.2.trans hr.le⟩
    exact Or.inl ⟨xa.trans_le hc.1.1, xa.trans_le hd.1.1,
      xb.trans_le hc.1.1, xb.trans_le hd.1.1⟩
  · have hr : r' < r := by
      by_contra! h
      exact ha.2 ⟨hl.trans ha.1.1, ha.1.2.trans h⟩
    have xc : c < l := lt_of_not_ge fun h => hc.2 ⟨h, hc.1.2.trans hr.le⟩
    have xd : d < l := lt_of_not_ge fun h => hd.2 ⟨h, hd.1.2.trans hr.le⟩
    exact Or.inr ⟨xc.trans_le ha.1.1, xd.trans_le ha.1.1,
      xc.trans_le hb.1.1, xd.trans_le hb.1.1⟩

theorem parallelBlocksAgree {o₁ o₂ b₁ b₂ : ℝ}
    (h : BlocksSeparate o₁ o₂ b₁ b₂) : 0 < (b₁-o₁)*(b₂-o₂) := by
  rcases h with h | h
  · exact mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2.2.2)
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr h.1) (sub_neg.mpr h.2.2.2)

theorem crossedBlocksDisagree {o₁ o₂ b₁ b₂ : ℝ}
    (h : BlocksSeparate o₁ b₂ b₁ o₂) : (b₁-o₁)*(b₂-o₂) < 0 := by
  rcases h with h | h
  · exact mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (sub_neg.mpr h.2.2.2)
  · exact mul_neg_of_neg_of_pos (sub_neg.mpr h.1) (sub_pos.mpr h.2.2.2)

/-- Each input area has the sign of the same signal on its local orientation
of the auxiliary reference. The master orientation of that line is arbitrary. -/
theorem signComparison {p q d₁ d₂ h : ℝ}
    (left : 0 < p*(d₁*h)) (right : 0 < q*(d₂*h)) :
    (0 < p*q ↔ 0 < d₁*d₂) ∧ (p*q < 0 ↔ d₁*d₂ < 0) := by
  have positive : 0 < ((p*q)*(d₁*d₂))*h^2 := by
    calc
      0 < (p*(d₁*h))*(q*(d₂*h)) := mul_pos left right
      _ = ((p*q)*(d₁*d₂))*h^2 := by ring
  have aligned : 0 < (p*q)*(d₁*d₂) := pos_of_mul_pos_left positive (sq_nonneg h)
  rcases mul_pos_iff.mp aligned with plus | minus
  · exact ⟨⟨fun _ => plus.2, fun _ => plus.1⟩,
      ⟨fun contra => False.elim (not_lt_of_ge plus.1.le contra),
       fun contra => False.elim (not_lt_of_ge plus.2.le contra)⟩⟩
  · exact ⟨⟨fun contra => False.elim (not_lt_of_ge minus.1.le contra),
             fun contra => False.elim (not_lt_of_ge minus.2.le contra)⟩,
      ⟨fun _ => minus.2, fun _ => minus.1⟩⟩

theorem incidenceComparatorSigns {p q o₁ o₂ b₁ b₂ h : ℝ}
    (left : 0 < p*((b₁-o₁)*h)) (right : 0 < q*((b₂-o₂)*h)) :
    (BlocksSeparate o₁ o₂ b₁ b₂ → 0 < p*q) ∧
    (BlocksSeparate o₁ b₂ b₁ o₂ → p*q < 0) := by
  have iffSigns := signComparison left right
  exact ⟨fun tab => iffSigns.1.mpr (parallelBlocksAgree tab),
         fun tab => iffSigns.2.mpr (crossedBlocksDisagree tab)⟩

def refHeight (o₁ o₂ x : ℝ) : ℝ := (1-x)*o₁+x*o₂

theorem refHeightBounds {o₁ o₂ x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (ho : o₁ ≤ o₂) : o₁ ≤ refHeight o₁ o₂ x ∧ refHeight o₁ o₂ x ≤ o₂ := by
  unfold refHeight
  constructor
  · nlinarith only [mul_nonneg hx₀ (sub_nonneg.mpr ho)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr ho)]

/-- The signals at height 1 cannot both be on an exterior tail of the
required comparison carriers when the two old split references stay fixed. -/
theorem aDirectLaneHasSmallerResidual {o₁ o₂ a₁ a₂ x₁ x₂ : ℝ}
    (ho₁ : o₁ < 1/2) (ho₂ : o₂ < 1/2) (ha₁ : 1 < a₁) (ha₂ : 1 < a₂)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1) :
    (0 < 1-refHeight o₁ o₂ x₁ ∧ 1-refHeight o₁ o₂ x₁ < a₁-o₁) ∨
    (0 < 1-refHeight o₁ o₂ x₂ ∧ 1-refHeight o₁ o₂ x₂ < a₂-o₂) := by
  rcases le_total o₁ o₂ with h | h
  · have bounds := refHeightBounds hx₁₀ hx₁₁ h
    exact Or.inl ⟨by linarith [bounds.2], by linarith [bounds.1]⟩
  · have symmetry : refHeight o₁ o₂ x₂ = refHeight o₂ o₁ (1-x₂) := by
      unfold refHeight
      ring
    rw [symmetry]
    have bounds := refHeightBounds (x := 1-x₂) (by linarith) (by linarith) h
    exact Or.inr ⟨by linarith [bounds.2], by linarith [bounds.1]⟩

theorem rootPastSignal {a s t : ℝ} (hs : 0 < s) (hsa : s < a)
    (root : a+t*(s-a) = 0) : 1 < t := by
  by_contra! ht
  nlinarith only [root, hs, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hsa.le)]

theorem fixedParallelInputsNoDirectComparison {o₁ o₂ a₁ a₂ x₁ x₂ t₁ t₂ : ℝ}
    (ho₁ : o₁ < 1/2) (ho₂ : o₂ < 1/2) (ha₁ : 1 < a₁) (ha₂ : 1 < a₂)
    (hx₁₀ : 0 ≤ x₁) (hx₁₁ : x₁ ≤ 1) (hx₂₀ : 0 ≤ x₂) (hx₂₁ : x₂ ≤ 1)
    (root₁ : (a₁-o₁)+t₁*((1-refHeight o₁ o₂ x₁)-(a₁-o₁)) = 0)
    (root₂ : (a₂-o₂)+t₂*((1-refHeight o₁ o₂ x₂)-(a₂-o₂)) = 0)
    (exterior₁ : ¬ 1 < t₁) (exterior₂ : ¬ 1 < t₂) : False := by
  rcases aDirectLaneHasSmallerResidual ho₁ ho₂ ha₁ ha₂ hx₁₀ hx₁₁ hx₂₀ hx₂₁ with l | r
  · exact exterior₁ (rootPastSignal l.1 l.2 root₁)
  · exact exterior₂ (rootPastSignal r.1 r.2 root₂)

/-- In parallel co-oriented ports, the two anchors have positive residual
above the line through the pivots. The crossed split would force inconsistent
horizontal coordinates for the shared exterior signal. -/
theorem parallelCoOrientedNoCrossedComparison {a₁ a₂ b₁ b₂ t₁ t₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hb₁ : 0 < b₁) (hb₂ : b₂ < 1) (hb : b₂ < b₁)
    (outside₁ : t₁ < 0 ∨ 1 < t₁) (outside₂ : t₂ < 0 ∨ 1 < t₂)
    (height : (1-t₁)*a₁ = (1-t₂)*a₂)
    (coordinate : t₁*b₁ = 1+t₂*(b₂-1)) : False := by
  rcases outside₁ with h₁ | h₁ <;> rcases outside₂ with h₂ | h₂
  · have left := mul_neg_of_neg_of_pos h₁ hb₁
    have right := mul_pos_of_neg_of_neg h₂ (sub_neg.mpr hb₂)
    linarith
  · have left := mul_pos (by linarith : 0 < 1-t₁) ha₁
    have right := mul_neg_of_neg_of_pos (sub_neg.mpr h₂) ha₂
    linarith
  · have left := mul_neg_of_neg_of_pos (sub_neg.mpr h₁) ha₁
    have right := mul_pos (by linarith : 0 < 1-t₂) ha₂
    linarith
  · have left := mul_pos (sub_pos.mpr h₁) hb₁
    have right := mul_neg_of_pos_of_neg (sub_pos.mpr h₂) (sub_neg.mpr hb₂)
    linarith

theorem noNegativeComparisonCycle {ι : Type*} [Fintype ι] (next : Equiv.Perm ι)
    (area relation : ι → ℝ) (edge : ∀ i, 0 < relation i * (area i * area (next i)))
    (odd : (∏ i, relation i) < 0) : False := by
  have product : 0 < ∏ i, relation i * (area i * area (next i)) :=
    Finset.prod_pos fun i _ => edge i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp next area] at product
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg odd.le (mul_self_nonneg _))) product

theorem rationalPrototypeBlocks :
    BlocksSeparate (1/64) (1/64) (77/128) (77/128) ∧
    BlocksSeparate (63/64) (63/64) (51/128) (51/128) ∧
    BlocksSeparate (1/64) (51/128) (77/128) (63/64) := by
  unfold BlocksSeparate
  norm_num

#print axioms splitOrderFromClosedIntervals
#print axioms incidenceComparatorSigns
#print axioms fixedParallelInputsNoDirectComparison
#print axioms parallelCoOrientedNoCrossedComparison
#print axioms noNegativeComparisonCycle
#print axioms rationalPrototypeBlocks

end RankFourSideComparison
