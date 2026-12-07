import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourSideTransmission

def Before (a b c d : ℝ) : Prop :=
  a < c ∧ a < d ∧ b < c ∧ b < d

def Separated (a b c d : ℝ) : Prop :=
  Before a b c d ∨ Before c d a b

def SameSideOfZero (s t : ℝ) : Prop :=
  (s < 0 ∧ t < 0) ∨ (0 < s ∧ 0 < t)

structure FlipCoordinates (a b xU yU xV yV : ℝ) : Prop where
  aPositive : 0 < a
  bPositive : 0 < b
  distinctBaseMarks : a ≠ 1
  onDiagonal : xU+yU = 1
  uOnTransversal : b*xU+a*yU = a*b
  vOnTransversal : b*xV+a*yV = a*b
  uOutsideDiagonalBlock : yU < 0 ∨ 1 < yU
  transversalSplit : Separated yU 0 b yV

theorem forcesOppositeSides {a b xU yU xV yV : ℝ}
    (h : FlipCoordinates a b xU yU xV yV) : yU < 0 ∧ 0 < yV := by
  have first := h.transversalSplit.resolve_right
    (fun later => (not_lt_of_ge h.bPositive.le) later.2.1)
  have hBX : 0 < b*xU := by
    have right := mul_pos h.aPositive (sub_pos.mpr first.1)
    nlinarith only [right, h.uOnTransversal]
  have uX : 0 < xU :=
    (mul_pos_iff.mp hBX).elim (fun g => g.2)
      (fun g => False.elim ((not_lt_of_ge h.bPositive.le) g.1))
  have uY : yU < 0 := h.uOutsideDiagonalBlock.resolve_right
    (fun below => by linarith only [below, uX, h.onDiagonal])
  exact ⟨uY, first.2.2.2⟩

theorem possibleInterceptBranches {a b xU yU xV yV : ℝ}
    (h : FlipCoordinates a b xU yU xV yV) :
    (0 < b ∧ b < a ∧ a < 1) ∨ (1 < a ∧ a < b) := by
  have uY := (forcesOppositeSides h).1
  have xu : xU = 1-yU := by linarith only [h.onDiagonal]
  have eq := h.uOnTransversal
  rw [xu] at eq
  have hf : (a-b)*yU = b*(a-1) := by nlinarith only [eq]
  rcases lt_or_gt_of_ne h.distinctBaseMarks with hLow | hHigh
  · have rhs := mul_neg_of_pos_of_neg h.bPositive (sub_neg.mpr hLow)
    by_cases hBA : b < a
    · exact Or.inl ⟨h.bPositive, hBA, hLow⟩
    · have lhs := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (not_lt.mp hBA)) uY.le
      linarith only [lhs, rhs, hf]
  · have rhs := mul_pos h.bPositive (sub_pos.mpr hHigh)
    by_cases hAB : a < b
    · exact Or.inr ⟨hHigh, hAB⟩
    · have lhs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (not_lt.mp hAB)) uY.le
      linarith only [lhs, rhs, hf]

theorem collinearJoinAtAnchor {d g v : ℝ} (hd : d < 1) (hv : 0 < v) :
    (∃ w : ℝ, w < 0 ∧ (g-d)*w = v*(1-d)) ↔ g < d := by
  have right := mul_pos hv (sub_pos.mpr hd)
  constructor
  · rintro ⟨w, hw, heq⟩
    by_contra! h
    have lhs := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hw.le
    linarith only [lhs, right, heq]
  · intro h
    have denominator := sub_neg.mpr h
    refine ⟨v*(1-d)/(g-d), div_neg_of_pos_of_neg right denominator, ?_⟩
    calc
      (g-d) * (v*(1-d)/(g-d)) = (v*(1-d)/(g-d)) * (g-d) := mul_comm _ _
      _ = v*(1-d) := div_mul_cancel₀ _ denominator.ne

/-- The open affine condition. The segment construction chooses its
anchor in the resulting nonempty interval away from incidental crossings. -/
theorem normalizedJoinIff {a b xU yU xV yV : ℝ}
    (h : FlipCoordinates a b xU yU xV yV) :
    (∃ d w : ℝ, d < a ∧ d < 1 ∧ w < 0 ∧ (xV+yV-d)*w = yV*(1-d)) ↔
      b < a ∧ a < 1 := by
  have vPos := (forcesOppositeSides h).2
  have eq : b*(xV+yV-a) = (b-a)*yV := by nlinarith only [h.vOnTransversal]
  constructor
  · rintro ⟨d, w, da, d1, wNeg, collinear⟩
    have dg := (collinearJoinAtAnchor d1 vPos).mp ⟨w, wNeg, collinear⟩
    rcases possibleInterceptBranches h with small | large
    · exact small.2
    · have right := mul_pos (sub_pos.mpr large.2) vPos
      have left := mul_neg_of_pos_of_neg h.bPositive (sub_neg.mpr (dg.trans da))
      linarith only [left, right, eq]
  · rintro ⟨ba, a1⟩
    have right := mul_neg_of_neg_of_pos (sub_neg.mpr ba) vPos
    have ga : xV+yV < a := by
      by_contra! opposite
      have left := mul_nonneg h.bPositive.le (sub_nonneg.mpr opposite)
      linarith only [left, right, eq]
    let d := (xV+yV+a)/2
    have dg : xV+yV < d := by dsimp [d]; linarith only [ga]
    have da : d < a := by dsimp [d]; linarith only [ga]
    have d1 := da.trans a1
    obtain ⟨w, wNeg, collinear⟩ := (collinearJoinAtAnchor d1 vPos).mpr dg
    exact ⟨d, w, da, d1, wNeg, collinear⟩

theorem closedRelayImpossible {a b xU yU xV yV yW : ℝ}
    (h : FlipCoordinates a b xU yU xV yV)
    (atA : SameSideOfZero yU yW) (atB : SameSideOfZero yV yW) :
    False := by
  have flip := forcesOppositeSides h
  have wNeg := (atA.resolve_right
    (fun signs => (not_lt_of_ge flip.1.le) signs.1)).2
  have wPos := (atB.resolve_left
    (fun signs => (not_lt_of_ge flip.2.le) signs.1)).2
  exact (not_lt_of_ge wPos.le) wNeg

#print axioms forcesOppositeSides
#print axioms possibleInterceptBranches
#print axioms collinearJoinAtAnchor
#print axioms normalizedJoinIff
#print axioms closedRelayImpossible

end RankFourSideTransmission
