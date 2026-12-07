import Mathlib.Tactic

namespace RankFourChartSigns

theorem positiveArcValue (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 < (1-t)*a + t*b := by
  rcases h0.lt_or_eq with ht | ht
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) ha.le) (mul_pos ht hb)
  · rw [← ht]
    simpa using ha

/-- A covector with nonzero values at the endpoints misses the
    entire chosen lift of the projective arc exactly for equal signs. -/
theorem missesChosenArc (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1-t)*a + t*b ≠ 0) ↔ 0 < a*b := by
  constructor
  · intro h
    by_contra! hn
    have hneg : a*b < 0 := lt_of_le_of_ne hn (mul_ne_zero ha hb)
    have hab : a-b ≠ 0 := by
      intro hdiff
      have same : a = b := sub_eq_zero.mp hdiff
      rw [same] at hneg
      exact (not_lt_of_ge (mul_self_nonneg b)) hneg
    have complement : 1-a/(a-b) = -b/(a-b) := by
      field_simp [hab]
    have entry : 0 < a/(a-b) ∧ 0 < -b/(a-b) := by
      rcases mul_neg_iff.mp hneg with h | h
      · exact ⟨div_pos h.1 (sub_pos.mpr (h.2.trans h.1)),
          div_pos (neg_pos.mpr h.2) (sub_pos.mpr (h.2.trans h.1))⟩
      · exact ⟨div_pos_of_neg_of_neg h.1 (sub_neg.mpr (h.1.trans h.2)),
          div_pos_of_neg_of_neg (neg_neg_of_pos h.2) (sub_neg.mpr (h.1.trans h.2))⟩
    have zero : (1-a/(a-b))*a + (a/(a-b))*b = 0 := by
      rw [complement]
      field_simp [hab]
      ring
    rw [← complement] at entry
    exact h (a/(a-b)) entry.1.le (by linarith [entry.2]) zero
  · intro h t h0 h1
    rcases mul_pos_iff.mp h with h | h
    · exact ne_of_gt (positiveArcValue a b t h.1 h.2 h0 h1)
    · have pos := positiveArcValue (-a) (-b) t (neg_pos.mpr h.1) (neg_pos.mpr h.2) h0 h1
      intro heq
      nlinarith only [pos, heq]

theorem sumZeroForbidsCommonSign (a b c : ℝ) (h : a+b+c=0) :
    ¬ ((0<a ∧ 0<b ∧ 0<c) ∨ (a<0 ∧ b<0 ∧ c<0)) := by
  rintro (⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩) <;> linarith

end RankFourChartSigns
