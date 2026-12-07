import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourJointBridges

structure Coordinates where
  p : ℝ
  r : ℝ
  q : ℝ
  s : ℝ
  mP : ℝ
  mQ : ℝ
  mR : ℝ
  mS : ℝ
  px : ℝ
  qx : ℝ
  rw : ℝ
  sw : ℝ
  pq : ℝ
  pr : ℝ
  qs : ℝ
  rs : ℝ

def Before (a b c d : ℝ) : Prop := a < c ∧ a < d ∧ b < c ∧ b < d

def Separated (a b c d : ℝ) : Prop := Before a b c d ∨ Before c d a b

structure Marked (g : Coordinates) : Prop where
  pq : g.p + g.mP * g.pq = g.mQ * (g.pq - g.q)
  pr : g.p + g.mP * g.pr = g.r + g.mR * g.pr
  qs : g.mQ * (g.qs - g.q) = g.mS * (g.qs - g.s)
  rs : g.r + g.mR * g.rs = g.mS * (g.rs - g.s)
  splitP : Separated 0 g.pq g.px g.pr
  splitQ : Separated g.q g.pq g.qx g.qs
  splitR : Separated 0 g.pr g.rw g.rs
  splitS : Separated g.s g.qs g.rs g.sw

private theorem positiveFactor {a b : ℝ} (h : 0 < a*b) (hb : 0 ≤ b) : 0 < a := by
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hb)) h

private theorem centerSlopeChain (g : Coordinates) (marks : Marked g)
    (hy : g.r < g.p) (hz : g.s < g.q)
    (leftX : 0 < g.px ∧ g.px < g.qx)
    (leftY : 0 < g.mQ * (g.qx - g.q) ∧
      g.mQ * (g.qx - g.q) < g.p + g.mP * g.px) :
    Before 0 g.pq g.px g.pr ∧ Before g.q g.pq g.qx g.qs ∧
      0 < g.mS ∧ g.mS < g.mQ ∧ g.mQ < g.mP ∧ g.mP < g.mR := by
  have hP : Before 0 g.pq g.px g.pr :=
    marks.splitP.resolve_right fun h => (not_lt_of_ge leftX.1.le) h.1
  have pt : g.pq < g.qx := hP.2.2.1.trans leftX.2
  have hQ : Before g.q g.pq g.qx g.qs :=
    marks.splitQ.resolve_right fun h => (not_lt_of_ge pt.le) h.2.1
  have hQpos := positiveFactor leftY.1 (sub_nonneg.mpr hQ.1.le)
  have rise := mul_pos hQpos (sub_pos.mpr leftX.2)
  have hPQdiff : 0 < (g.mP - g.mQ) * (g.px - g.pq) := by
    nlinarith [marks.pq, leftY.2]
  have hQP : g.mQ < g.mP :=
    sub_pos.mp (positiveFactor hPQdiff (sub_nonneg.mpr hP.2.2.1.le))
  have hPRdiff : 0 < (g.mR - g.mP) * g.pr := by
    nlinarith [marks.pr, hy]
  have hPR : g.mP < g.mR := sub_pos.mp (positiveFactor hPRdiff hP.2.1.le)
  have rightOfS : g.s < g.qs := hz.trans hQ.2.1
  have hSval : 0 < g.mS * (g.qs - g.s) := by
    rw [← marks.qs]
    exact mul_pos hQpos (sub_pos.mpr hQ.2.1)
  have hSpos := positiveFactor hSval (sub_nonneg.mpr rightOfS.le)
  have hSQdiff : 0 < (g.mQ - g.mS) * (g.qs - g.q) := by
    have gap := mul_pos hSpos (sub_pos.mpr hz)
    nlinarith [marks.qs]
  have hSQ : g.mS < g.mQ :=
    sub_pos.mp (positiveFactor hSQdiff (sub_nonneg.mpr hQ.2.1.le))
  exact ⟨hP, hQ, hSpos, hSQ, hQP, hPR⟩

theorem jointBridgeSeparation (g : Coordinates) (marks : Marked g)
    (hy : 0 < g.r ∧ g.r < g.p) (hz : 0 < g.s ∧ g.s < g.q)
    (leftX : 0 < g.px ∧ g.px < g.qx)
    (leftY : 0 < g.mQ * (g.qx - g.q) ∧
      g.mQ * (g.qx - g.q) < g.p + g.mP * g.px) :
    (0 < g.mS ∧ g.mS < g.mQ ∧ g.mQ < g.mP ∧ g.mP < g.mR) ∧
      (0 < -g.rs ∧ -g.rs < -g.pq) ∧ g.rw < 0 ∧ g.mS * (g.sw - g.s) < 0 := by
  obtain ⟨_, _, hSpos, hSQ, hQP, hPR⟩ := centerSlopeChain g marks hy.2 hz.2 leftX leftY
  have hQpos := hSpos.trans hSQ
  have leftDen : 0 < g.mP - g.mQ := sub_pos.mpr hQP
  have rightDen : 0 < g.mR - g.mS := sub_pos.mpr (hSQ.trans (hQP.trans hPR))
  have denominators : g.mP - g.mQ < g.mR - g.mS := by linarith
  have leftNum : 0 < g.p + g.mQ * g.q :=
    add_pos (hy.1.trans hy.2) (mul_pos hQpos (hz.1.trans hz.2))
  have rightNum : 0 < g.r + g.mS * g.s := add_pos hy.1 (mul_pos hSpos hz.1)
  have numerators : g.r + g.mS * g.s < g.p + g.mQ * g.q := by
    have hm := mul_lt_mul_of_pos_right hSQ hz.1
    have hq := mul_lt_mul_of_pos_left hz.2 hQpos
    linarith
  have ratioPQ : -g.pq = (g.p + g.mQ * g.q) / (g.mP - g.mQ) :=
    (eq_div_iff leftDen.ne').mpr (by nlinarith [marks.pq])
  have ratioRS : -g.rs = (g.r + g.mS * g.s) / (g.mR - g.mS) :=
    (eq_div_iff rightDen.ne').mpr (by nlinarith [marks.rs])
  have orderRS : 0 < -g.rs := by rw [ratioRS]; exact div_pos rightNum rightDen
  have orderPQ : -g.rs < -g.pq := by
    rw [ratioRS, ratioPQ]
    exact ((div_lt_div_iff_of_pos_right rightDen).mpr numerators).trans
      (div_lt_div_of_pos_left leftNum leftDen denominators)
  have negRS : g.rs < 0 := neg_pos.mp orderRS
  have hR : Before g.rw g.rs 0 g.pr :=
    marks.splitR.resolve_left fun h => (not_lt_of_ge negRS.le) h.2.1
  have hS : Before g.rs g.sw g.s g.qs :=
    marks.splitS.resolve_left fun h => (not_lt_of_ge (negRS.trans hz.1).le) h.1
  exact ⟨⟨hSpos, hSQ, hQP, hPR⟩, ⟨orderRS, orderPQ⟩, hR.1,
    mul_neg_of_pos_of_neg hSpos (sub_neg.mpr hS.2.2.1)⟩

private theorem sameSidePositive {m z x y : ℝ}
    (hx : 0 < m*(x-z))
    (hs : (x < z ∧ y < z) ∨ (z < x ∧ z < y)) :
    0 < m*(y-z) := by
  rcases hs with h | h
  · have hm : 0 < -m := positiveFactor (by nlinarith [hx]) (sub_nonneg.mpr h.1.le)
    exact mul_pos_of_neg_of_neg (neg_pos.mp hm) (sub_neg.mpr h.2)
  · exact mul_pos (positiveFactor hx (sub_nonneg.mpr h.1.le)) (sub_pos.mpr h.2)

theorem sideChangeUnderCrossingSigns (g : Coordinates) (marks : Marked g)
    (hy : g.r < g.p) (hz : g.s < g.q) (hs : 0 ≤ g.s)
    (rAboveS : 0 < g.r + g.mS*g.s) (slopeS : 0 < g.mS) (pxPositive : 0 < g.px) :
    g.pq < g.rs ∧ g.rs < 0 ∧ g.rw < 0 ∧ g.mS*(g.sw-g.s) < 0 := by
  have hP : Before 0 g.pq g.px g.pr :=
    marks.splitP.resolve_right fun h => (not_lt_of_ge pxPositive.le) h.1
  have pAboveR : 0 < (g.mP-g.mR)*(0-g.pr) := by
    nlinarith [marks.pr]
  have pAboveRAtT :=
    sameSidePositive pAboveR (Or.inl ⟨hP.2.1, hP.2.2.2⟩)
  have sAboveQ : 0 < (g.mS-g.mQ)*(g.q-g.qs) := by
    nlinarith [marks.qs, mul_pos slopeS (sub_pos.mpr hz)]
  have sAboveQAtT : 0 < (g.mS-g.mQ)*(g.pq-g.qs) := by
    apply sameSidePositive sAboveQ
    rcases marks.splitQ with h | h
    · exact Or.inl ⟨h.2.1, h.2.2.2⟩
    · exact Or.inr ⟨h.2.2.1, h.2.2.2⟩
  have atT : (g.mR-g.mS)*(g.pq-g.rs) < 0 := by
    nlinarith [pAboveRAtT, sAboveQAtT, marks.pr, marks.qs, marks.pq, marks.rs]
  have atZero : 0 < (g.mR-g.mS)*(0-g.rs) := by
    nlinarith [marks.rs]
  have rsNegative : g.rs < 0 := by
    by_contra! h
    have rsPositive : 0 < g.rs := by
      by_contra! hz'
      rw [le_antisymm hz' h] at atZero
      simp at atZero
    have mNegative : g.mR-g.mS < 0 := by
      have hm : 0 < -(g.mR-g.mS) := positiveFactor (by nlinarith [atZero]) h
      exact neg_pos.mp hm
    have hR : Before 0 g.pr g.rw g.rs :=
      marks.splitR.resolve_right fun hR' => (not_lt_of_ge h) hR'.2.2.1
    have ht : g.pq < g.rs := hP.2.2.2.trans hR.2.2.2
    exact (not_lt_of_ge (mul_pos_of_neg_of_neg mNegative (sub_neg.mpr ht)).le) atT
  have positiveSlope := positiveFactor atZero (sub_nonneg.mpr rsNegative.le)
  have ht : g.pq < g.rs := by
    by_contra! ht'
    exact (not_lt_of_ge (mul_nonneg positiveSlope.le (sub_nonneg.mpr ht'))) atT
  have hR : Before g.rw g.rs 0 g.pr :=
    marks.splitR.resolve_left fun h => (not_lt_of_ge rsNegative.le) h.2.1
  have hS : Before g.rs g.sw g.s g.qs :=
    marks.splitS.resolve_left fun h => (not_lt_of_ge (rsNegative.trans_le hs).le) h.1
  exact ⟨ht, rsNegative, hR.1, mul_neg_of_pos_of_neg slopeS (sub_neg.mpr hS.2.2.1)⟩

theorem sideChangeWithoutOrderedCenter (g : Coordinates) (marks : Marked g)
    (hy : 0 < g.r ∧ g.r < g.p) (hz : 0 < g.s ∧ g.s < g.q)
    (pxPositive : 0 < g.px) (leftQ : g.q < g.qx) (heightQ : 0 < g.mQ*(g.qx-g.q)) :
    g.pq < g.rs ∧ g.rs < 0 ∧ g.rw < 0 ∧ g.mS*(g.sw-g.s) < 0 := by
  have hQ : Before g.q g.pq g.qx g.qs :=
    marks.splitQ.resolve_right fun h => (not_lt_of_ge leftQ.le) h.1
  have qSlope := positiveFactor heightQ (sub_nonneg.mpr leftQ.le)
  have sVal : 0 < g.mS*(g.qs-g.s) := by
    rw [← marks.qs]
    exact mul_pos qSlope (sub_pos.mpr hQ.2.1)
  have sSlope := positiveFactor sVal (sub_nonneg.mpr (hz.2.trans hQ.2.1).le)
  exact sideChangeUnderCrossingSigns g marks hy.2 hz.2 hz.1.le
    (add_pos hy.1 (mul_pos sSlope hz.1)) sSlope pxPositive

theorem sideChangeFromUpperSigns (g : Coordinates) (marks : Marked g)
    (hy : g.r < g.p) (hz : g.s < g.q) (hp : 0 < g.p) (hq : 0 < g.q)
    (leftX : 0 < g.px ∧ g.px < g.qx)
    (leftY : 0 < g.mQ*(g.qx-g.q) ∧ g.mQ*(g.qx-g.q) < g.p + g.mP*g.px) :
    g.pq < g.rs ∧ g.rs < 0 ∧ g.rw < 0 ∧ g.mS*(g.sw-g.s) < 0 ∧
      0 < g.r + g.mS*g.s := by
  obtain ⟨hP, hQ, hSpos, hSQ, hQP, hPR⟩ := centerSlopeChain g marks hy hz leftX leftY
  have leftDen : 0 < g.mP-g.mQ := sub_pos.mpr hQP
  have rightDen : 0 < g.mR-g.mS := sub_pos.mpr (hSQ.trans (hQP.trans hPR))
  have tGap : 0 < (g.mP-g.mQ)*(-g.pq) := by
    have intercept := add_pos hp (mul_pos (hSpos.trans hSQ) hq)
    nlinarith [marks.pq]
  have tNeg : g.pq < 0 := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos leftDen.le (neg_nonpos.mpr h))) tGap
  have atT : (g.mR-g.mS)*(g.pq-g.rs) < 0 := by
    have pOverR := mul_pos (sub_pos.mpr hPR) (sub_pos.mpr hP.2.2.2)
    have sOverQ := mul_pos (sub_pos.mpr hSQ) (sub_pos.mpr hQ.2.2.2)
    nlinarith [marks.pq, marks.pr, marks.qs, marks.rs]
  have tBeforeW : g.pq < g.rs := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg rightDen.le (sub_nonneg.mpr h))) atT
  let z := max g.pr g.qs
  have zAboveU : g.pr ≤ z := le_max_left _ _
  have zAboveV : g.qs ≤ z := le_max_right _ _
  have zAboveZero : 0 < z := hP.2.1.trans_le zAboveU
  have atZ : 0 < (g.mR-g.mS)*(z-g.rs) := by
    have rOverP := mul_nonneg (sub_nonneg.mpr hPR.le) (sub_nonneg.mpr zAboveU)
    have pOverQ := mul_pos leftDen (sub_pos.mpr (tNeg.trans zAboveZero))
    have qOverS := mul_nonneg (sub_nonneg.mpr hSQ.le) (sub_nonneg.mpr zAboveV)
    nlinarith [marks.pq, marks.pr, marks.qs, marks.rs]
  have wBeforeZ : g.rs < z := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos rightDen.le (sub_nonpos.mpr h))) atZ
  have wNeg : g.rs < 0 := by
    by_contra! h
    have hR : Before 0 g.pr g.rw g.rs :=
      marks.splitR.resolve_right fun h' => (not_lt_of_ge h) h'.2.2.1
    have uBeforeW := hR.2.2.2
    have wBeforeV : g.rs < g.qs :=
      (lt_max_iff.mp wBeforeZ).resolve_left (not_lt_of_ge uBeforeW.le)
    have hS : Before g.rs g.sw g.s g.qs :=
      marks.splitS.resolve_left fun h' => (not_lt_of_ge wBeforeV.le) h'.2.2.1
    have sAtU := mul_neg_of_pos_of_neg hSpos (sub_neg.mpr (uBeforeW.trans hS.1))
    have pAtU := add_pos hp (mul_pos ((hSpos.trans hSQ).trans hQP) hP.2.1)
    have uBeforeRoot := mul_neg_of_pos_of_neg rightDen (sub_neg.mpr uBeforeW)
    nlinarith [marks.pr, marks.rs]
  have hR : Before g.rw g.rs 0 g.pr :=
    marks.splitR.resolve_left fun h => (not_lt_of_ge wNeg.le) h.2.1
  have wBeforeV : g.rs < g.qs := wNeg.trans (hq.trans hQ.2.1)
  have hS : Before g.rs g.sw g.s g.qs :=
    marks.splitS.resolve_left fun h => (not_lt_of_ge wBeforeV.le) h.2.2.1
  have atZero : 0 < g.r+g.mS*g.s := by
    have difference := mul_pos rightDen (neg_pos.mpr wNeg)
    nlinarith [marks.rs]
  exact ⟨tBeforeW, wNeg, hR.1, mul_neg_of_pos_of_neg hSpos (sub_neg.mpr hS.2.2.1), atZero⟩

theorem upperSignsAndWeakCenterCounterexample :
    ∃ g : Coordinates, Marked g ∧ g.r < g.p ∧ g.s < g.q ∧ 0 < g.p ∧ 0 < g.q ∧
      0 < g.px ∧ g.q < g.qx ∧ 0 < g.mQ * (g.qx-g.q) ∧ 0 < g.rs ∧ 0 < g.rw := by
  let g : Coordinates :=
    { p := 1/5, r := -18/5, q := 1, s := 3/5
      mP := -3, mQ := 1, mR := 13/2, mS := 1/2
      px := 7/20, qx := 6/5, rw := 7/10, sw := 1/2
      pq := 3/10, pr := 2/5, qs := 7/5, rs := 11/20 }
  refine ⟨g, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, Or.inl ?_, Or.inl ?_, Or.inl ?_, Or.inr ?_⟩ <;>
      norm_num [g, Before]
  · norm_num [g]

#print axioms jointBridgeSeparation
#print axioms sideChangeUnderCrossingSigns
#print axioms sideChangeWithoutOrderedCenter
#print axioms sideChangeFromUpperSigns
#print axioms upperSignsAndWeakCenterCounterexample

end RankFourJointBridges
