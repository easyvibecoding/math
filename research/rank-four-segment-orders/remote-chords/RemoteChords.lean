import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourRemoteChords

noncomputable def chord (b e : ℝ) : ℝ := b*(1-e)/(b-e)

theorem chordIdentity {a d b e p q : ℝ} (hne : b ≠ e)
    (height : b*p = e*q) (col : (1-p)*a = (1-q)*d+(1-e)*q) :
    (1-p)*(a-chord b e) = (1-q)*(d-chord b e) := by
  have scale : b*(p-q)/(b-e) = -q := by
    apply (div_eq_iff (sub_ne_zero.mpr hne)).2
    nlinarith only [height]
  have ratio : chord b e * (p-q) = -(1-e)*q := by
    calc
      chord b e * (p-q) = (1-e)*(b*(p-q)/(b-e)) := by unfold chord; ring
      _ = -(1-e)*q := by rw [scale]; ring
  nlinarith only [col, ratio]

theorem anchorDifference {a d r p q : ℝ}
    (relation : (1-p)*(a-r) = (1-q)*(d-r)) :
    (a-d)*(1-p) = (p-q)*(d-r) ∧ (a-d)*(1-q) = (p-q)*(a-r) := by
  constructor <;> nlinarith only [relation]

theorem oppositeSlopes {a d r p q : ℝ} (different : a ≠ d)
    (relation : (1-p)*(a-r) = (1-q)*(d-r)) (opp : (1-p)*(1-q) < 0) :
    (a-r)*(d-r) < 0 := by
  have hp : 1-p ≠ 0 := by
    intro z
    simp [z] at opp
  have hd : d-r ≠ 0 := by
    intro z
    rw [z, mul_zero] at relation
    have ar := (mul_eq_zero.mp relation).resolve_left hp
    exact different (by linarith only [ar, z])
  have factor : (1-p)^2*((a-r)*(d-r)) = ((1-p)*(1-q))*(d-r)^2 := calc
    (1-p)^2*((a-r)*(d-r)) = (1-p)*(d-r)*((1-p)*(a-r)) := by ring
    _ = ((1-p)*(1-q))*(d-r)^2 := by rw [relation]; ring
  have bound : (1-p)^2*((a-r)*(d-r)) < 0 := by
    rw [factor]
    exact mul_neg_of_neg_of_pos opp (sq_pos_of_ne_zero hd)
  exact neg_of_mul_neg_right bound (sq_nonneg _)

theorem chooseBelowChord {l u r ratio : ℝ} (gap : l < u) (left : l < r)
    (ra : 1 < ratio) :
    ∃ a d : ℝ, a < u ∧ l < d ∧ a < d ∧ a-r = ratio*(d-r) := by
  let d := (l + min u r)/2
  let a := r+ratio*(d-r)
  have lm : l < min u r := lt_min gap left
  have ld : l < d := by dsimp [d]; linarith
  have du : d < u := by dsimp [d]; linarith [min_le_left u r]
  have dr : d < r := by dsimp [d]; linarith [min_le_right u r]
  have ad : a < d := by
    dsimp [a]
    nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr ra) (sub_neg.mpr dr)]
  exact ⟨a, d, ad.trans du, ld, ad, by dsimp [a]; ring⟩

theorem mutualExteriorProduct {t : ℝ} (extreme : t < 0 ∨ 1 < t) : t*(1-t) < 0 := by
  rcases extreme with h | h
  · exact mul_neg_of_neg_of_pos h (by linarith)
  · exact mul_neg_of_pos_of_neg (zero_lt_one.trans h) (sub_neg.mpr h)

theorem bothMutualSameUpperSideSigns {a d b e p q : ℝ} (hne : b ≠ e)
    (ab : a < d) (hb : 0 < b) (he : 0 < e)
    (p_ext : p < 0 ∨ 1 < p) (q_ext : q < 0 ∨ 1 < q)
    (height : b*p = e*q) (col : (1-p)*a = (1-q)*d+(1-e)*q) :
    0 < (e-b)*(a-chord b e) ∧ 0 < (e-b)*(d-chord b e) := by
  let r := chord b e
  have diff := anchorDifference (r := r) (chordIdentity hne height col)
  have ed : e*(p-q) = p*(e-b) := by nlinarith only [height]
  have ea : b*(p-q) = q*(e-b) := by nlinarith only [height]
  have fst : (a-d)*(q*(1-q))*b = q^2*((e-b)*(a-r)) := calc
    (a-d)*(q*(1-q))*b = q*b*((a-d)*(1-q)) := by ring
    _ = q*(b*(p-q))*(a-r) := by rw [diff.2]; ring
    _ = q^2*((e-b)*(a-r)) := by rw [ea]; ring
  have snd : (a-d)*(p*(1-p))*e = p^2*((e-b)*(d-r)) := calc
    (a-d)*(p*(1-p))*e = p*e*((a-d)*(1-p)) := by ring
    _ = p*(e*(p-q))*(d-r) := by rw [diff.1]; ring
    _ = p^2*((e-b)*(d-r)) := by rw [ed]; ring
  have hp := mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (mutualExteriorProduct p_ext)) he
  have hq := mul_pos (mul_pos_of_neg_of_neg (sub_neg.mpr ab) (mutualExteriorProduct q_ext)) hb
  rw [fst] at hq
  rw [snd] at hp
  change 0 < (e-b)*(a-r) ∧ 0 < (e-b)*(d-r)
  exact ⟨pos_of_mul_pos_left (by simpa only [mul_comm] using hq) (sq_nonneg q),
         pos_of_mul_pos_left (by simpa only [mul_comm] using hp) (sq_nonneg p)⟩

/-- Both remote heights exceed the third corner. The shared X anchors
cannot be ordered with a < d, a < 1 and d > 0 when both mutual contacts
are extreme. No parallelism or extra non-incidence hypotheses enter. -/
theorem bothDistantFrozenObstruction {a d b e p q : ℝ}
    (ha : a < 1) (hd : 0 < d) (order : a < d) (hb : 1 < b) (he : 1 < e)
    (p_ext : p < 0 ∨ 1 < p) (q_ext : q < 0 ∨ 1 < q)
    (height : b*p = e*q) (col : (1-p)*a = (1-q)*d+(1-e)*q) : False := by
  have bp := zero_lt_one.trans hb
  have ep := zero_lt_one.trans he
  rcases lt_trichotomy b e with lt | eq | gt
  · have sides := bothMutualSameUpperSideSigns lt.ne order bp ep p_ext q_ext height col
    have h : 0 < a-chord b e := pos_of_mul_pos_left (by simpa only [mul_comm] using sides.1) (sub_nonneg.mpr lt.le)
    have ge : 1 < chord b e := by
      unfold chord
      apply (lt_div_iff_of_neg (sub_neg.mpr lt)).2
      nlinarith only [mul_pos ep (sub_pos.mpr hb)]
    linarith only [ha, h, ge]
  · have pp : p = q := by
      have eqp : e*(p-q) = 0 := by rw [eq] at height; nlinarith only [height]
      exact sub_eq_zero.mp ((mul_eq_zero.mp eqp).resolve_left ep.ne')
    have expr : (a-d)*(p*(1-p)) = (1-e)*p^2 := by
      rw [← pp] at col
      calc
        (a-d)*(p*(1-p)) = p*((1-p)*a-(1-p)*d) := by ring
        _ = (1-e)*p^2 := by rw [col]; ring
    have positive := mul_pos_of_neg_of_neg (sub_neg.mpr order) (mutualExteriorProduct p_ext)
    rw [expr] at positive
    exact not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he.le) (sq_nonneg _)) positive
  · have sides := bothMutualSameUpperSideSigns gt.ne' order bp ep p_ext q_ext height col
    have h : d-chord b e < 0 := neg_of_mul_pos_left (by simpa only [mul_comm] using sides.2) (sub_nonpos.mpr gt.le)
    have neg : chord b e < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg bp (sub_neg.mpr he)) (sub_pos.mpr gt)
    linarith only [hd, h, neg]

private abbrev Point := ℝ × ℝ

private def det (u v : Point) : ℝ := u.1*v.2-u.2*v.1

private def diff (u v : Point) : Point := (u.1-v.1, u.2-v.2)

private def slide (p u : Point) (t : ℝ) : Point := (p.1+t*u.1, p.2+t*u.2)

private def side (a b p : Point) : ℝ := det (diff b a) (diff p a)

theorem farLineExpansion (a b u v p : Point) (t : ℝ) :
    side (slide a u t) (slide b v t) p =
      det u v*t^2 + (det (diff v u) (diff p a)-det (diff b a) u)*t + side a b p := by
  unfold side slide det diff
  ring

private theorem quadraticFar {a b c : ℝ} (positive : 0 < a) :
    ∃ T : ℝ, ∀ t > T, 0 < a*t^2+b*t+c := by
  refine ⟨1+(|b|+|c|)/a, fun t ht => ?_⟩
  have t1 : 1 < t := by
    linarith only [ht, div_nonneg (add_nonneg (abs_nonneg b) (abs_nonneg c)) positive.le]
  have tp : 0 < t := zero_lt_one.trans t1
  have bound : |b|+|c| < t*a := by
    apply (div_lt_iff₀ positive).1
    linarith only [ht]
  have quad := mul_lt_mul_of_pos_right bound tp
  have boundc := mul_nonneg (abs_nonneg c) (sub_nonneg.mpr t1.le)
  have boundb := mul_le_mul_of_nonneg_right (neg_abs_le b) tp.le
  nlinarith only [quad, boundc, boundb, neg_abs_le c]

theorem farLineSide (a b u v p : Point) (notParallel : det u v ≠ 0) :
    ∃ T : ℝ, ∀ t > T, 0 < det u v * side (slide a u t) (slide b v t) p := by
  obtain ⟨T, late⟩ := quadraticFar (b := det u v*(det (diff v u) (diff p a)-det (diff b a) u))
    (c := det u v*side a b p) (sq_pos_of_ne_zero notParallel)
  refine ⟨T, fun t ht => ?_⟩
  rw [farLineExpansion]
  convert late t ht using 1
  ring

#print axioms chordIdentity
#print axioms anchorDifference
#print axioms oppositeSlopes
#print axioms chooseBelowChord
#print axioms bothDistantFrozenObstruction
#print axioms farLineExpansion
#print axioms farLineSide

end RankFourRemoteChords
