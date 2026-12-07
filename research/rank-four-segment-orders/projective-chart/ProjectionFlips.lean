import Mathlib.Tactic

namespace RankFourProjection

theorem sameProjectionAtPerpendicular {a b u v p q s t : ℝ}
    (h : a*u+b*v=0) :
    a*(p+s*u)+b*(q+s*v) = a*(p+t*u)+b*(q+t*v) := by
  calc
    a*(p+s*u)+b*(q+s*v) = a*p+b*q+s*(a*u+b*v) := by ring
    _ = a*p+b*q+t*(a*u+b*v) := by rw [h]; ring
    _ = a*(p+t*u)+b*(q+t*v) := by ring

theorem strictBetweenProjectionEvents (u₀ u₁ v₀ v₁ t : ℝ)
    (h₀ : u₀ ≤ v₀) (h₁ : u₁ ≤ v₁)
    (hs : u₀ < v₀ ∨ u₁ < v₁) (ht₀ : 0 < t) (ht₁ : t < 1) :
    (1-t)*u₀+t*u₁ < (1-t)*v₀+t*v₁ := by
  rcases hs with hs | hs
  · have h := mul_pos (sub_pos.mpr ht₁) (sub_pos.mpr hs)
    have w := mul_nonneg ht₀.le (sub_nonneg.mpr h₁)
    nlinarith only [h, w]
  · have h := mul_nonneg (sub_pos.mpr ht₁).le (sub_nonneg.mpr h₀)
    have w := mul_pos ht₀ (sub_pos.mpr hs)
    nlinarith only [h, w]

theorem crossingWeightedMean {mi mj mk bi bj bk : ℝ}
    (hij : mi ≠ mj) (hjk : mj ≠ mk) (hik : mi ≠ mk) :
    (mk-mi)*((bk-bi)/(mi-mk)) =
      (mj-mi)*((bj-bi)/(mi-mj)) + (mk-mj)*((bk-bj)/(mj-mk)) := by
  have e₁ : (mj-mi)*((bj-bi)/(mi-mj)) = bi-bj := by
    have h : mi-mj ≠ 0 := sub_ne_zero.mpr hij
    field_simp
    ring
  have e₂ : (mk-mj)*((bk-bj)/(mj-mk)) = bj-bk := by
    have h : mj-mk ≠ 0 := sub_ne_zero.mpr hjk
    field_simp
    ring
  have e₃ : (mk-mi)*((bk-bi)/(mi-mk)) = bi-bk := by
    have h : mi-mk ≠ 0 := sub_ne_zero.mpr hik
    field_simp
    ring
  rw [e₁, e₂, e₃]
  ring

theorem noDirectedComparisonCycle (x y z : ℝ)
    (h₁ : x < y) (h₂ : y < z) (h₃ : z < x) : False :=
  (not_lt_of_ge (h₁.trans h₂).le) h₃

theorem strictEliminationPair {a b r s x : ℝ}
    (ha : 0 < a) (hb : b < 0) (hr : 0 < a*x+r) (hs : 0 < b*x+s) :
    0 < a*s-b*r := by
  have hp := mul_pos ha hs
  have hn := mul_pos (neg_pos.mpr hb) hr
  nlinarith only [hp, hn]

theorem sixLabelSliceObstruction (u₀ u₁ u₂ u₃ u₄ u₅ v₀ v₁ v₂ v₃ v₄ v₅ : ℝ)
    (hu₁ : u₀ < u₃) (hu₂ : u₂ < u₅) (hu₃ : u₄ < u₁)
    (hv₁ : v₅ < v₀) (hv₂ : v₁ < v₂) (hv₃ : v₃ < v₄)
    (hs₁ : v₀-u₀ < v₁-u₁) (hs₂ : v₂-u₂ < v₃-u₃) (hs₃ : v₄-u₄ < v₅-u₅) :
    False := by
  linarith only [hu₁, hu₂, hu₃, hv₁, hv₂, hv₃, hs₁, hs₂, hs₃]

theorem prismProductSign {E B C X Z q A : ℝ}
    (hC : 0 < C) (hX : X < 0) (hZ : 0 < Z) (hq : q < 0) (hA : 0 < A)
    (atQ : A = -E*q+C*X) (atZ : A = -E*Z+B*X) : B < 0 := by
  have hE : 0 < E := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr h) hq.le
    have h₂ := mul_neg_of_pos_of_neg hC hX
    linarith only [atQ, hA, h₁, h₂]
  by_contra! h
  have h₁ := mul_neg_of_neg_of_pos (neg_neg_of_pos hE) hZ
  have h₂ := mul_nonpos_of_nonneg_of_nonpos h hX.le
  linarith only [atZ, hA, h₁, h₂]

theorem prismGapNecessary {a b c d e : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e)
    (h : c*(b+c)*(a+b+c+d) - (a*d-c*(b+c+d))*(d+e) < 0) :
    c < d+e := by
  by_contra! hw
  have h₁ := mul_nonneg (sub_nonneg.mpr hw) (by positivity : 0 ≤ c+(d+e))
  have h₂ := mul_pos he (add_pos hd he)
  have h₃ := mul_pos hc hb
  have hdiff : 0 < c*(b+c)-d*(d+e) := by nlinarith only [h₁,h₂,h₃]
  have hA := mul_pos ha hdiff
  have hB : 0 < c*(b+c+d)*(b+c+d+e) := by positivity
  nlinarith only [hA,hB,h]

theorem crossingAbscissaDifference {t B mi mj bi bj : ℝ}
    (hi : t ≠ mi) (hj : t ≠ mj) :
    ((bi-B)/(t-mi) - (bj-B)/(t-mj))*((t-mi)*(t-mj)) =
      (bi-bj)*t + (mj-mi)*B + bj*mi - bi*mj := by
  field_simp [sub_ne_zero.mpr hi, sub_ne_zero.mpr hj]
  ring

#print axioms sameProjectionAtPerpendicular
#print axioms strictBetweenProjectionEvents
#print axioms crossingWeightedMean
#print axioms noDirectedComparisonCycle
#print axioms strictEliminationPair
#print axioms sixLabelSliceObstruction
#print axioms prismProductSign
#print axioms prismGapNecessary
#print axioms crossingAbscissaDifference

end RankFourProjection
