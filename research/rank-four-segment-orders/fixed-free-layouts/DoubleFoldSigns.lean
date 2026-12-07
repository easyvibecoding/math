import Mathlib.Tactic

namespace RankFourDoubleFold

theorem extrapolateNonpositive (k b x y c : ℝ)
    (xy : x < y) (yc : y < c) (first : 0 ≤ k*x+b) (second : k*y+b ≤ 0) :
    k*c+b ≤ 0 := by
  have hk : k ≤ 0 := by
    by_contra! pos
    nlinarith [mul_pos pos (sub_pos.mpr xy)]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr yc.le)]

theorem zeroAtBothCuts (k b x y c : ℝ)
    (xy : x < y) (yc : y < c) (first : 0 ≤ k*x+b) (second : k*y+b ≤ 0)
    (far : k*c+b = 0) : k = 0 ∧ b = 0 := by
  have hk : k ≤ 0 := by
    by_contra! pos
    nlinarith [mul_pos pos (sub_pos.mpr xy)]
  rcases lt_or_eq_of_le hk with hneg | hzero
  · nlinarith [mul_neg_of_neg_of_pos hneg (sub_pos.mpr yc)]
  · subst k
    simp_all

theorem oppositeSwitchesForceZero (k b m a x y c : ℝ)
    (xy : x < y) (yc : y < c) (sameFar : k*c+b = m*c+a)
    (kFirst : 0 ≤ k*x+b) (kSecond : k*y+b ≤ 0)
    (mFirst : m*x+a ≤ 0) (mSecond : 0 ≤ m*y+a) :
    k = 0 ∧ b = 0 ∧ m = 0 ∧ a = 0 := by
  have far₁ := extrapolateNonpositive k b x y c xy yc kFirst kSecond
  have negFirst : 0 ≤ (-m)*x+(-a) := by linarith
  have negSecond : (-m)*y+(-a) ≤ 0 := by linarith
  have far₂ := extrapolateNonpositive (-m) (-a) x y c xy yc negFirst negSecond
  have eq₁ : k*c+b = 0 := by linarith
  have eq₂ : (-m)*c+(-a) = 0 := by linarith
  obtain ⟨hk,hb⟩ := zeroAtBothCuts k b x y c xy yc kFirst kSecond eq₁
  obtain ⟨hm,ha⟩ := zeroAtBothCuts (-m) (-a) x y c xy yc negFirst negSecond eq₂
  exact ⟨hk,hb,by linarith,by linarith⟩

theorem farEdgeKeepsInterceptSign (xu yu xv yv : ℝ)
    (atU : ((xu-xv)/xv)*((yu-yv)/yv) > 0)
    (atV : ((xv-xu)/xu)*((yv-yu)/yu) > 0) :
    (0 < xu*yu ↔ 0 < xv*yv) := by
  rw [div_mul_div_comm] at atU atV
  have product : (xv-xu)*(yv-yu) = (xu-xv)*(yu-yv) := by ring
  rw [product] at atV
  rcases div_pos_iff.mp atU with ⟨hu,hv⟩ | ⟨hu,hv⟩ <;>
    rcases div_pos_iff.mp atV with ⟨ku,kv⟩ | ⟨ku,kv⟩
  · simp [hv,kv]
  · exact False.elim (lt_asymm hu ku)
  · exact False.elim (lt_asymm hu ku)
  · simp [not_lt_of_ge hv.le,not_lt_of_ge kv.le]

theorem farEdgeSignForAgreeingOrders (xu yu xv yv : ℝ)
    (sameX : xu < xv) (sameY : yu < yv)
    (edge : ((xu-xv)/xv)*((yu-yv)/yv) > 0) :
    0 < xv*yv := by
  rw [div_mul_div_comm] at edge
  have sign := mul_pos_of_neg_of_neg (sub_neg.mpr sameX) (sub_neg.mpr sameY)
  rcases div_pos_iff.mp edge with ⟨h,k⟩ | ⟨h,k⟩ <;> linarith

theorem farEdgeSignForOppositeOrders (xu yu xv yv : ℝ)
    (sameX : xu < xv) (oppositeY : yv < yu)
    (edge : ((xu-xv)/xv)*((yu-yv)/yv) > 0) :
    xv*yv < 0 := by
  rw [div_mul_div_comm] at edge
  have sign := mul_neg_of_neg_of_pos (sub_neg.mpr sameX) (sub_pos.mpr oppositeY)
  rcases div_pos_iff.mp edge with ⟨h,k⟩ | ⟨h,k⟩ <;> linarith

theorem sameSignAlongFarPath {V : Type*} (edge : V → V → Prop) (x y : V → ℝ)
    (outside : ∀ u v, edge u v →
      ((x u-x v)/x v)*((y u-y v)/y v) > 0 ∧
      ((x v-x u)/x u)*((y v-y u)/y u) > 0)
    {u v : V} (path : Relation.ReflTransGen edge u v) :
    (0 < x u*y u ↔ 0 < x v*y v) := by
  induction path with
  | refl => rfl
  | tail _ e ih =>
    obtain ⟨first,second⟩ := outside _ _ e
    exact ih.trans (farEdgeKeepsInterceptSign _ _ _ _ first second)

theorem incompatibleDiagonalSigns {V : Type*} (edge : V → V → Prop) (x y : V → ℝ)
    (outside : ∀ u v, edge u v →
      ((x u-x v)/x v)*((y u-y v)/y v) > 0 ∧
      ((x v-x u)/x u)*((y v-y u)/y u) > 0)
    {A B C D : V} (ac : edge A C) (db : edge D B)
    (path : Relation.ReflTransGen edge C B)
    (xAC : x A < x C) (yAC : y A < y C) (xDB : x D < x B) (yBD : y B < y D) :
    False := by
  have positive := farEdgeSignForAgreeingOrders _ _ _ _ xAC yAC (outside A C ac).1
  have negative := farEdgeSignForOppositeOrders _ _ _ _ xDB yBD (outside D B db).1
  exact lt_asymm ((sameSignAlongFarPath edge x y outside path).mp positive) negative

end RankFourDoubleFold
