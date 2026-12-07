import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

namespace RankFourCenterMotion

abbrev Point := ℝ × ℝ

def area (a b c : Point) : ℝ :=
  (b.1-a.1)*(c.2-a.2) - (b.2-a.2)*(c.1-a.1)

def along (a b : Point) (t : ℝ) : Point :=
  (a.1+t*(b.1-a.1), a.2+t*(b.2-a.2))

def inHull (a b p : Point) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ along a b t = p

private theorem paramOfAreaZero {a b c : Point} (hab : a ≠ b) (hc : area a b c = 0) :
    ∃ t : ℝ, c = along a b t := by
  unfold area at hc
  by_cases hx : b.1 = a.1
  · have hy : b.2 ≠ a.2 := by
      intro hy'
      exact hab (Prod.ext hx.symm hy'.symm)
    have hcross : (b.2-a.2)*(c.1-a.1) = 0 := by
      simpa [hx] using hc
    have hcx : c.1 = a.1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_left (sub_ne_zero.mpr hy))
    refine ⟨(c.2-a.2)/(b.2-a.2), Prod.ext ?_ ?_⟩
    · simpa [along, hx] using hcx
    · change c.2 = a.2+(c.2-a.2)/(b.2-a.2)*(b.2-a.2)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
      ring
  · refine ⟨(c.1-a.1)/(b.1-a.1), Prod.ext ?_ ?_⟩
    · change c.1 = a.1+(c.1-a.1)/(b.1-a.1)*(b.1-a.1)
      rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
      ring
    · change c.2 = a.2+(c.1-a.1)/(b.1-a.1)*(b.2-a.2)
      field_simp [sub_ne_zero.mpr hx]
      nlinarith only [hc]

/-- Each pair of contacts spans a segment which excludes the third contact. -/
theorem triangleContactAreaNonzero {a b c : Point} (hab : a ≠ b)
    (hc : ¬ inHull a b c) (hb : ¬ inHull a c b) (ha : ¬ inHull b c a) :
    area a b c ≠ 0 := by
  intro h
  obtain ⟨t, rfl⟩ := paramOfAreaZero hab h
  by_cases h0 : 0 ≤ t
  · by_cases h1 : t ≤ 1
    · exact hc ⟨t, h0, h1, rfl⟩
    · have ht : 1 < t := lt_of_not_ge h1
      have hpos : 0 < t := zero_lt_one.trans ht
      refine hb ⟨1/t, (div_pos zero_lt_one hpos).le, (div_le_one hpos).2 ht.le, ?_⟩
      apply Prod.ext <;> simp only [along] <;> field_simp
  · have ht : t < 0 := lt_of_not_ge h0
    have hpos : 0 < 1-t := by linarith
    have h1 : 1 ≤ 1-t := by linarith
    refine ha ⟨1/(1-t), (div_pos zero_lt_one hpos).le, (div_le_one hpos).2 h1, ?_⟩
    apply Prod.ext <;> simp only [along] <;> field_simp <;> ring

/-- A line through one vertex and the off-line vertex of a contact triangle
cannot have another point on the opposite support. -/
theorem additionalPointOffLine {a b qz sz qs qx : Point}
    (hab : a ≠ b) (hq : qz ≠ qx)
    (hzq : area a b qz = 0) (hzs : area a b sz = 0)
    (hQ : area qz qx qs = 0) (triangle : area qz sz qs ≠ 0) :
    area a b qx ≠ 0 := by
  intro hzx
  obtain ⟨p, hp⟩ := paramOfAreaZero hab hzq
  obtain ⟨s, hs⟩ := paramOfAreaZero hab hzs
  obtain ⟨x, hx⟩ := paramOfAreaZero hab hzx
  obtain ⟨u, hu⟩ := paramOfAreaZero hq hQ
  apply triangle
  rw [hu, hp, hs, hx]
  unfold area along
  ring

theorem noSignCrossing (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 1))
    (hn : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0)
    (h0 : 0 < f 0) (h1 : f 1 < 0) : False := by
  have hmem : (0 : ℝ) ∈ Set.Icc (f 1) (f 0) := ⟨h1.le, h0.le⟩
  obtain ⟨t, ht, hz⟩ := (intermediate_value_Icc' zero_le_one hf) hmem
  exact hn t ht hz

/-- The sign of the product of oriented areas is invariant along an admitted
deformation, provided neither of its off-line contacts can hit the line. -/
theorem noOppositeSideProductPath (a b c d : ℝ → Point)
    (ha : ContinuousOn a (Set.Icc 0 1)) (hb : ContinuousOn b (Set.Icc 0 1))
    (hc : ContinuousOn c (Set.Icc 0 1)) (hd : ContinuousOn d (Set.Icc 0 1))
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, area (a t) (b t) (c t) ≠ 0)
    (hD : ∀ t ∈ Set.Icc (0 : ℝ) 1, area (a t) (b t) (d t) ≠ 0)
    (hp : 0 < area (a 0) (b 0) (c 0) * area (a 0) (b 0) (d 0))
    (hn : area (a 1) (b 1) (c 1) * area (a 1) (b 1) (d 1) < 0) : False := by
  apply noSignCrossing (fun t => area (a t) (b t) (c t) * area (a t) (b t) (d t))
    _ _ hp hn
  · unfold area
    fun_prop
  · intro t ht
    exact mul_ne_zero (hC t ht) (hD t ht)

theorem archivedSideProductsOpposite :
    area (1/20,0) (4/5,0) (5/8,3/8) * area (1/20,0) (4/5,0) (1889/3280,16905/656) =
      456435/83968 ∧
    area (1/20,0) (4/5,0) (2/5,-3/20) * area (1/20,0) (4/5,0) (1831/3620,11715/362) =
      -63261/23168 := by
  norm_num [area]

/-- On the initial fixed A, B, P, Q supports, horizontal X cannot keep its
four-contact order, including if the axis orientation has reversed. -/
theorem noHorizontalXWithFixedNeighbors {h : ℝ}
    (order :
      ( (2*h+39)/162 < (h-1/5)/2 ∧ (h-1/5)/2 < h+1/4 ∧ h+1/4 < (163-3*h)/243 ) ∨
      ( (163-3*h)/243 < h+1/4 ∧ h+1/4 < (h-1/5)/2 ∧ (h-1/5)/2 < (2*h+39)/162 )) :
    False := by
  rcases order with hForward | hReverse
  · linarith [hForward.1, hForward.2.2]
  · linarith [hReverse.1, hReverse.2.1]

private noncomputable def heightOnX (t x : ℝ) : ℝ :=
  1-3*t/10+(-1+21*t/20)*x

theorem centreHeightGap (t : ℝ) :
    heightOnX t (4/15) - heightOnX t (5/8) = (43/120)*(1-21*t/20) := by
  unfold heightOnX
  ring

theorem boundarySigns :
    (0 : ℝ) < heightOnX 0 (4/15) - heightOnX 0 (5/8) ∧
    heightOnX (20/21) (4/15) = heightOnX (20/21) (5/8) ∧
    heightOnX 1 (4/15) - heightOnX 1 (5/8) < 0 := by
  norm_num [heightOnX]

#print axioms triangleContactAreaNonzero
#print axioms additionalPointOffLine
#print axioms noOppositeSideProductPath
#print axioms archivedSideProductsOpposite
#print axioms noHorizontalXWithFixedNeighbors
#print axioms centreHeightGap
#print axioms boundarySigns

end RankFourCenterMotion
