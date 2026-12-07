import Mathlib.Tactic

namespace RankFourTransversalOrders

noncomputable def sideParameter (a b : ℝ) : ℝ :=
  a / (a - b)

theorem exteriorComparison {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (sideParameter a b < 0 ↔ a < b) ∧ (1 < sideParameter a b ↔ b < a) := by
  unfold sideParameter
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg := div_neg_of_pos_of_neg ha (sub_neg.mpr hlt)
    have hout : ¬ 1 < a / (a - b) := by linarith
    simp [hlt, hneg, hout, not_lt_of_gt hlt]
  · have hpos := div_pos ha (sub_pos.mpr hgt)
    have hout : 1 < a / (a - b) := (lt_div_iff₀ (sub_pos.mpr hgt)).mpr (by linarith)
    simp [hgt, hout, not_lt_of_gt hgt, not_lt_of_gt hpos]

theorem noUniformExteriorRays {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ¬ ((sideParameter a b < 0 ∧ sideParameter b c < 0 ∧ sideParameter c a < 0) ∨
       (1 < sideParameter a b ∧ 1 < sideParameter b c ∧ 1 < sideParameter c a)) := by
  rcases exteriorComparison ha hb hab with ⟨ab₀, ab₁⟩
  rcases exteriorComparison hb hc hbc with ⟨bc₀, bc₁⟩
  rcases exteriorComparison hc ha hca with ⟨ca₀, ca₁⟩
  rw [ab₀, ab₁, bc₀, bc₁, ca₀, ca₁]
  rintro (⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩) <;> linarith

noncomputable def transverseCoordinate (a b x y : ℝ) : ℝ :=
  (b*x - a*y) / (b-a)

noncomputable def middleWeight (a b c : ℝ) : ℝ :=
  c * (b-a) / (b * (c-a))

/-- For each affine coordinate, the crossing on the extreme-value side is
    a strict convex combination of the crossings on the other two sides. -/
theorem middleInterpolation (a b c x y z : ℝ) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    0 < middleWeight a b c ∧ middleWeight a b c < 1 ∧
      transverseCoordinate a c x z =
        middleWeight a b c * transverseCoordinate a b x y +
          (1-middleWeight a b c) * transverseCoordinate b c y z := by
  have hb := lt_trans ha hab
  have hc := lt_trans hb hbc
  have hac := lt_trans hab hbc
  have hden : 0 < b*(c-a) := mul_pos hb (sub_pos.mpr hac)
  refine ⟨div_pos (mul_pos hc (sub_pos.mpr hab)) hden, ?_, ?_⟩
  · unfold middleWeight
    apply (div_lt_iff₀ hden).2
    nlinarith [mul_pos ha (sub_pos.mpr hbc)]
  · unfold transverseCoordinate middleWeight
    field_simp [ne_of_gt hb, ne_of_gt (sub_pos.mpr hab), ne_of_gt (sub_pos.mpr hac),
      ne_of_gt (sub_pos.mpr hbc)]
    ring

theorem parallelCornerSide {g G : ℝ} (hg : 0 < g) (hG : 0 < G) (hne : g ≠ G) :
    (sideParameter g G < 0 ↔ g < G) ∧
    (1 < sideParameter g G ↔ G < g) :=
  exteriorComparison hg hG hne

theorem parallelCornerConcurrency {g₀ g₁ G₀ G₁ : ℝ} (hg₀ : 0 < g₀) (hg₁ : 0 < g₁)
    (h₀ : g₀ ≠ G₀) (h₁ : g₁ ≠ G₁) :
    sideParameter g₀ G₀ = sideParameter g₁ G₁ ↔ G₀/g₀ = G₁/g₁ := by
  unfold sideParameter
  rw [div_eq_div_iff (sub_ne_zero.mpr h₀) (sub_ne_zero.mpr h₁),
    div_eq_div_iff (ne_of_gt hg₀) (ne_of_gt hg₁)]
  constructor <;> intro equalities <;> linarith only [equalities]

theorem incompatibleExteriorBounds (b c d u v slope : ℝ)
    (hb : 0 < b) (hcb : c < b) (hbd : b < d) (hv : 0 < v) (hvu : v < u) :
    ¬ (0 < (c-b)*(-b-slope*u) ∧ 0 < (d-b)*(-b-slope*v)) := by
  rintro ⟨first, second⟩
  have h₁ : -b-slope*u < 0 := by
    rcases (mul_pos_iff.mp first) with pos | neg
    · linarith [pos.1]
    · exact neg.2
  have h₂ : 0 < -b-slope*v := by
    rcases (mul_pos_iff.mp second) with pos | neg
    · exact pos.2
    · linarith [neg.1]
  have h₃ : slope < 0 := by
    by_contra! hn
    linarith [mul_nonneg hn hv.le]
  nlinarith [mul_pos (neg_pos.mpr h₃) (sub_pos.mpr hvu)]

theorem spareRowsOrderContradiction (b c d x y yc yd : ℝ)
    (hdb : c < d) (hxy : x < y) (hyc : yc = (c-b)/x) (hyd : yd = (d-b)/y)
    (hx : 0 < x) (hneg : yc < 0) (hfar : yd < yc) : False := by
  have hy := lt_trans hx hxy
  have h₁ : yc*x = c-b := (eq_div_iff (ne_of_gt hx)).mp hyc
  have h₂ : yd*y = d-b := (eq_div_iff (ne_of_gt hy)).mp hyd
  have h₃ := mul_pos (neg_pos.mpr hneg) (sub_pos.mpr hxy)
  have h₄ := mul_pos (sub_pos.mpr hfar) hy
  nlinarith

theorem differentSignsForceStraddling (t s a b : ℝ) (ht : t < 0) (hs : 0 < s)
    (ha : a ≠ 0) (heq : t*a = s*b) : a*b < 0 := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · have hp : 0 < s*b := heq ▸ mul_pos_of_neg_of_neg ht ha_neg
    have hb : 0 < b := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hs.le hn)) hp
    exact mul_neg_of_neg_of_pos ha_neg hb
  · have hp : s*b < 0 := heq ▸ mul_neg_of_neg_of_pos ht ha_pos
    have hb : b < 0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hs.le hn)) hp
    exact mul_neg_of_pos_of_neg ha_pos hb

theorem disjointIntervalsDoNotBothStraddle (a b c d : ℝ) (hab : a*b < 0) (hcd : c*d < 0) :
    ¬ (max a b < min c d ∨ max c d < min a b) := by
  have hw : ∀ x y : ℝ, x*y < 0 → min x y < 0 ∧ 0 < max x y := by
    intro x y h
    rcases (mul_neg_iff.mp h) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact ⟨lt_of_le_of_lt (min_le_right _ _) hy, lt_of_lt_of_le hx (le_max_left _ _)⟩
    · exact ⟨lt_of_le_of_lt (min_le_left _ _) hx, lt_of_lt_of_le hy (le_max_right _ _)⟩
  obtain ⟨hin₁, hout₁⟩ := hw a b hab
  obtain ⟨hin₂, hout₂⟩ := hw c d hcd
  rintro (h | h) <;> linarith

theorem orderedRaysMeetAboveCut (a b s t : ℝ) (hab : a < b) (hts : t < s) :
    let h := (b-a)/(s-t)
    0 < h ∧ a+s*h = b+t*h := by
  dsimp
  refine ⟨div_pos (sub_pos.mpr hab) (sub_pos.mpr hts), ?_⟩
  field_simp [ne_of_gt (sub_pos.mpr hts)]
  ring

theorem cannotIncreaseAroundFourCorners (a b c d : ℝ) :
    ¬ (0 < a-b ∧ 0 < b-c ∧ 0 < c-d ∧ 0 < d-a) := by
  rintro ⟨ha, hb, hc, hd⟩
  linarith

theorem atLeastTwoCommonMarks {V : Type} [DecidableEq V] (u v : Finset V)
    (hu : u.card = 3) (hv : v.card = 3) (hr : (u ∪ v).card ≤ 4) :
    2 ≤ (u ∩ v).card := by
  have h := Finset.card_union_add_card_inter u v
  omega

theorem degreeTwoForcesIdentification {E : Type} [DecidableEq E] (owner : Finset E)
    (p u v : E) (hp : p ∈ owner) (hu : u ∈ owner) (hv : v ∈ owner)
    (hpu : p ≠ u) (hpv : p ≠ v) (hd : owner.card ≤ 2) : u = v := by
  by_contra huv
  have hsub : ({p, u, v} : Finset E) ⊆ owner := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hp
    · exact hu
    · exact hv
  have hcount : ({p, u, v} : Finset E).card = 3 := by
    simp [hpu, hpv, huv]
  have hle := Finset.card_le_card hsub
  omega

end RankFourTransversalOrders
