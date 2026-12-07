import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourChordWindows

def determinant (a d b c : ℝ) : ℝ := a * (1 - c) + b * (c - d)

noncomputable def firstParam (a d b c : ℝ) : ℝ := (1 - c) * (a - d) / determinant a d b c

noncomputable def secondParam (a d b c : ℝ) : ℝ := b * (a - d) / determinant a d b c

theorem chordIntersection (a d b c : ℝ) (h : determinant a d b c ≠ 0) :
    let p := firstParam a d b c
    let q := secondParam a d b c
    a * (1 - p) = d + (c - d) * q ∧ b * p = (1 - c) * q := by
  dsimp [firstParam, secondParam]
  constructor
  · field_simp [h]
    unfold determinant
    ring
  · field_simp [h]
    ring

theorem fixedPointOffsets (a d m n : ℝ) (hm : m ≠ 1) (h : a - (m * d + n) ≠ 0) :
    let r := n / (1 - m)
    (a - d) / (a - (m * d + n)) - 1 = (m - 1) * (d - r) / (a - (m * d + n)) ∧
    m * (a - d) / (a - (m * d + n)) - 1 =
      (m - 1) * (a - r) / (a - (m * d + n)) := by
  dsimp
  have hm' : 1 - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  constructor <;> field_simp [hm', h] <;> ring

theorem strictBounds (L U : Finset ℝ) :
    (∃ x : ℝ, (∀ l ∈ L, l < x) ∧ (∀ u ∈ U, x < u)) ↔
      ∀ l ∈ L, ∀ u ∈ U, l < u := by
  constructor
  · rintro ⟨x, hl, hu⟩ l hL u hU
    exact lt_trans (hl l hL) (hu u hU)
  · intro h
    by_cases hl : L.Nonempty
    · by_cases hu : U.Nonempty
      · have hgap := h _ (Finset.max'_mem L hl) _ (Finset.min'_mem U hu)
        refine ⟨(L.max' hl + U.min' hu) / 2, ?_, ?_⟩
        · intro l hL
          linarith [Finset.le_max' L l hL]
        · intro u hU
          linarith [Finset.min'_le U u hU]
      · refine ⟨L.max' hl + 1, ?_, ?_⟩
        · intro l hL
          linarith [Finset.le_max' L l hL]
        · exact fun u hU => False.elim (hu ⟨u, hU⟩)
    · by_cases hu : U.Nonempty
      · refine ⟨U.min' hu - 1, ?_, ?_⟩
        · exact fun l hL => False.elim (hl ⟨l, hL⟩)
        · intro u hU
          linarith [Finset.min'_le U u hU]
      · exact ⟨0, fun l hL => False.elim (hl ⟨l, hL⟩), fun u hU => False.elim (hu ⟨u, hU⟩)⟩

theorem strictCut (L U : ℝ → Prop) :
    (∃ a b : ℝ, L a ∧ U b ∧ a < b) ↔
      ∃ s a b : ℝ, L a ∧ U b ∧ a < s ∧ s < b := by
  constructor
  · rintro ⟨a, b, ha, hb, h⟩
    exact ⟨(a+b)/2, a, b, ha, hb, by linarith, by linarith⟩
  · rintro ⟨s, a, b, ha, hb, has, hsb⟩
    exact ⟨a, b, ha, hb, lt_trans has hsb⟩

theorem middlePositionsInside (a d b c : ℝ)
    (ha : 0 < a ∧ a < 1) (hd : 0 < d ∧ d < 1)
    (hb : 0 < b ∧ b < 1) (hc : 0 < c ∧ c < 1) :
    let k := determinant a d b c
    let p := firstParam a d b c
    let q := secondParam a d b c
    (d < a → 0 < p ∧ p < 1 ∧ 0 < q ∧ q < 1) ∧
    (a < d → 0 < k → p < 0 ∧ q < 0) ∧
    (a < d → k < 0 → 1 < p ∧ 1 < q) := by
  dsimp [firstParam, secondParam]
  have hpc : 0 < 1-c := by linarith [hc.2]
  have hpb : 0 < 1-b := by linarith [hb.2]
  have hrem (x : ℝ) (hx : 0 < x ∧ x < 1) :
      0 < x * (1-b) * (1-c) + (1-x) * b * c :=
    add_pos (mul_pos (mul_pos hx.1 hpb) hpc)
      (mul_pos (mul_pos (by linarith [hx.2]) hb.1) hc.1)
  have hp : (1-c)*(a-d) < determinant a d b c := by
    have he : determinant a d b c - (1-c)*(a-d) =
        d * (1-b) * (1-c) + (1-d) * b * c := by unfold determinant; ring
    linarith [hrem d hd]
  have hq : b*(a-d) < determinant a d b c := by
    have he : determinant a d b c - b*(a-d) =
        a * (1-b) * (1-c) + (1-a) * b * c := by unfold determinant; ring
    linarith [hrem a ha]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hpd := mul_pos hpc (sub_pos.mpr h)
    have hqd := mul_pos hb.1 (sub_pos.mpr h)
    have hk := lt_trans hpd hp
    refine ⟨div_pos hpd hk, (div_lt_iff₀ hk).2 ?_, div_pos hqd hk, (div_lt_iff₀ hk).2 ?_⟩
    · simpa using hp
    · simpa using hq
  · intro h hk
    exact ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hpc (sub_neg.mpr h)) hk,
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hb.1 (sub_neg.mpr h)) hk⟩
  · intro _ hk
    refine ⟨(lt_div_iff_of_neg hk).2 ?_, (lt_div_iff_of_neg hk).2 ?_⟩
    · simpa using hp
    · simpa using hq

theorem sameFirstEndpointsForcePositivePort {b c p q : ℝ}
    (hc : c < 1) (hp : 0 < p) (hq : 0 < q) (h : b * p = (1 - c) * q) : 0 < b := by
  by_contra! hb
  have h₁ := mul_nonpos_of_nonpos_of_nonneg hb hp.le
  have h₂ := mul_pos (sub_pos.mpr hc) hq
  linarith

theorem frozenYObstruction {bL bR cL cR pL qL pR qR : ℝ}
    (hcL : cL < 1) (hcR : cR < 1)
    (hpL : 0 < pL) (hqL : 0 < qL) (hpR : 0 < pR) (hqR : 0 < qR)
    (left : bL*pL = (1-cL)*qL) (right : bR*pR = (1-cR)*qR) :
    (7/9 : ℝ) - (7/9 : ℝ)*bL < (61/70 : ℝ) + (9/70 : ℝ)*bR := by
  have hL := sameFirstEndpointsForcePositivePort hcL hpL hqL left
  have hR := sameFirstEndpointsForcePositivePort hcR hpR hqR right
  linarith

#print axioms chordIntersection
#print axioms fixedPointOffsets
#print axioms strictBounds
#print axioms strictCut
#print axioms middlePositionsInside
#print axioms frozenYObstruction

end RankFourChordWindows
