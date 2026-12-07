import Mathlib.Tactic

namespace RankFourTriangleInterface

theorem menelausProduct (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (-a/b)*(-b/c)*(-c/a) = -1 := by
  field_simp
  ring

theorem ratioScalingProduct (a b c u v w : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (b/a*u)*(c/b*v)*(a/c*w) = u*v*w := by
  field_simp
  ring

theorem mappedBeforeInteriorCut (r q : ℝ) (hq : 0 < q) (hq₁ : q < 1) (hr : r ≠ -1) :
    r/(1+r) < q ↔ -1 < r ∧ r < q/(1-q) := by
  have hden : 0 < 1-q := sub_pos.mpr hq₁
  by_cases pos : 0 < 1+r
  · rw [div_lt_iff₀ pos, lt_div_iff₀ hden]
    constructor <;> intro h
    · exact ⟨by linarith, by linarith⟩
    · linarith [h.2]
  · have neg : 1+r < 0 := by
      have nonzero : 1+r ≠ 0 := by intro h; apply hr; linarith
      exact lt_of_le_of_ne (le_of_not_gt pos) nonzero
    rw [div_lt_iff_of_neg neg]
    constructor
    · intro h
      have extra := mul_neg_of_pos_of_neg hden neg
      exfalso
      nlinarith
    · intro h
      linarith [h.1]

theorem sameExteriorImpossible
    (p p₁ p₂ q q₁ q₂ : ℝ)
    (hp : 0 < p) (hp₁ : 0 < p₁) (hp₂ : 0 < p₂)
    (less₀ : p < q) (less₁ : p₁ < q₁) (less₂ : p₂ < q₂)
    (normP : p*p₁*p₂ = 1) (normQ : q*q₁*q₂ = 1) : False := by
  have product₁ : p*p₁ < q*q₁ := mul_lt_mul less₀ less₁.le hp₁ (hp.trans less₀).le
  have product₂ : p*p₁*p₂ < q*q₁*q₂ :=
    mul_lt_mul product₁ less₂.le hp₂ (mul_pos (hp.trans less₀) (hp₁.trans less₁)).le
  rw [normP,normQ] at product₂
  exact (lt_irrefl _ product₂)

theorem exteriorIntersection (a b t : ℝ) (ha : a ≠ 0)
    (h : (1-t)*a + t*b = 0) :
    (t < 0 ∨ 1 < t) ↔ 0 < a*b := by
  have hab : a-b ≠ 0 := by
    intro he
    have h' : a = t*(a-b) := by nlinarith
    apply ha
    rw [he, mul_zero] at h'
    exact h'
  have h₁ : a = t*(a-b) := by nlinarith
  have h₂ : b = (t-1)*(a-b) := by nlinarith
  have hprod : a*b = (a-b)^2*(t*(t-1)) := by
    calc
      a*b = (t*(a-b))*((t-1)*(a-b)) := congrArg₂ (· * ·) h₁ h₂
      _ = _ := by ring
  rw [hprod, mul_pos_iff_of_pos_left (sq_pos_of_ne_zero hab), mul_pos_iff]
  constructor
  · rintro (hleft | hright)
    · exact Or.inr ⟨hleft, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩
  · rintro (⟨_, hright⟩ | ⟨hleft, _⟩)
    · exact Or.inr (by linarith)
    · exact Or.inl hleft

theorem terminalRay (a b t : ℝ) (hb : 0 < b)
    (h : (1-t)*a + t*b = 0) : 1 < t ↔ b < a := by
  have hl : b = (t-1)*(a-b) := by nlinarith
  rw [hl, mul_pos_iff] at hb
  rcases hb with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> intro _ <;> linarith

theorem exteriorOfThird (a b c : ℝ) (hab : 0 < a*b) (hbc : 0 < b*c) :
    0 < c*a := by
  rw [mul_pos_iff] at hab hbc ⊢
  rcases hab with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hbc with ⟨_, _⟩ | ⟨_, _⟩
  · exact Or.inl ⟨by assumption, by assumption⟩
  · exfalso; linarith
  · exfalso; linarith
  · exact Or.inr ⟨by assumption, by assumption⟩

theorem crossedExteriorDifference (a₁ a₂ b₁ b₂ : ℝ) (ha : a₁ < a₂) (hb : b₂ < b₁) :
    b₂-a₂ < b₁-a₁ := by linarith

end RankFourTriangleInterface
