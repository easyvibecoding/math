import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

namespace CommonSupports

abbrev Point := ℝ × ℝ

def Supports (points : Set Point) (side : Bool) (m c : ℝ) : Prop :=
  (∃ p ∈ points, p.2 = m * p.1 + c) ∧
    ∀ p ∈ points, if side then p.2 ≤ m * p.1 + c else m * p.1 + c ≤ p.2

theorem leftLower {points : Set Point} {side : Bool} {a m n c d : ℝ}
    (hleft : ∀ p ∈ points, p.1 ≤ a) (hmn : m ≤ n)
    (h₁ : Supports points side m c) (h₂ : Supports points side n d) :
    -(n - m) * a ≤ d - c := by
  cases side with
  | false =>
      obtain ⟨p, hp, ht⟩ := h₂.1
      have hbound := h₁.2 p hp
      simp at hbound
      have hprod := mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr (hleft p hp))
      nlinarith only [ht, hbound, hprod]
  | true =>
      obtain ⟨p, hp, ht⟩ := h₁.1
      have hbound := h₂.2 p hp
      simp at hbound
      have hprod := mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr (hleft p hp))
      nlinarith only [ht, hbound, hprod]

theorem rightUpper {points : Set Point} {side : Bool} {a m n c d : ℝ}
    (hright : ∀ p ∈ points, a ≤ p.1) (hmn : m ≤ n)
    (h₁ : Supports points side m c) (h₂ : Supports points side n d) :
    d - c ≤ -(n - m) * a := by
  cases side with
  | false =>
      obtain ⟨p, hp, ht⟩ := h₁.1
      have hbound := h₂.2 p hp
      simp at hbound
      have hprod := mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr (hright p hp))
      nlinarith only [ht, hbound, hprod]
  | true =>
      obtain ⟨p, hp, ht⟩ := h₂.1
      have hbound := h₁.2 p hp
      simp at hbound
      have hprod := mul_nonneg (sub_nonneg.mpr hmn) (sub_nonneg.mpr (hright p hp))
      nlinarith only [ht, hbound, hprod]

theorem unique {left right : Set Point} {s t : Bool} {a b m n c d : ℝ}
    (hab : a < b) (hleft : ∀ p ∈ left, p.1 ≤ a) (hright : ∀ p ∈ right, b ≤ p.1)
    (hL₁ : Supports left s m c) (hL₂ : Supports left s n d)
    (hR₁ : Supports right t m c) (hR₂ : Supports right t n d) :
    (m, c) = (n, d) := by
  have hle : ∀ {x y v w : ℝ}, Supports left s x v → Supports left s y w →
      Supports right t x v → Supports right t y w → x ≤ y := by
    intro x y v w hl₁ hl₂ hr₁ hr₂
    by_contra! h
    have hl := leftLower hleft h.le hl₂ hl₁
    have hr := rightUpper hright h.le hr₂ hr₁
    have hprod := mul_pos (sub_pos.mpr h) (sub_pos.mpr hab)
    nlinarith only [hl, hr, hprod]
  have hmn : m = n := le_antisymm (hle hL₁ hL₂ hR₁ hR₂) (hle hL₂ hL₁ hR₂ hR₁)
  subst n
  have hl₁ := leftLower hleft (le_refl m) hL₁ hL₂
  have hl₂ := leftLower hleft (le_refl m) hL₂ hL₁
  have hcd : c = d := by linarith only [hl₁, hl₂]
  subst d
  rfl

theorem atMostFour {ι : Type*} [Fintype ι] {left right : Set Point} {a b : ℝ}
    (hab : a < b) (hleft : ∀ p ∈ left, p.1 ≤ a) (hright : ∀ p ∈ right, b ≤ p.1)
    (line : ι → ℝ × ℝ) (hinj : Function.Injective line)
    (signs : ι → Bool × Bool)
    (hL : ∀ i, Supports left (signs i).1 (line i).1 (line i).2)
    (hR : ∀ i, Supports right (signs i).2 (line i).1 (line i).2) :
    Fintype.card ι ≤ 4 := by
  have hinjSigns : Function.Injective signs := by
    intro i j hij
    apply hinj
    have hjL := hL j
    have hjR := hR j
    rw [← hij] at hjL hjR
    exact unique hab hleft hright (hL i) hjL (hR i) hjR
  simpa using Fintype.card_le_of_injective signs hinjSigns

#print axioms atMostFour

end CommonSupports
