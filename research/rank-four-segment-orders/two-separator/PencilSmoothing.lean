import Mathlib.Tactic

namespace RankFourPencil

theorem transversalXPos {t u : ℝ} (ht : 0 < t) (hu : u < 0) :
    0 < 1 / (t-u) := by
  exact one_div_pos.mpr (sub_pos.mpr (hu.trans ht))

theorem detOfPositiveRescaling {a b c d p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (0 < (a/p)*(d/q) - (b/p)*(c/q)) ↔ 0 < a*d-b*c := by
  have hd : (a/p)*(d/q) - (b/p)*(c/q) = (a*d-b*c)/(p*q) := by
    field_simp
  rw [hd, lt_div_iff₀ (mul_pos hp hq), zero_mul]

theorem sameRayOrder {a b c d p q r s : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) :
    (0 < (a/p)*(d/q) - (b/p)*(c/q)) ↔
      (0 < (a/r)*(d/s) - (b/r)*(c/s)) :=
  (detOfPositiveRescaling hp hq).trans (detOfPositiveRescaling hr hs).symm

theorem distinctSplitsIncompatible (x₀ x₁ x₂ x₃ : ℝ)
    (first : (x₁ < x₂ ∧ x₀ < x₃) ∨ (x₂ < x₁ ∧ x₃ < x₀))
    (second : (x₂ < x₁ ∧ x₀ < x₃) ∨ (x₁ < x₂ ∧ x₃ < x₀)) : False := by
  rcases first with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;>
    rcases second with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩ <;> linarith

theorem farPoleParameter {p q u v T : ℝ}
    (h : 2*p-q < T) (hgap : v < u) :
    let A := (T-2*p+q)/(u-v)
    0 < A ∧ 2*(p+A*u/2)-(q+A*v)=T := by
  dsimp
  have hpos : 0 < u-v := sub_pos.mpr hgap
  constructor
  · exact div_pos (by linarith only [h]) hpos
  · have hp := div_mul_cancel₀ (T-2*p+q) hpos.ne'
    nlinarith only [hp]

theorem sameSignAfterDoubling (x : ℝ) : 0 < x ↔ 0 < 2*x := by
  constructor <;> intro h <;> linarith only [h]

#print axioms transversalXPos
#print axioms sameRayOrder
#print axioms distinctSplitsIncompatible
#print axioms farPoleParameter

end RankFourPencil
