import OrthogonalEmbeddability

namespace CGOpen15.CubicLabels

open Matrix OrthogonalEmbeddability
open scoped Matrix

variable {K : Type*} [Field K]

def cuspidal (t : K) : VecOver K := ![t, 1, t^3]

theorem cuspidal_determinant (t u v : K) :
    (cuspidal t ×₃ cuspidal u) ⬝ᵥ cuspidal v =
      -(u - t) * (v - t) * (v - u) * (t + u + v) := by
  simp [cuspidal, cross_apply, vec3_dotProduct, cons_val]
  ring

def acnodal (a b : K) : VecOver K :=
  ![b * (a^2 + b^2), a * (a^2 + b^2), b^3]

theorem acnodal_determinant (a b c d e f : K) :
    (acnodal a b ×₃ acnodal c d) ⬝ᵥ acnodal e f =
      (c * b - a * d) * (e * b - a * f) * (e * d - c * f) *
        (a * c * f + a * d * e + b * c * e - b * d * f) := by
  simp [acnodal, cross_apply, vec3_dotProduct, cons_val]
  ring

/-- Six zero line sums in the labelled ten-point configuration identify
point 0 and point 8 in every abelian group. -/
theorem forced_group_collision {G : Type*} [AddCommGroup G] (x : Fin 10 → G)
    (h₁ : x 2 + x 3 + x 4 = 0) (h₃ : x 0 + x 3 + x 8 = 0)
    (h₄ : x 1 + x 2 + x 9 = 0) (h₆ : x 7 + x 8 + x 9 = 0)
    (h₇ : x 4 + x 5 + x 7 = 0) (h₈ : x 1 + x 5 + x 8 = 0) :
    x 0 = x 8 := by
  apply sub_eq_zero.mp
  calc
    x 0 - x 8 = -(x 2 + x 3 + x 4) + (x 0 + x 3 + x 8) + (x 1 + x 2 + x 9)
        - (x 7 + x 8 + x 9) + (x 4 + x 5 + x 7) - (x 1 + x 5 + x 8) := by abel
    _ = 0 := by simp [h₁, h₃, h₄, h₆, h₇, h₈]

theorem dual_forced_group_collision {G : Type*} [AddCommGroup G] (x : Fin 10 → G)
    (h₀ : x 0 + x 2 + x 3 = 0) (h₄ : x 0 + x 1 + x 7 = 0)
    (h₅ : x 5 + x 7 + x 8 = 0) (h₆ : x 2 + x 5 + x 9 = 0)
    (h₇ : x 6 + x 7 + x 9 = 0) (h₈ : x 3 + x 6 + x 8 = 0) :
    x 1 = x 7 := by
  apply sub_eq_zero.mp
  calc
    x 1 - x 7 = -(x 0 + x 2 + x 3) + (x 0 + x 1 + x 7) - (x 5 + x 7 + x 8)
        + (x 2 + x 5 + x 9) - (x 6 + x 7 + x 9) + (x 3 + x 6 + x 8) := by abel
    _ = 0 := by simp [h₀, h₄, h₅, h₆, h₇, h₈]

#print axioms cuspidal_determinant
#print axioms acnodal_determinant
#print axioms forced_group_collision
#print axioms dual_forced_group_collision

end CGOpen15.CubicLabels
