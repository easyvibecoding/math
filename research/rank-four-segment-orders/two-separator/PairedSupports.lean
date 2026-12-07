import Mathlib.Tactic

namespace RankFourPairedSupports

theorem coverOppositeMatchings (p r t : Bool) :
    (r = xor p t ∨ r = xor p (!t)) ↔ True := by
  cases p <;> cases r <;> cases t <;> decide

theorem oppositeMatchingsDisjoint (p t : Bool) :
    xor p t ≠ xor p (!t) := by
  cases p <;> cases t <;> decide

theorem transportedMatching (p t u v : Bool) :
    xor (xor p t) v = xor (xor p u) (xor (xor t u) v) := by
  cases p <;> cases t <;> cases u <;> cases v <;> decide

theorem noAlternatingAffineSigns (u v w m n : ℝ)
    (huv : u < v) (hvw : v < w)
    (hu : 0 < m*u+n) (hw : 0 < m*w+n) :
    0 < m*v+n := by
  rcases le_total 0 m with hm | hm
  · linarith only [hu, mul_nonneg hm (sub_nonneg.mpr huv.le)]
  · linarith only [hw, mul_nonneg (neg_nonneg.mpr hm) (sub_nonneg.mpr hvw.le)]

#print axioms coverOppositeMatchings
#print axioms transportedMatching
#print axioms noAlternatingAffineSigns

end RankFourPairedSupports
