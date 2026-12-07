import Mathlib.Tactic

namespace RankFourRepeatedRays

-- The types are the four interior labels (0,...,3) and three convex modes.
-- Mode 4 uses the repeated pair as a diagonal. Modes 5 and 6 use it as a side.
def types (opposite ordered upK upL : Bool) : Finset (Fin 7) :=
  if opposite then
    if upK = upL then {2, 3, if ordered = upK then 6 else 5}
    else {4, if ordered = upK then 0 else 1}
  else
    if upK = upL then {5, 6, if ordered = upK then 2 else 3}
    else if ordered = upK then {0, 1, 4}
    else {0, 1}

theorem oneIndependentReversal (opposite ordered upK upL : Bool) :
    5 ≤ ((types opposite ordered upK upL) ∪ (types opposite ordered (!upK) upL)).card := by
  cases opposite <;> cases ordered <;> cases upK <;> cases upL <;> decide

theorem twoIndependentReversals (opposite ordered upK upL : Bool) :
    (types opposite ordered upK upL) ∪ (types opposite ordered (!upK) upL) ∪
      (types opposite ordered upK (!upL)) ∪ (types opposite ordered (!upK) (!upL)) =
      Finset.univ := by
  cases opposite <;> cases ordered <;> cases upK <;> cases upL <;> decide

theorem sameRayJointPlusSingle (ordered upK upL : Bool) :
    (types false ordered upK upL) ∪ (types false ordered (!upK) upL) ∪
      (types false ordered (!upK) (!upL)) ∪ (types false ordered upK (!upL)) =
      Finset.univ := by
  cases ordered <;> cases upK <;> cases upL <;> decide

theorem positiveDenominatorAtOrigin {left right slope constant : ℝ}
    (hl : 0 < left) (hr : 0 < right)
    (hp : 0 < constant - slope * left) (hq : 0 < constant + slope * right) :
    0 < constant := by
  have h := add_pos (mul_pos hr hp) (mul_pos hl hq)
  have hidentity :
      right * (constant - slope * left) + left * (constant + slope * right) =
      (right + left) * constant := by ring
  rw [hidentity] at h
  rcases mul_pos_iff.mp h with hpos | hneg
  · exact hpos.2
  · exact ((not_lt_of_ge (add_pos hr hl).le) hneg.1).elim

end RankFourRepeatedRays
