import Mathlib.Tactic.NormNum

namespace CraigScaleBounds

def gap : ℚ := 2249 / 10000

/-- Rational majorant for the tilted hopping norm. -/
def hop (tilt : ℚ) : ℚ :=
  4 * (tilt + tilt ^ 2 / (2 * (1 - tilt / 3)))

def activeBoundSquared (rate tilt : ℚ) : ℚ :=
  let h := tilt - rate
  27 * gap * (1 / h + h) ^ 4 / (120 * (gap - rate - hop tilt) ^ 3)

def fullBound (rate tilt : ℚ) : ℚ :=
  let h := tilt - rate
  9720 / (gap - rate - 2 * hop tilt) * ((2 + h) / h) ^ 4

def checkedProfile (rate coupling tilt₄ alpha₄ tilt₂ alpha₂ budget : ℚ) : Prop :=
  gap < 9 / 40 - 2 * coupling / 30 ∧
  0 < tilt₄ - rate ∧ 0 < tilt₂ - rate ∧
  0 < gap - rate - hop tilt₄ ∧ 0 < gap - rate - 2 * hop tilt₂ ∧
  activeBoundSquared rate tilt₄ < alpha₄ ^ 2 ∧
  fullBound rate tilt₂ < alpha₂ ∧
  (27 / 4) * alpha₄ * 4 * 9 * coupling + 3 * alpha₂ * budget < 1

theorem retained_rate :
    checkedProfile (1 / 200) (71 / 200000000) (41 / 1250) 11455
      (227 / 10000) 45400000000000 (1 / 13620000000000000) := by
  norm_num [checkedProfile, activeBoundSquared, fullBound, hop, gap]

theorem lower_rate :
    checkedProfile (1 / 1000) (1 / 2000000) (317 / 10000) 8158
      (111 / 5000) 18200000000000 (1 / 10920000000000000) := by
  norm_num [checkedProfile, activeBoundSquared, fullBound, hop, gap]

end CraigScaleBounds

#print axioms CraigScaleBounds.retained_rate
#print axioms CraigScaleBounds.lower_rate
