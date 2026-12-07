import Mathlib.Tactic

namespace RankFourRigidityClusters

theorem external_budget (n internal external : ℕ)
    (h : 2*n ≤ internal+2) (hd : 2*internal+external ≤ 4*n) :
    external ≤ 4 := by omega

theorem two_circuit_budget (n internal external : ℕ)
    (h : 2*n ≤ internal+1) (hd : 2*internal+external ≤ 4*n) :
    external ≤ 2 := by omega

theorem cycle_flip (n d replacement : ℤ) (h : replacement ≤ 2*n+2*d) :
    (2*n+2*d-1)+replacement < 2*(2*n+2*d) := by omega

theorem rooted_cycle_flip (n : ℤ) : 4*n < (2*n+1)+2*n := by omega

theorem chart_change (s b t x y : ℚ) (h : y = s*x+b) (hd : 1+t*s ≠ 0) :
    y = s/(1+t*s)*(x+t*y) + b/(1+t*s) := by
  field_simp [hd]
  rw [h]
  ring

theorem projected_difference (s b t x y : ℚ) :
    (y+t*(s*y+b))-(x+t*(s*x+b)) = (1+t*s)*(y-x) := by ring

end RankFourRigidityClusters
