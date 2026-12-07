import Mathlib.Tactic

namespace RankFourHighConnectivityStress

theorem induced_row_budget (n e cut : ℕ)
    (hs : 2*e+cut = 4*n) (hc : 6 ≤ cut) : e+3 ≤ 2*n := by omega

theorem rank_after_deletion (n full sub : ℕ)
    (h : full+3 ≤ 2*n) (hg : sub+2 ≤ full) : sub+5 ≤ 2*n := by omega

theorem shortcut_relation (s t p q x : ℚ) :
    ((s*x)+p)-((t*x)+q) = (s-t)*x+p-q := by ring

theorem port_transport (a b c k u v : ℚ)
    (h₁ : (a-b)*u+k = 0) (h₂ : (a-c)*v+k = 0) :
    (b-c)*u*v = k*(v-u) := by
  linear_combination u*h₂-v*h₁

theorem copy_contact (a b c d t x y : ℚ)
    (h : y = a*x+b) (h' : y = c*x+d) :
    y = ((1-t)*a+t*c)*x+(1-t)*b+t*d := by
  linear_combination (1-t)*h+t*h'

theorem transport_direct (a b u p q t x y : ℚ)
    (hd : (a-b)*t+p-q=0) (h₁ : (a-u)*x+p=0) (h₂ : (b-u)*y+q=0) :
    p*(x-t)*y = q*(y-t)*x := by
  linear_combination x*y*hd-y*t*h₁+x*t*h₂

end RankFourHighConnectivityStress
