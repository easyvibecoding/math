import Mathlib.Tactic

namespace RankFourSpanningTrail

theorem exact_induced_count (n e cut : ℕ)
    (h : 2*e+cut ≤ 4*n-1) (hn : 2 ≤ n) (hc : 5 ≤ cut)
    (he : 2*n-3 ≤ e) : e+3 = 2*n ∧ cut = 5 := by omega

theorem unavoidable_single_cubic (n e cut deficit : ℕ)
    (h : 2*e+cut+deficit = 4*n) (hn : 2 ≤ n)
    (hc : 5 ≤ cut) (he : 2*n-3 ≤ e) (hd : 1 ≤ deficit) :
    deficit=1 ∧ e+3=2*n ∧ cut=5 := by omega

theorem too_many_additions (n e cut : ℕ) (hn : 2 ≤ n)
    (h : 2*e+cut ≤ 4*n-1) (he : 2*n-2 ≤ e) : cut ≤ 3 := by omega

theorem two_left (cross internal : ℕ) (h : cross+2*internal=7)
    (hcross : cross=5) : internal=1 := by omega

theorem both_cubics_cut (n e cut : ℕ) (hc : 2*e+cut+2=4*n)
    (he : e+3=2*n) : cut=4 := by omega

theorem adjacent_outside_capacity (n e cut extra : ℕ)
    (he : e+3=2*n) (hc : 2*(e+extra)+cut+2 ≤ 4*(n+1))
    (hm : 4 ≤ cut) : extra ≤ 2 := by omega

theorem three_contact_star (d outer : ℕ) (hd : d ≤ 4) (hc : outer+3=d) :
    outer ≤ 1 := by omega

theorem outside_slot (z v left_over : ℕ)
    (hv : v+1=3) (hz : z+1=4) (hcross : left_over+4=z+v) :
    left_over=1 := by omega

end RankFourSpanningTrail
