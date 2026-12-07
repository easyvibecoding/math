import Mathlib.Tactic

namespace RankFourTurnPorts

def det (ux uy vx vy : ℝ) : ℝ := ux*vy-uy*vx

theorem relayTurns (ux uy vx vy x y : ℝ) :
    det ux uy (y*vx-x*ux) (y*vy-x*uy) = y*det ux uy vx vy ∧
    det vx vy (y*vx-x*ux) (y*vy-x*uy) = x*det ux uy vx vy := by
  constructor <;> unfold det <;> ring

theorem positiveTurn {x d : ℝ} (hx : 0 < x) :
    0 < x*d ↔ 0 < d := by
  simp [mul_pos_iff, hx, not_lt_of_ge hx.le]

theorem negativeTurn {x d : ℝ} (hx : x < 0) :
    0 < x*d ↔ d < 0 := by
  simp [mul_pos_iff, hx, not_lt_of_ge hx.le]

theorem leftArm (ux uy vx vy p a s : ℝ) :
    det (a*vx-p*ux) (a*vy-p*uy) ((s-p)*ux) ((s-p)*uy) =
      (-a*(s-p))*det ux uy vx vy := by
  unfold det
  ring

theorem rightArm (ux uy vx vy p a s : ℝ) :
    det (a*vx-p*ux) (a*vy-p*uy) (s*vx-p*ux) (s*vy-p*uy) =
      (p*(a-s))*det ux uy vx vy := by
  unfold det
  ring

theorem directTriangleCapacity {supports edges arms : ℕ}
    (hEdges : 2*supports ≤ edges+3)
    (hSlots : 2*edges+3*arms ≤ 4*supports) : arms ≤ 2 := by
  omega

theorem earTurnPolynomial (ux uy vx vy si ti sj tj : ℝ) :
    det (si*ux+ti*vx) (si*uy+ti*vy)
      (sj*vx+tj*(-ux-vx)) (sj*vy+tj*(-uy-vy)) =
      (si*sj-si*tj+ti*tj)*det ux uy vx vy := by
  unfold det
  ring

theorem nonpositiveEarTurn {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a*b-a+1 ≤ 0) : 1 < a ∧ b < 1 := by
  constructor
  · by_contra! hle
    nlinarith only [h, hle, mul_pos ha hb]
  · by_contra! hge
    nlinarith only [h, mul_nonneg ha.le (sub_nonneg.mpr hge)]

theorem noConsecutiveNonpositiveEars {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : a*b-a+1 ≤ 0) (h₂ : b*c-b+1 ≤ 0) : False :=
  (not_lt_of_ge (nonpositiveEarTurn hb hc h₂).1.le) (nonpositiveEarTurn ha hb h₁).2

theorem cofactorBalance (ux uy vx vy wx wy : ℝ) :
    det vx vy wx wy * ux + det wx wy ux uy * vx + det ux uy vx vy * wx = 0 ∧
    det vx vy wx wy * uy + det wx wy ux uy * vy + det ux uy vx vy * wy = 0 := by
  constructor <;> unfold det <;> ring

theorem boundaryTilt (x p δ : ℝ) : x+(-x-δ*p)+δ*p=0 := by ring

theorem digonCone (p q δ : ℝ) :
    (p-δ*q)+δ*(q-δ*p)=(1-δ^2)*p ∧
    δ*(p-δ*q)+(q-δ*p)=(1-δ^2)*q := by
  constructor <;> ring

theorem conflictingCornerRanges {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (left : b*a < d*(a-b)) (right : (b+c)*a < b*c)
    (hd : 0 < d) : False := by
  have hi : 0 < d*(a-b) := (mul_pos hb ha).trans left
  have hab : b < a := sub_pos.mp ((mul_pos_iff_of_pos_left hd).mp hi)
  have h := mul_pos hc (sub_pos.mpr hab)
  nlinarith only [right,h,mul_pos ha hb]

theorem earlierLeftEndpoint {x t v : ℝ}
    (hx : 0 < x) (ht : t < 1) (hv : 0 ≤ v) (h1 : v ≤ 1) :
    0 < (1-v)*x+v*(1-t) := by
  rcases eq_or_lt_of_le hv with rfl|hv'
  · simpa using hx
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h1) hx.le)
      (mul_pos hv' (sub_pos.mpr ht))

theorem earlierRightEndpoint {y s t : ℝ} (hy : y < 1)
    (ht : 0 < t) (hts : t ≤ s) (hs : s < 1) :
    y*(1-t/s) < 1-t := by
  have hs' := ht.trans_le hts
  have hratio : t < t/s :=
    (lt_div_iff₀ hs').2 (mul_lt_of_lt_one_right ht hs)
  have hcoef : 0 ≤ 1-t/s := sub_nonneg.mpr ((div_le_one₀ hs').2 hts)
  have hprod : y*(1-t/s) ≤ 1*(1-t/s) :=
    mul_le_mul_of_nonneg_right hy.le hcoef
  linarith only [hratio,hprod]

theorem oppositeWindowBound {a h b k : ℝ}
    (hh : 0 < h) (hk : k < 0) (hb : b ≤ k*a/h) :
    a-h*(b-1)/k < 1 := by
  have hba : b*h ≤ k*a := (le_div_iff₀ hh).1 hb
  have ha : a ≤ h*b/k :=
    (le_div_iff_of_neg hk).2 (by simpa [mul_comm] using hba)
  have hq : h/k < 0 := div_neg_of_pos_of_neg hh hk
  rw [mul_sub, mul_one, sub_div]
  linarith only [ha,hq]

theorem tmtBalancedCrossingImpossible
    {x y s t u v h : ℝ}
    (hx : 0 < x) (hxy : y < x) (hy : y < 1)
    (hs : 1 ≤ s) (ht : 0 < t) (hu : u < 1) (hv : v < 1)
    (hh : 0 < h) (hhs : h ≤ s)
    (crossing : y*(s-h)*t = (x*(t-h)+(1-t)*h)*s)
    (balance₁ : det y (-s) (1-t-x) t * det (1-t-x) t (v-1) (u-v) > 0)
    (balance₂ : det y (-s) (1-t-x) t * det (v-1) (u-v) y (-s) > 0) :
    False := by
  classical
  have hs' : 0 < s := zero_lt_one.trans_le hs
  have crossId : h*det y (-s) (1-t-x) t = (y-x)*s*t := by
    unfold det
    linear_combination -crossing
  have hcross : det y (-s) (1-t-x) t < 0 := by
    have hp : h*det y (-s) (1-t-x) t < 0 := by
      rw [crossId]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (sub_neg.mpr hxy) hs') ht
    rcases mul_neg_iff.mp hp with h'|h'
    · exact h'.2
    · exact False.elim ((not_lt_of_ge hh.le) h'.1)
  have hleft : det (v-1) (u-v) y (-s) < 0 := by
    rcases mul_pos_iff.mp balance₂ with h|h
    · exact False.elim ((not_lt_of_ge hcross.le) h.1)
    · exact h.2
  rcases lt_or_ge 0 y with hy'|hy'
  · unfold det at hleft
    nlinarith only [hleft, mul_pos (sub_pos.mpr (hy.trans_le hs)) (sub_pos.mpr hv),
      mul_pos hy' (sub_pos.mpr hu)]
  have hn : 1-t-x < 0 := by
    by_contra hnot
    have hd : 0 ≤ 1-t-x := le_of_not_gt hnot
    have hr : 0 < x*(t-h)+(1-t)*h := by
      nlinarith only [mul_pos hx ht, mul_nonneg hd hh.le]
    have hl : y*(s-h)*t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hy'
        (sub_nonneg.mpr hhs)) ht.le
    rw [crossing] at hl
    exact (not_lt_of_ge hl) (mul_pos hr hs')
  have hright : det (1-t-x) t (v-1) (u-v) < 0 := by
    rcases mul_pos_iff.mp balance₁ with h|h
    · exact False.elim ((not_lt_of_ge hcross.le) h.1)
    · exact h.2
  have identity := (cofactorBalance y (-s) (1-t-x) t (v-1) (u-v)).1
  linarith only [identity, mul_nonneg_of_nonpos_of_nonpos hright.le hy',
    mul_pos_of_neg_of_neg hleft hn, mul_pos_of_neg_of_neg hcross (sub_neg.mpr hv)]

#print axioms relayTurns
#print axioms positiveTurn
#print axioms negativeTurn
#print axioms leftArm
#print axioms rightArm
#print axioms directTriangleCapacity
#print axioms earTurnPolynomial
#print axioms noConsecutiveNonpositiveEars
#print axioms cofactorBalance
#print axioms boundaryTilt
#print axioms digonCone
#print axioms conflictingCornerRanges
#print axioms earlierLeftEndpoint
#print axioms earlierRightEndpoint
#print axioms oppositeWindowBound
#print axioms tmtBalancedCrossingImpossible

end RankFourTurnPorts
