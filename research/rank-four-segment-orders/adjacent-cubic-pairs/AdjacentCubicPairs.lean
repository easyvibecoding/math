import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourAdjacentCubicPairs

/-- An open interval with finitely many lower and upper bounds is
nonempty exactly when each lower bound is below each upper bound. -/
theorem boundsIff (lo hi : Finset ℝ) :
    (∃ t : ℝ, (∀ l ∈ lo, l < t) ∧ ∀ h ∈ hi, t < h) ↔
      ∀ l ∈ lo, ∀ h ∈ hi, l < h := by
  constructor
  · rintro ⟨t, lower, upper⟩ l hl h hh
    exact (lower l hl).trans (upper h hh)
  · intro order
    by_cases hlo : lo.Nonempty
    · let l := lo.max' hlo
      have lm : l ∈ lo := Finset.max'_mem _ _
      have greatest : ∀ x ∈ lo, x ≤ l := fun x hx => Finset.le_max' _ x hx
      by_cases hhi : hi.Nonempty
      · let h := hi.min' hhi
        have hm : h ∈ hi := Finset.min'_mem _ _
        have least : ∀ y ∈ hi, h ≤ y := fun y hy => Finset.min'_le _ y hy
        have compare := order l lm h hm
        refine ⟨(l+h)/2, ?_, ?_⟩
        · intro x hx
          linarith only [greatest x hx, compare]
        · intro y hy
          linarith only [least y hy, compare]
      · refine ⟨l+1, ?_, ?_⟩
        · intro x hx
          linarith only [greatest x hx]
        · intro y hy
          exact (hhi ⟨y, hy⟩).elim
    · by_cases hhi : hi.Nonempty
      · let h := hi.min' hhi
        refine ⟨h-1, ?_, ?_⟩
        · intro x hx
          exact (hlo ⟨x, hx⟩).elim
        · intro y hy
          have bound : h ≤ y := Finset.min'_le _ y hy
          linarith only [bound]
      · exact ⟨0, fun x hx => (hlo ⟨x, hx⟩).elim, fun y hy => (hhi ⟨y, hy⟩).elim⟩

theorem reciprocalCoordinates {a b t x y : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ((1-t)*a = x ∧ t*b = y) ↔ (x/a+y/b = 1 ∧ t = y/b) := by
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : 1-t = x/a := (eq_div_iff ha).2 h1
    have h4 : t = y/b := (eq_div_iff hb).2 h2
    exact ⟨by linarith only [h3, h4], h4⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(eq_div_iff ha).1 ?_, (eq_div_iff hb).1 h2⟩
    linarith only [h1, h2]

/-- A line through anchors in the opposite horizontal cones stays in
those cones past either anchor. The line is written y=m*x+c. -/
theorem exteriorHorizontal {a b u v m c x : ℝ} (ha : a < 0) (hb : 0 < b)
    (left : |u| ≤ (-a)/4) (right : |v| ≤ b/4)
    (at_left : m*a+c = u) (at_right : m*b+c = v)
    (out : x < a ∨ b < x) : |m*x+c| ≤ |x|/4 := by
  have hdiff : |v-u| ≤ (b-a)/4 := by
    calc
      |v-u| ≤ |v|+|u| := abs_sub _ _
      _ ≤ (b-a)/4 := by linarith only [left, right]
  have slope : |m| ≤ 1/4 := by
    have prod : |m| * (b-a) ≤ (b-a)/4 := by
      have eq : m*(b-a) = v-u := by nlinarith only [at_left, at_right]
      calc
        |m| * (b-a) = |m*(b-a)| := by rw [abs_mul, abs_of_pos (sub_pos.mpr (ha.trans hb))]
        _ = |v-u| := by rw [eq]
        _ ≤ (b-a)/4 := hdiff
    have prod' : |m| * (b-a) ≤ (1/4 : ℝ)*(b-a) := by linarith only [prod]
    exact (mul_le_mul_right (sub_pos.mpr (ha.trans hb))).mp prod'
  rcases out with lx | rx
  · have hxa : x-a < 0 := sub_neg.mpr lx
    have hx : x < 0 := lx.trans ha
    calc
      |m*x+c| = |u+m*(x-a)| := by rw [← at_left]; ring_nf
      _ ≤ |u|+|m*(x-a)| := abs_add_le _ _
      _ ≤ |x|/4 := by
        rw [abs_mul, abs_of_neg hxa, abs_of_neg hx]
        have bound := mul_le_mul_of_nonneg_right slope (show 0 ≤ -(x-a) by linarith only [lx])
        linarith only [left, bound]
  · have hxb : 0 < x-b := sub_pos.mpr rx
    have hx : 0 < x := hb.trans rx
    calc
      |m*x+c| = |v+m*(x-b)| := by rw [← at_right]; ring_nf
      _ ≤ |v|+|m*(x-b)| := abs_add_le _ _
      _ ≤ |x|/4 := by
        rw [abs_mul, abs_of_pos hxb, abs_of_pos hx]
        have bound := mul_le_mul_of_nonneg_right slope hxb.le
        nlinarith only [right, bound]

theorem twoConesContradiction {x y : ℝ} (hx : x ≠ 0)
    (horizontal : |y| ≤ |x|/4) (vertical : |x| ≤ |y|/4) : False := by
  have pos := abs_pos.mpr hx
  linarith only [horizontal, vertical, pos]


/-- Numerator of an affine-coordinate difference after a homography
with denominator h(x,y)=1+u*x+v*y. -/
theorem chartDifference (u v x y dx dy t : ℝ) :
    (x+t*dx)*(1+u*x+v*y) - x*(1+u*(x+t*dx)+v*(y+t*dy)) =
      t*((1+u*x+v*y)*dx-(u*dx+v*dy)*x) ∧
    (y+t*dy)*(1+u*x+v*y) - y*(1+u*(x+t*dx)+v*(y+t*dy)) =
      t*((1+u*x+v*y)*dy-(u*dx+v*dy)*y) := by
  constructor <;> ring

theorem chartSlopeBound {u v k K : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    (k_nonneg : 0 ≤ k) (k_bound : k ≤ K) (K_bound : K < 1) :
    0 < 1-k*v ∧ 0 ≤ k*(1+u) ∧ k*(1+u)/(1-k*v) ≤ (2*K)/(1-K) := by
  have uu := abs_lt.mp hu
  have vv := abs_lt.mp hv
  have K_nonneg := k_nonneg.trans k_bound
  have top_nonneg : 0 ≤ k*(1+u) := mul_nonneg k_nonneg (by linarith only [uu.1])
  have top : k*(1+u) ≤ 2*K := by
    calc
      k*(1+u) ≤ k*2 := mul_le_mul_of_nonneg_left (by linarith only [uu.2]) k_nonneg
      _ ≤ 2*K := by linarith only [k_bound]
  have bottom : 1-K ≤ 1-k*v := by
    have prod := mul_le_mul_of_nonneg_left vv.2.le k_nonneg
    linarith only [prod, k_bound]
  have left_pos := sub_pos.mpr K_bound
  have right_pos := left_pos.trans_le bottom
  refine ⟨right_pos, top_nonneg, (div_le_div_iff₀ right_pos left_pos).2 ?_⟩
  calc
    k*(1+u)*(1-K) ≤ (2*K)*(1-K) := mul_le_mul_of_nonneg_right top left_pos.le
    _ ≤ (2*K)*(1-k*v) := mul_le_mul_of_nonneg_left bottom (by linarith only [K_nonneg])

theorem transformedConesContradiction {x y : ℝ} (hx : x ≠ 0)
    (horizontal : |y| ≤ (2/3)*|x|) (vertical : |x| ≤ (2/5)*|y|) : False := by
  have pos := abs_pos.mpr hx
  linarith only [horizontal, vertical, pos]


private def frameCorners : List (ℚ × ℚ) := [(-8,-7), (7,-5), (6,8), (-6,6)]
private def directionMarks : List (ℚ × ℚ) :=
  [(1,0), (3,1/2), (-1,0), (-3,2/5), (0,1), (1/3,3), (0,-1), (2/7,-3)]

private def area (a b p : ℚ × ℚ) : ℚ :=
  (b.1-a.1)*(p.2-a.2)-(b.2-a.2)*(p.1-a.1)

example :
    (frameCorners.zip (frameCorners.drop 1 ++ frameCorners.take 1)).all
      (fun (a,b) => directionMarks.all (fun p => decide (304/7 ≤ area a b p))) = true := by
  norm_num [frameCorners, directionMarks, area, List.all, List.zip, List.zipWith]

end RankFourAdjacentCubicPairs
