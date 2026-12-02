import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace RankTwoTheta

def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

theorem two_edge_identity (x y p : ℝ × ℝ) :
    (dot x y * dot p p - dot x p * dot y p)^2 =
      (dot x x * dot p p - (dot x p)^2) * (dot y y * dot p p - (dot y p)^2) := by
  unfold dot
  ring

def unitPath (x y p : ℝ × ℝ) (a b : ℝ) : Prop :=
  dot x x = 1 ∧ dot y y = 1 ∧ dot p p = 1 ∧ dot x p = a ∧ dot y p = b

theorem terminal_options {x y p : ℝ × ℝ} {a b : ℝ}
    (h : unitPath x y p a b) :
    (dot x y - a * b)^2 = (1 - a^2) * (1 - b^2) := by
  obtain ⟨hx, hy, hp, ha, hb⟩ := h
  simpa only [hx, hy, hp, ha, hb, mul_one] using two_edge_identity x y p

/-- The three two-edge paths each permit two terminal products.
Every two sets of options intersect, but there is no common product. -/
theorem theta_not_planar (x y p q r : ℝ × ℝ)
    (hA : unitPath x y p (4 / 5) (4 / 5))
    (hB : unitPath x y q 0 (24 / 25))
    (hC : unitPath x y r (3 / 5) (3 / 5)) : False := by
  have a := terminal_options hA
  have b := terminal_options hB
  have c := terminal_options hC
  have bFact : (dot x y - 7 / 25) * (dot x y + 7 / 25) = 0 := by
    linear_combination b
  rcases mul_eq_zero.mp bFact with h | h
  · have eq : dot x y = 7 / 25 := sub_eq_zero.mp h
    norm_num [eq] at c
  · have eq : dot x y = -(7 / 25) := eq_neg_of_add_eq_zero_left h
    norm_num [eq] at a

/-- At most three paths suffice to witness incompatibility when each path
has at most two candidates. The initial set may be a singleton. -/
theorem empty_intersection_three_paths {I X : Type*} (allowed : I → X → Prop)
    (i : I) (left right : X)
    (h_i : ∀ x, allowed i x → x = left ∨ x = right)
    (h : ∀ x, ∃ j, ¬ allowed j x) :
    ∃ j k, ∀ x, ¬ (allowed i x ∧ allowed j x ∧ allowed k x) := by
  obtain ⟨j, hj⟩ := h left
  obtain ⟨k, hk⟩ := h right
  refine ⟨j, k, ?_⟩
  rintro x ⟨hi, hxj, hxk⟩
  rcases h_i x hi with rfl | rfl
  · exact hj hxj
  · exact hk hxk

end RankTwoTheta

#print axioms RankTwoTheta.theta_not_planar
#print axioms RankTwoTheta.empty_intersection_three_paths
