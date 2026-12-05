import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Group

namespace ReflectPlaquette

/-- Fold an index of a period into the arc from 0 to m. -/
def arcFold (n m k : ℕ) : ℕ := min (min k m) (n - k)

theorem arcFold_range (n m k : ℕ) : arcFold n m k ≤ m :=
  (min_le_left _ _).trans (min_le_right _ _)

theorem arcFold_fixed {n m k : ℕ} (hn : 2 * m ≤ n) (hk : k ≤ m) :
    arcFold n m k = k := by
  have hkn : k ≤ n - k := by omega
  simp [arcFold, min_eq_left hk, min_eq_left hkn]

theorem arcFold_period (n m : ℕ) : arcFold n m 0 = 0 ∧ arcFold n m n = 0 := by
  simp [arcFold]

private theorem min_step {a a' b b' : ℕ} (ha : a ≤ a' + 1) (hb : b ≤ b' + 1) :
    min a b ≤ min a' b' + 1 := by
  by_cases h : a' ≤ b'
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans ha
  · rw [min_eq_right (le_of_not_ge h)]
    exact (min_le_right _ _).trans hb

theorem arcFold_step (n m k : ℕ) :
    arcFold n m (k + 1) ≤ arcFold n m k + 1 ∧
    arcFold n m k ≤ arcFold n m (k + 1) + 1 := by
  unfold arcFold
  exact ⟨min_step (min_step (by omega) (by omega)) (by omega),
    min_step (min_step (by omega) (by omega)) (by omega)⟩

/-- An edge either collapses or maps to a consecutive edge with either orientation. -/
theorem arcFold_step_choice (n m k : ℕ) :
    arcFold n m (k + 1) = arcFold n m k ∨
    arcFold n m (k + 1) = arcFold n m k + 1 ∨
    arcFold n m k = arcFold n m (k + 1) + 1 := by
  have ⟨h₁, h₂⟩ := arcFold_step n m k
  omega

/-- The return arc must have length at least m if each step can drop by at most one. -/
theorem arcFold_period_required {f : ℕ → ℕ} {n m : ℕ} (hm : m ≤ n)
    (hFix : f m = m) (hEnd : f n = 0)
    (hStep : ∀ k < n, f k ≤ f (k + 1) + 1) : 2 * m ≤ n := by
  have returnBound (steps : ℕ) (hWithin : m + steps ≤ n) :
      f m ≤ f (m + steps) + steps := by
    induction steps with
    | zero => simp
    | succ steps ih =>
      have hPrev := ih (by omega)
      have hNext := hStep (m + steps) (by omega)
      simp only [Nat.add_assoc] at hNext
      omega
  have hSum : m + (n - m) = n := by omega
  have hReturn := returnBound (n - m) (by omega)
  rw [hFix, hSum, hEnd, zero_add] at hReturn
  omega

inductive AxisMove
  | forward
  | backward
  | collapsed

variable {G : Type*} [Group G]

/-- The bottom and top edges are directed right, the left and right edges up. -/
def holonomy (bottom right top left : G) : G :=
  bottom * right * top⁻¹ * left⁻¹

/-- The boundary of a mapped elementary square in its source orientation.
For a collapsed axis the other pair of edges have the same link label. -/
def foldedHolonomy (a b c d : G) : AxisMove → AxisMove → G
  | .forward, .forward => holonomy a b c d
  | .forward, .backward => holonomy c b⁻¹ a d⁻¹
  | .forward, .collapsed => holonomy a 1 a 1
  | .backward, .forward => holonomy a⁻¹ d c⁻¹ b
  | .backward, .backward => holonomy c⁻¹ d⁻¹ a⁻¹ b⁻¹
  | .backward, .collapsed => holonomy a⁻¹ 1 a⁻¹ 1
  | .collapsed, .forward => holonomy 1 b 1 b
  | .collapsed, .backward => holonomy 1 b⁻¹ 1 b⁻¹
  | .collapsed, .collapsed => holonomy 1 1 1 1

theorem foldedHolonomy_cases (a b c d : G) (x y : AxisMove) :
    foldedHolonomy a b c d x y = 1 ∨
    (∃ q : G, foldedHolonomy a b c d x y = q⁻¹ * holonomy a b c d * q) ∨
    (∃ q : G, foldedHolonomy a b c d x y = q⁻¹ * (holonomy a b c d)⁻¹ * q) := by
  cases x <;> cases y
  · exact Or.inr (Or.inl ⟨1, by simp [foldedHolonomy]⟩)
  · right
    right
    refine ⟨d, ?_⟩
    unfold foldedHolonomy holonomy
    group
  · exact Or.inl (by simp [foldedHolonomy, holonomy])
  · right
    right
    refine ⟨a, ?_⟩
    unfold foldedHolonomy holonomy
    group
  · right
    left
    refine ⟨a * b, ?_⟩
    unfold foldedHolonomy holonomy
    group
  · exact Or.inl (by simp [foldedHolonomy, holonomy])
  · exact Or.inl (by simp [foldedHolonomy, holonomy])
  · exact Or.inl (by simp [foldedHolonomy, holonomy])
  · exact Or.inl (by simp [foldedHolonomy, holonomy])

/-- Any admissibility test invariant under conjugation and inversion is preserved. -/
theorem foldedHolonomy_admissible (good : G → Prop) (hOne : good 1)
    (hInv : ∀ p, good p → good p⁻¹)
    (hConj : ∀ p q, good p → good (q⁻¹ * p * q))
    (a b c d : G) (x y : AxisMove) (hp : good (holonomy a b c d)) :
    good (foldedHolonomy a b c d x y) := by
  rcases foldedHolonomy_cases a b c d x y with h | ⟨q, h⟩ | ⟨q, h⟩
  · rw [h]
    exact hOne
  · rw [h]
    exact hConj _ _ hp
  · rw [h]
    exact hConj _ _ (hInv _ hp)

end ReflectPlaquette
