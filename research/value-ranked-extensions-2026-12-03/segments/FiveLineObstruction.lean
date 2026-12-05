import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FiveLineObstruction

/-- The two marked pairs are strictly separated on a line. -/
def Separated (a b c d : ℝ) : Prop :=
  (a < c ∧ a < d ∧ b < c ∧ b < d) ∨
    (c < a ∧ d < a ∧ c < b ∧ d < b)

/-- When the first intercept is below one, an extreme intersection with
    the diagonal forces the second intercept below one as well. -/
theorem secondInterceptBelowOne {a b t : ℝ}
    (firstBelow : a < 1)
    (intersects : a * (1 - t) + b * t = 1)
    (extreme : t < 0 ∨ 1 < t) : b < 1 := by
  by_contra! secondNotBelow
  have positiveDifference : 0 < b - a := by linarith
  rcases extreme with ht | ht
  · have productNegative := mul_neg_of_pos_of_neg positiveDifference ht
    nlinarith only [productNegative, intersects, firstBelow]
  · have positiveParameter : 0 < t - 1 := by linarith
    have productPositive := mul_pos positiveDifference positiveParameter
    nlinarith only [productPositive, intersects, secondNotBelow]

/-- Impossibility of the normalized five-line block instance on
    K5 minus edge 1--2.

    Lines 3, 4 and 5 are x+y=1, x=0 and y=0. Each remaining line i joins
    (aᵢ, 0) to (0, bᵢ), and meets line 3 at parameter tᵢ. The two extreme
    conditions express the singleton 3 on lines 1 and 2. The three
    `Separated` conditions use coordinate y on line 4 and coordinate x
    on lines 3 and 5. -/
theorem no_normalized_layout (a₁ b₁ t₁ a₂ b₂ t₂ : ℝ)
    (intersects₁ : a₁ * (1 - t₁) + b₁ * t₁ = 1)
    (intersects₂ : a₂ * (1 - t₂) + b₂ * t₂ = 1)
    (extreme₁ : t₁ < 0 ∨ 1 < t₁)
    (extreme₂ : t₂ < 0 ∨ 1 < t₂)
    (on₃ : Separated (a₁ * (1 - t₁)) (a₂ * (1 - t₂)) 0 1)
    (on₄ : Separated b₁ b₂ 1 0)
    (on₅ : Separated a₁ 1 a₂ 0) : False := by
  have fifthLineSigns : 0 < a₁ ∧ a₂ < 1 := by
    rcases on₅ with ⟨_, _, _, impossible⟩ | ⟨_, first, second, _⟩
    · linarith only [impossible]
    · exact ⟨first, second⟩
  obtain ⟨a₁Positive, a₂Below⟩ := fifthLineSigns
  have b₂Below := secondInterceptBelowOne a₂Below intersects₂ extreme₂
  have b₁Negative : b₁ < 0 := by
    rcases on₄ with ⟨_, first, _, _⟩ | ⟨_, _, second, _⟩
    · exact first
    · exact False.elim ((not_lt_of_ge (le_of_lt second)) b₂Below)
  have t₁Negative : t₁ < 0 := by
    rcases extreme₁ with ht | ht
    · exact ht
    · have positiveDifference : 0 < a₁ - b₁ := by linarith
      have negativeParameter : 1 - t₁ < 0 := by linarith
      have productNegative := mul_neg_of_pos_of_neg positiveDifference negativeParameter
      nlinarith only [productNegative, intersects₁, b₁Negative]
  have oneMinusPositive : 0 < 1 - t₁ := by linarith
  have xPositive := mul_pos a₁Positive oneMinusPositive
  have yPositive := mul_pos_of_neg_of_neg b₁Negative t₁Negative
  rcases on₃ with ⟨bound, _, _, _⟩ | ⟨_, bound, _, _⟩
  · linarith only [xPositive, bound]
  · linarith only [yPositive, intersects₁, bound]

#print axioms no_normalized_layout

/-- Separation fixes the orientation when the two blocks contain 0 and 1. -/
theorem anchoredSigns {a b : ℝ} (blocks : Separated a 0 b 1) :
    a < 1 ∧ 0 < b := by
  rcases blocks with ⟨_, first, second, _⟩ | ⟨_, _, _, impossible⟩
  · exact ⟨first, second⟩
  · linarith only [impossible]

/-- The other infeasible orbit of block prescriptions, with trace label
    01120. Now 3 is extreme on line 1, and 4 is extreme on line 2.
    On line 2 this means that parameter 1 lies above both 0 and t₂. -/
theorem no_other_normalized_layout (a₁ b₁ t₁ a₂ b₂ t₂ : ℝ)
    (intersects₁ : a₁ * (1 - t₁) + b₁ * t₁ = 1)
    (extreme₁ : t₁ < 0 ∨ 1 < t₁) (lastContact₂ : t₂ < 1)
    (on₃ : Separated (a₁ * (1 - t₁)) 0 (a₂ * (1 - t₂)) 1)
    (on₄ : Separated b₁ 0 b₂ 1)
    (on₅ : Separated a₁ a₂ 1 0) : False := by
  have b₁Below := (anchoredSigns on₄).1
  have x₂Positive := (anchoredSigns on₃).2
  have swappedIntersection :
      b₁ * (1 - (1 - t₁)) + a₁ * (1 - t₁) = 1 := by
    nlinarith only [intersects₁]
  have swappedExtreme : 1 - t₁ < 0 ∨ 1 < 1 - t₁ := by
    rcases extreme₁ with ht | ht
    · right
      linarith only [ht]
    · left
      linarith only [ht]
  have a₁Below := secondInterceptBelowOne b₁Below swappedIntersection swappedExtreme
  have a₂Negative : a₂ < 0 := by
    rcases on₅ with ⟨_, _, _, second⟩ | ⟨first, _, _, _⟩
    · exact second
    · linarith only [first, a₁Below]
  have oneMinusPositive : 0 < 1 - t₂ := by linarith
  have x₂Negative := mul_neg_of_neg_of_pos a₂Negative oneMinusPositive
  linarith only [x₂Negative, x₂Positive]

#print axioms no_other_normalized_layout

/-- The other endpoint also lies above one when the diagonal intersection
    is extreme and the first endpoint lies above one. -/
theorem secondInterceptAboveOne {a b t : ℝ}
    (firstAbove : 1 < a)
    (intersects : a * (1 - t) + b * t = 1)
    (extreme : t < 0 ∨ 1 < t) : 1 < b := by
  have reflectedFirst : 2 - a < 1 := by linarith only [firstAbove]
  have reflectedIntersection : (2 - a) * (1 - t) + (2 - b) * t = 1 := by
    nlinarith only [intersects]
  have reflectedSecond :=
    secondInterceptBelowOne reflectedFirst reflectedIntersection extreme
  linarith only [reflectedSecond]

theorem extremeProductNegative {t : ℝ} (extreme : t < 0 ∨ 1 < t) :
    t * (1 - t) < 0 := by
  rcases extreme with ht | ht
  · exact mul_neg_of_neg_of_pos ht (by linarith only [ht])
  · exact mul_neg_of_pos_of_neg (by linarith only [ht]) (by linarith only [ht])

/-- Normalized obstruction 000001 on the octahedron minus edge 0--2.
    The missing opposite pairs of the octahedron are 0--1, 2--3 and 4--5.
    Lines 4 and 5 are the axes y=0 and x=0 and line 1 is x+y=1.
    Lines 0, 2 and 3 join (aᵢ, 0) to (0, bᵢ).
    Parameters t₂ and t₃ mark their contacts with line 1, x₃ is the
    horizontal coordinate of the line 1--3 contact, and u, v mark the
    same contact on lines 0 and 3. -/
theorem no_normalized_octahedral_layout
    (a₀ b₀ a₂ b₂ t₂ a₃ b₃ t₃ x₃ u v : ℝ)
    (intersects₂ : a₂ * (1 - t₂) + b₂ * t₂ = 1)
    (extreme₂ : t₂ < 0 ∨ 1 < t₂)
    (coordinate₃x : a₃ * (1 - t₃) = x₃)
    (coordinate₃y : b₃ * t₃ = 1 - x₃)
    (extreme₃ : t₃ < 0 ∨ 1 < t₃)
    (extremeInDiagonal : x₃ < 0 ∨ 1 < x₃)
    (contactX : a₀ * (1 - u) = a₃ * (1 - v))
    (contactY : b₀ * u = b₃ * v)
    (extreme₀ : u < 0 ∨ 1 < u)
    (on₄ : Separated a₀ 1 a₂ a₃)
    (on₅ : Separated b₀ b₂ 1 b₃) : False := by
  have productNegative : (a₀ - a₃) * (b₀ - b₃) < 0 := by
    rcases on₄ with ⟨_, aDifference, a₂Above, _⟩ | ⟨_, aDifference, a₂Below, _⟩
    · have b₂Above := secondInterceptAboveOne a₂Above intersects₂ extreme₂
      rcases on₅ with ⟨_, _, impossible, _⟩ | ⟨_, bDifference, _, _⟩
      · linarith only [b₂Above, impossible]
      · exact mul_neg_of_neg_of_pos (sub_neg.mpr aDifference) (sub_pos.mpr bDifference)
    · have b₂Below := secondInterceptBelowOne a₂Below intersects₂ extreme₂
      rcases on₅ with ⟨_, bDifference, _, _⟩ | ⟨_, _, impossible, _⟩
      · exact mul_neg_of_pos_of_neg (sub_pos.mpr aDifference) (sub_neg.mpr bDifference)
      · linarith only [b₂Below, impossible]
  have t₃ProductNegative := extremeProductNegative extreme₃
  have coordinateProductNegative := extremeProductNegative extremeInDiagonal
  have interceptProductPositive : 0 < a₃ * b₃ := by
    by_contra! interceptProductNonpositive
    have fourFactorNonnegative :=
      mul_nonneg_of_nonpos_of_nonpos interceptProductNonpositive (le_of_lt t₃ProductNegative)
    have fourFactorEqualsCoordinates : (a₃ * b₃) * (t₃ * (1 - t₃)) = x₃ * (1 - x₃) := by
      rw [← coordinate₃y, ← coordinate₃x]
      ring
    linarith only [fourFactorNonnegative, fourFactorEqualsCoordinates, coordinateProductNegative]
  have xDifference : (a₀ - a₃) * (1 - u) = a₃ * (u - v) := by
    nlinarith only [contactX]
  have yDifference : (b₀ - b₃) * u = b₃ * (v - u) := by
    nlinarith only [contactY]
  have contactProduct :
      ((a₀ - a₃) * (b₀ - b₃)) * (u * (1 - u)) =
        - (a₃ * b₃) * (u - v) ^ 2 := calc
    _ = ((a₀ - a₃) * (1 - u)) * ((b₀ - b₃) * u) := by ring
    _ = _ := by rw [xDifference, yDifference]; ring
  have leftPositive := mul_pos_of_neg_of_neg productNegative (extremeProductNegative extreme₀)
  have negativeCoefficient : - (a₃ * b₃) ≤ 0 := by linarith only [interceptProductPositive]
  have rightNonpositive := mul_nonpos_of_nonpos_of_nonneg negativeCoefficient (sq_nonneg (u - v))
  linarith only [leftPositive, contactProduct, rightNonpositive]

#print axioms no_normalized_octahedral_layout

end FiveLineObstruction
