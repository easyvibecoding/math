import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

open scoped BigOperators

namespace TokenOrder

noncomputable def activation (x : ℝ) : ℝ := x / Real.sqrt (1 + x ^ 2)

private theorem sqrtRadicand_pos (x : ℝ) : 0 < Real.sqrt (1 + x ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem activation_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ activation x :=
  div_nonneg hx (Real.sqrt_nonneg _)

theorem activation_lt_one (x : ℝ) : activation x < 1 := by
  unfold activation
  apply (div_lt_iff₀ (sqrtRadicand_pos x)).2
  rw [one_mul]
  have hsq := Real.sq_sqrt (show 0 ≤ 1 + x ^ 2 by positivity)
  by_contra! hx
  nlinarith [mul_nonneg (sub_nonneg.mpr hx)
    (add_nonneg (le_trans (Real.sqrt_nonneg _) hx) (Real.sqrt_nonneg (1 + x ^ 2)))]

theorem activation_strictMonoOn : StrictMonoOn activation (Set.Ici 0) := by
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  have hpa := sqrtRadicand_pos a
  have hpb := sqrtRadicand_pos b
  unfold activation
  apply (div_lt_div_iff₀ hpa hpb).2
  have has := Real.sq_sqrt (le_of_lt (show 0 < 1 + a ^ 2 by positivity))
  have hbs := Real.sq_sqrt (le_of_lt (show 0 < 1 + b ^ 2 by positivity))
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < b + a by linarith)]
  have hdiff : (b * Real.sqrt (1 + a ^ 2)) ^ 2 - (a * Real.sqrt (1 + b ^ 2)) ^ 2 =
      b ^ 2 - a ^ 2 := by
    rw [mul_pow, mul_pow, has, hbs]
    ring
  by_contra! h
  have hge : 0 ≤ (a * Real.sqrt (1 + b ^ 2) - b * Real.sqrt (1 + a ^ 2)) *
      (a * Real.sqrt (1 + b ^ 2) + b * Real.sqrt (1 + a ^ 2)) :=
    mul_nonneg (sub_nonneg.mpr h)
      (add_nonneg (mul_nonneg ha hpb.le) (mul_nonneg hb hpa.le))
  nlinarith

theorem activation_preserves_comparison {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    activation a ≤ activation b ↔ a ≤ b := by
  constructor
  · intro h
    by_contra! hab
    exact (not_lt.mpr h) (activation_strictMonoOn hb ha hab)
  · exact activation_strictMonoOn.monotoneOn ha hb

theorem activation_standardized (a eps : ℝ) (positiveEpsilon : 0 < eps) :
    activation (a / Real.sqrt eps) = a / Real.sqrt (a ^ 2 + eps) := by
  have hroot := Real.sqrt_pos.2 positiveEpsilon
  have hnew := sqrtRadicand_pos (a / Real.sqrt eps)
  have hsqRoot := Real.sq_sqrt positiveEpsilon.le
  have hargNonnegative : 0 ≤ 1 + (a / Real.sqrt eps) ^ 2 := by positivity
  have hnewSq := Real.sq_sqrt hargNonnegative
  have htarget : 0 ≤ a ^ 2 + eps := by positivity
  have hsq :
      (Real.sqrt eps * Real.sqrt (1 + (a / Real.sqrt eps) ^ 2)) ^ 2 =
        (Real.sqrt (a ^ 2 + eps)) ^ 2 := by
    rw [mul_pow, hsqRoot, hnewSq, div_pow, hsqRoot, Real.sq_sqrt htarget]
    field_simp
    ring
  have heq : Real.sqrt eps * Real.sqrt (1 + (a / Real.sqrt eps) ^ 2) =
      Real.sqrt (a ^ 2 + eps) := by
    have hprod := (mul_pos hroot hnew).le
    have ht := Real.sqrt_nonneg (a ^ 2 + eps)
    exact (sq_eq_sq₀ hprod ht).mp hsq
  unfold activation
  rw [div_div, heq]

def prefixValues (intercept : ℝ) : List ℝ → List ℝ
  | [] => [intercept]
  | weight :: rest => intercept :: prefixValues (intercept + weight) rest

def dot : List ℝ → List ℝ → ℝ
  | weight :: weights, x :: xs => weight * x + dot weights xs
  | _, _ => 0

def orderedBelow (upper : ℝ) : List ℝ → Prop
  | [] => 0 ≤ upper
  | x :: xs => x ≤ upper ∧ orderedBelow x xs

theorem orderedBelow_nonneg {upper : ℝ} {xs : List ℝ}
    (h : orderedBelow upper xs) : 0 ≤ upper := by
  induction xs generalizing upper with
  | nil => exact h
  | cons x xs ih => exact le_trans (ih h.2) h.1

theorem affine_lower_of_prefix {weights state : List ℝ} {upper intercept lower : ℝ}
    (sameLength : state.length = weights.length)
    (ordered : orderedBelow upper state)
    (prefixLower : ∀ value ∈ prefixValues intercept weights, lower ≤ value) :
    lower * upper ≤ intercept * upper + dot weights state := by
  induction weights generalizing state upper intercept with
  | nil =>
    have hn : 0 ≤ upper := orderedBelow_nonneg ordered
    have h := prefixLower intercept (by simp [prefixValues])
    simpa [dot] using (mul_le_mul_of_nonneg_right h hn)
  | cons weight weights ih =>
    cases state with
    | nil => simp at sameLength
    | cons x xs =>
      have hb := prefixLower intercept (by simp [prefixValues])
      have h := ih (state := xs) (upper := x) (intercept := intercept + weight)
        (by simpa using sameLength) ordered.2
        (fun value hv => prefixLower value (by simp [prefixValues, hv]))
      have hh := mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr ordered.1)
      simp only [dot]
      linarith [show (intercept + weight) * x = intercept * x + weight * x by ring,
        show intercept * (upper - x) = intercept * upper - intercept * x by ring,
        show lower * (upper - x) = lower * upper - lower * x by ring]

private theorem dot_zeros (weights : List ℝ) : dot weights (List.replicate weights.length 0) = 0 := by
  induction weights with
  | nil => rfl
  | cons weight weights ih => simp [List.replicate_succ, dot, ih]

private theorem zeros_ordered (size : ℕ) {upper : ℝ} (hn : 0 ≤ upper) :
    orderedBelow upper (List.replicate size 0) := by
  induction size generalizing upper with
  | zero => exact hn
  | succ size ih => exact And.intro hn (ih le_rfl)

theorem affine_prefix_iff (weights : List ℝ) (intercept lower : ℝ) :
    (∀ value ∈ prefixValues intercept weights, lower ≤ value) ↔
      ∀ state : List ℝ, state.length = weights.length → orderedBelow 1 state →
        lower ≤ intercept + dot weights state := by
  constructor
  · intro vertexTest state lengthEq stateOrdered
    simpa using affine_lower_of_prefix lengthEq stateOrdered vertexTest
  · intro everywhere
    induction weights generalizing intercept with
    | nil =>
      have atZero := everywhere [] rfl (by norm_num [orderedBelow])
      simpa [prefixValues, dot] using atZero
    | cons weight weights ih =>
      have atZero := everywhere (List.replicate (weight :: weights).length 0)
        (by simp) (zeros_ordered _ zero_le_one)
      rw [dot_zeros, add_zero] at atZero
      have tail := ih (intercept + weight) (by
        intro state sameLength ordered
        have h := everywhere (1 :: state) (by simpa using sameLength) ⟨le_rfl, ordered⟩
        simpa [dot, add_assoc] using h)
      intro value hv
      simp only [prefixValues, List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact atZero
      · exact tail _ hv

theorem tilted_expectation_ge {ι : Type*} [Fintype ι] (p r value : ι → ℝ)
    (weightNonnegative : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1)
    (positiveTiltMass : 0 < ∑ i, p i * r i)
    (sameOrder : ∀ i j, 0 ≤ (r i - r j) * (value i - value j)) :
    (∑ i, p i * value i) ≤ (∑ i, p i * (r i * value i)) / (∑ i, p i * r i) := by
  apply (le_div_iff₀ positiveTiltMass).2
  have separated (f g : ι → ℝ) :
      (∑ i, ∑ j, f i * g j) = (∑ i, f i) * (∑ j, g j) := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have expanded :
      (∑ i, ∑ j, (p i * p j) * ((r i - r j) * (value i - value j))) =
      (∑ i, p i * (r i * value i)) * (∑ j, p j) -
      (∑ i, p i * r i) * (∑ j, p j * value j) -
      (∑ i, p i * value i) * (∑ j, p j * r j) +
      (∑ i, p i) * (∑ j, p j * (r j * value j)) := by
    calc
      _ = (∑ i, ∑ j, (p i * (r i * value i) * p j -
          (p i * r i) * (p j * value j) - (p i * value i) * (p j * r j) +
          p i * (p j * (r j * value j)))) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, separated]
  have hnonneg :
      0 ≤ ∑ i, ∑ j, (p i * p j) * ((r i - r j) * (value i - value j)) :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg (weightNonnegative i) (weightNonnegative j)) (sameOrder i j)))
  rw [expanded, mass, mul_one, one_mul] at hnonneg
  nlinarith

#print axioms activation_strictMonoOn
#print axioms activation_preserves_comparison
#print axioms activation_standardized
#print axioms affine_prefix_iff
#print axioms tilted_expectation_ge

end TokenOrder
