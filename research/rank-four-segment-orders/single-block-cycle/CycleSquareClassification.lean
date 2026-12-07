import Mathlib.Tactic

namespace RankFourCycleSquares

open scoped BigOperators

theorem crossedSplitSigns (a b : ℝ) (h₁ : 1 + a < 1) (h₂ : 0 < b) : a * b < 0 :=
  mul_neg_of_neg_of_pos (by linarith) h₂

theorem mixedSquareParity {ι : Type*} [Fintype ι] [DecidableEq ι] (nearFar : Finset ι)
    (next backTwo : Equiv.Perm ι) (δ a b : ι → ℝ) (hδ : ∀ i, δ i ≠ 0)
    (hSign : ∀ i, if i ∈ nearFar then 0 < a i * b (backTwo i) else a i * b (backTwo i) < 0)
    (hRec : ∀ i, δ (next i) * b i = - (a i * δ i)) : ¬ Odd nearFar.card := by
  classical
  intro odd
  let w (i : ι) : ℝ := if i ∈ nearFar then -1 else 1
  have hw : ∏ i, w i = (-1 : ℝ)^nearFar.card := by
    change ∏ i ∈ Finset.univ, (if i ∈ nearFar then (-1 : ℝ) else 1) = _
    rw [← Finset.prod_filter]
    simp
  have posTerms (i : ι) : 0 < (-1 * w i) * (a i * b (backTwo i)) := by
    have hi := hSign i
    by_cases hs : i ∈ nearFar
    · simpa [w, hs] using hi
    · simpa [w, hs, neg_pos] using hi
  have hs : 0 < (((-1 : ℝ)^Fintype.card ι) * ∏ i, w i) *
      ((∏ i, a i) * ∏ i, b i) := by
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Equiv.prod_comp backTwo b] using
      (Finset.prod_pos (s := Finset.univ) fun i _ => posTerms i)
  have hr : (∏ i, δ (next i) * b i) = (∏ i, (-1 : ℝ) * (a i * δ i)) :=
    Finset.prod_congr rfl (fun i _ => by simpa using hRec i)
  simp only [Finset.prod_mul_distrib, Equiv.prod_comp next δ, Finset.prod_const,
    Finset.card_univ] at hr
  have hd : (∏ i, δ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hδ i
  have hb : (∏ i, b i) = (-1 : ℝ)^Fintype.card ι * ∏ i, a i := by
    apply mul_left_cancel₀ hd
    linear_combination hr
  rw [hw, odd.neg_one_pow, hb] at hs
  nlinarith only [hs, sq_nonneg (((-1 : ℝ)^Fintype.card ι) * ∏ i, a i)]

abbrev Quadratic := ℚ × ℚ × ℚ

abbrev safeQuadratic (p : Quadratic) : Prop :=
  0 ≤ p.2.2 ∧ 0 ≤ p.2.1 + 2*(4/5)*p.2.2 ∧
    0 < p.1 + (4/5)*p.2.1 + (4/5)^2*p.2.2

def subtractPolynomials (sign : ℚ) (a b : Quadratic) : Quadratic :=
  (sign*(b.1-a.1), sign*(b.2.1-a.2.1), sign*(b.2.2-a.2.2))

def gapPolynomials (steps : List ℚ) : List Quadratic :=
  (List.range (steps.length-1)).flatMap fun j =>
    let i := j+1
    let h := (steps.take i).sum
    let u := steps[i-1]!
    let v := steps[i]!
    let left := if i=1 then u else steps[i-2]!
    let right := if i+1=steps.length then v else steps[i+1]!
    let sign : ℚ := if u<v then 1 else -1
    let lhs : List Quadratic := [(0,2*(u-h),2*h), (left+u-2*h,0,2*h)]
    let rhs : List Quadratic := [(0,2*(v+h),-2*h), (v+right+2*h,0,-2*h)]
    lhs.flatMap (fun a => rhs.map (subtractPolynomials sign a))

def gapFamilies : List (List ℚ) :=
  [[-1,1], [-1,0,1], [-1,-1/3,1/3,1], [-1,2,-1], [-1,7/3,-1/3,-1]]

theorem gapFamilyChecks : (gapFamilies.flatMap gapPolynomials).all
    (fun p => decide (safeQuadratic p)) = true := by decide +kernel

theorem positivePastFourFifths (p : Quadratic) (hp : safeQuadratic p) (c : ℝ)
    (hc : (4/5 : ℝ) ≤ c) :
    0 < (p.1 : ℝ) + p.2.1*c + p.2.2*c^2 := by
  obtain ⟨h₂,h₁,h₀⟩ := hp
  have h₂' : 0 ≤ (p.2.2 : ℝ) := by exact_mod_cast h₂
  have h₁' := (Rat.cast_nonneg (K := ℝ)).2 h₁
  have h₀' := (Rat.cast_pos (K := ℝ)).2 h₀
  push_cast at h₁' h₀'
  have hh := mul_nonneg (sub_nonneg.mpr hc) h₁'
  have hs := mul_nonneg h₂' (sq_nonneg (c-4/5))
  nlinarith only [h₀',hh,hs]

#print axioms mixedSquareParity
#print axioms gapFamilyChecks
#print axioms positivePastFourFifths

end RankFourCycleSquares
