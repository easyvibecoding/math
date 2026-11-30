import SparseRealizationComplexity
import Mathlib.Data.Fintype.Pi
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Coset.Card

namespace RankTwoPSDCompletion

open Polynomial
open scoped BigOperators

/-- A unit phase of rational real part and power-of-two order is a fourth root. -/
theorem fourth_root (z : ℂ) (a : ℚ) (hre : z.re = (a : ℝ))
    (hnorm : Complex.normSq z = 1) (k : ℕ) (hpow : z ^ (2 ^ k : ℕ) = 1) :
    z ^ 4 = 1 := by
  let p : ℚ[X] := X ^ 2 - C (2 * a) * X + 1
  have hp : p ≠ 0 := by
    intro h
    have hc := congrArg (fun q : ℚ[X] => q.coeff 2) h
    norm_num [p, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_add, coeff_one, coeff_X] at hc
  have hdeg : p.natDegree ≤ 2 := by
    apply natDegree_le_iff_coeff_eq_zero.2
    intro n hn
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : n ≠ 2 := by omega
    dsimp only [p]
    rw [coeff_add, coeff_sub, coeff_C_mul_X, coeff_X_pow, coeff_one]
    simp [h0, h1, h2, Ne.symm h2]
  have hev : aeval z p = 0 := by
    have hn := hnorm
    rw [Complex.normSq_apply] at hn
    simp only [p, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one]
    apply Complex.ext <;>
      simp [pow_two, Complex.mul_re, Complex.mul_im, ← hre] <;> linarith
  have hmin := (natDegree_le_of_dvd (minpoly.dvd ℚ z hev) hp).trans hdeg
  obtain ⟨l, _, hl⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp (orderOf_dvd_of_pow_eq_one hpow)
  have hpos : 0 < orderOf z := by rw [hl]; positivity
  letI : NeZero ((orderOf z : ℕ) : ℚ) := ⟨by exact_mod_cast hpos.ne'⟩
  have hcyc := (IsPrimitiveRoot.orderOf z).minpoly_eq_cyclotomic_of_irreducible
    (cyclotomic.irreducible_rat hpos)
  rw [← hcyc, natDegree_cyclotomic, hl] at hmin
  have hl2 : l ≤ 2 := by
    by_contra h
    have hl3 : 2 < l := Nat.lt_of_not_ge h
    rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < l)] at hmin
    have hh : (2 : ℕ) ^ 2 ≤ 2 ^ (l - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh hmin
    omega
  apply orderOf_dvd_iff_pow_eq_one.1
  rw [hl, ← show (2 : ℕ) ^ 2 = 4 by decide]
  exact pow_dvd_pow 2 hl2

theorem classify_fourth_root (z : ℂ) (h : z ^ 4 = 1) :
    z = 1 ∨ z = -1 ∨ z = Complex.I ∨ z = -Complex.I := by
  have factored : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp factored with h₁ | h₂
  · have eq : z ^ 2 = (1 : ℂ) ^ 2 := by simpa using sub_eq_zero.mp h₁
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · have eq : z ^ 2 = Complex.I ^ 2 := by rw [Complex.I_sq]; linear_combination h₂
    exact Or.inr (Or.inr (sq_eq_sq_iff_eq_or_eq_neg.mp eq))

/-- Integer exponents encode the exact-cover condition after fixing the balancing sign. -/
theorem exact_cover_sign_balance {E : Type*} [DecidableEq E] (incident selected : Finset E) :
    (∑ e ∈ incident, (if e ∈ selected then (-1 : ℤ) else 1)) -
      ((incident.card : ℤ) - 2) = 0 ↔ (incident.filter fun e => e ∈ selected).card = 1 := by
  classical
  have hs : (∑ e ∈ incident, (if e ∈ selected then (-1 : ℤ) else 1)) =
      ∑ e ∈ incident, (1 - 2 * (if e ∈ selected then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> norm_num
  rw [hs, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  omega

/-- Flipping one quarter turn by two makes any even total exponent vanish modulo four. -/
theorem adjust_quarter_turn (k : ℤ) (even : 2 ∣ k) :
    4 ∣ k ∨ 4 ∣ k - 2 := by
  omega


private theorem square_of_imaginary_coefficient (s b : ℚ) (hs : 0 < s)
    (h : (b : ℝ) * Real.sqrt (s : ℝ) = 1 ∨ (b : ℝ) * Real.sqrt (s : ℝ) = -1) :
    s = b⁻¹ ^ 2 := by
  have hmul : (b : ℝ) ^ 2 * (s : ℝ) = 1 := by
    calc
      _ = ((b : ℝ) * Real.sqrt (s : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hs.le)]
      _ = 1 := by rcases h with h | h <;> norm_num [h]
  have hrat : b ^ 2 * s = 1 := by exact_mod_cast hmul
  have hb : b ≠ 0 := by
    intro hb
    simp [hb] at hrat
  calc
    s = 1 / b ^ 2 := (eq_div_iff (pow_ne_zero _ hb)).2 (by simpa [mul_comm] using hrat)
    _ = b⁻¹ ^ 2 := by rw [inv_pow, one_div]

/-- The algebraic step of the cycle verifier. Each ratio of a class product to its
conjugate has rational real part and imaginary part in that class. The finite
Galois sign action preserves the product equation. -/
theorem quadratic_phases_are_real {G J : Type*} [Group G] [Fintype G] [Fintype J]
    (u : J → ℂˣ) (a b s : J → ℚ) (k : ℕ)
    (hs : ∀ j, 0 < s j) (hcard : Fintype.card G = 2 ^ k)
    (hnorm : ∀ j, Complex.normSq (u j : ℂ) = 1)
    (hre : ∀ j, (u j : ℂ).re = (a j : ℝ))
    (him : ∀ j, (u j : ℂ).im = (b j : ℝ) * Real.sqrt (s j : ℝ))
    (separate : ∀ i j, i ≠ j → ¬ ∃ q : ℚ, s i = q ^ 2 * s j)
    (χ : J → G →* ℤ) (injective : Function.Injective χ)
    (signs : ∀ j g, χ j g = 1 ∨ χ j g = -1)
    (conjugates : ∀ g, (∏ j, u j ^ χ j g) = 1) :
    ∀ j, (u j : ℂ) = 1 ∨ (u j : ℂ) = -1 := by
  classical
  have diagonal (j : J) : (∑ g, χ j g * χ j g) = Fintype.card G := by
    have h (g : G) : χ j g * χ j g = 1 := by
      rcases signs j g with h | h <;> simp [h]
    simp [h]
  have orth (i j : J) (hij : i ≠ j) : (∑ g, χ i g * χ j g) = 0 :=
    SparseRealizationComplexity.distinct_sign_characters _ _
      (fun h => hij (injective h)) (signs i) (signs j)
  have roots (j : J) : (u j : ℂ) = 1 ∨ (u j : ℂ) = -1 ∨
      (u j : ℂ) = Complex.I ∨ (u j : ℂ) = -Complex.I := by
    have hu : u j ^ (2 ^ k : ℕ) = 1 := by
      simpa only [zpow_natCast, hcard] using
        SparseRealizationComplexity.isolate_cycle_phase u (fun i g => χ i g)
          conjugates diagonal orth j
    have hpow : (u j : ℂ) ^ (2 ^ k : ℕ) = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun v : ℂˣ => (v : ℂ)) hu
    exact classify_fourth_root _ (fourth_root _ _ (hre j) (hnorm j) k hpow)
  have square_class (j : J) (h : (u j : ℂ) = Complex.I ∨ (u j : ℂ) = -Complex.I) :
      s j = (b j)⁻¹ ^ 2 := by
    apply square_of_imaginary_coefficient _ _ (hs j)
    rw [← him j]
    rcases h with h | h <;> simp [h]
  have total : (∏ i, (u i : ℂ)) = 1 := by
    have units_total := conjugates (1 : G)
    simp only [map_one, zpow_one] at units_total
    simpa only [Units.coe_prod, Units.val_one] using
      congrArg (fun v : ℂˣ => (v : ℂ)) units_total
  intro j
  rcases roots j with h | h | imag
  · exact Or.inl h
  · exact Or.inr h
  exfalso
  have jsq := square_class j imag
  have other (i : J) (hi : i ≠ j) : (u i : ℂ) = 1 ∨ (u i : ℂ) = -1 := by
    rcases roots i with h | h | ii
    · exact Or.inl h
    · exact Or.inr h
    exfalso
    have isq := square_class i ii
    have nz : (b i)⁻¹ ≠ 0 := by
      intro zero
      rw [zero, zero_pow (by decide : 2 ≠ 0)] at isq
      exact (hs i).ne' isq
    apply separate j i hi.symm
    refine ⟨(b j)⁻¹ / (b i)⁻¹, ?_⟩
    rw [jsq, isq, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ nz)]
  let t := Finset.univ.erase j
  have ht : (∏ i ∈ t, (u i : ℂ)) * (u j : ℂ) = 1 :=
    (Finset.prod_erase_mul _ _ (Finset.mem_univ j)).trans total
  have fixed : (starRingEnd ℂ) (∏ i ∈ t, (u i : ℂ)) = ∏ i ∈ t, (u i : ℂ) := by
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rcases other i (Finset.mem_erase.mp hi).1 with h | h <;> simp [h]
  have flip : (starRingEnd ℂ) (u j : ℂ) = -(u j : ℂ) := by
    rcases imag with h | h <;> simp [h, Complex.conj_I]
  have neg := congrArg (starRingEnd ℂ) ht
  rw [map_mul, fixed, flip, map_one, mul_neg, ht] at neg
  exact (by norm_num : (-1 : ℂ) ≠ 1) neg

/-- The class product as a complex number with two rational coefficients. -/
noncomputable def quadraticValue (s a b : ℚ) : ℂ :=
  ⟨(a : ℝ), (b : ℝ) * Real.sqrt (s : ℝ)⟩

noncomputable def quadraticRatio (s a b : ℚ) (h : quadraticValue s a b ≠ 0) : ℂˣ :=
  Units.mk0 (quadraticValue s a b / (starRingEnd ℂ) (quadraticValue s a b))
    (div_ne_zero h ((_root_.map_ne_zero (starRingEnd ℂ)).2 h))

private theorem ratio_coordinates (s a b : ℚ) (hs : 0 < s)
    (h : quadraticValue s a b ≠ 0) :
    ((quadraticRatio s a b h : ℂˣ) : ℂ).re =
        ((a ^ 2 - s * b ^ 2) / (a ^ 2 + s * b ^ 2) : ℚ) ∧
    ((quadraticRatio s a b h : ℂˣ) : ℂ).im =
        ((2 * a * b) / (a ^ 2 + s * b ^ 2) : ℚ) * Real.sqrt (s : ℝ) := by
  let r := Real.sqrt (s : ℝ)
  have r_sq : r ^ 2 = s := Real.sq_sqrt (by exact_mod_cast hs.le)
  have hh : ((b : ℝ) * r) * ((b : ℝ) * r) = (s : ℝ) * (b : ℝ) ^ 2 := by
    calc
      _ = r ^ 2 * (b : ℝ) ^ 2 := by ring
      _ = _ := by rw [r_sq]
  let v := quadraticValue s a b
  have vr : v.re = a := rfl
  have vi : v.im = (b : ℝ) * r := rfl
  have norm : Complex.normSq v = (a : ℝ) ^ 2 + s * (b : ℝ) ^ 2 := by
    rw [Complex.normSq_apply, vr, vi, hh]
    ring
  have npos : 0 < (a : ℝ) ^ 2 + s * (b : ℝ) ^ 2 := by
    rw [← norm]
    exact Complex.normSq_pos.2 h
  change (v / (starRingEnd ℂ) v).re = _ ∧ (v / (starRingEnd ℂ) v).im = _
  constructor
  · rw [Complex.div_re, Complex.conj_re, Complex.conj_im, Complex.normSq_conj,
      vr, vi, mul_neg, hh, ← add_div, norm]
    push_cast
    ring
  · rw [Complex.div_im, Complex.conj_re, Complex.conj_im, Complex.normSq_conj,
      vr, vi, ← sub_div, norm]
    push_cast
    change _ = _ / ((a : ℝ) ^ 2 + s * (b : ℝ) ^ 2) * r
    field_simp [npos.ne']
    ring

/-- Purity of the actual quadratic class products, given the finite sign action
on their ratios. -/
theorem pure_quadratic_factors_of_sign_action {G J : Type*}
    [Group G] [Fintype G] [Fintype J] (s a b : J → ℚ) (k : ℕ)
    (hs : ∀ j, 0 < s j) (hcard : Fintype.card G = 2 ^ k)
    (nonzero : ∀ j, quadraticValue (s j) (a j) (b j) ≠ 0)
    (separate : ∀ i j, i ≠ j → ¬ ∃ q : ℚ, s i = q ^ 2 * s j)
    (χ : J → G →* ℤ) (injective : Function.Injective χ)
    (signs : ∀ j g, χ j g = 1 ∨ χ j g = -1)
    (conjugates : ∀ g, (∏ j, quadraticRatio (s j) (a j) (b j) (nonzero j) ^ χ j g) = 1) :
    ∀ j, a j = 0 ∨ b j = 0 := by
  let u (j : J) := quadraticRatio (s j) (a j) (b j) (nonzero j)
  have hnorm (j : J) : Complex.normSq (u j : ℂ) = 1 := by
    simp only [u, quadraticRatio, Units.val_mk0, Complex.normSq_div, Complex.normSq_conj]
    exact div_self ((Complex.normSq_pos.2 (nonzero j)).ne')
  have coord (j : J) := ratio_coordinates (s j) (a j) (b j) (hs j) (nonzero j)
  have hreal := quadratic_phases_are_real u
    (fun j => (a j ^ 2 - s j * b j ^ 2) / (a j ^ 2 + s j * b j ^ 2))
    (fun j => (2 * a j * b j) / (a j ^ 2 + s j * b j ^ 2))
    s k hs hcard hnorm (fun j => (coord j).1) (fun j => (coord j).2)
    separate χ injective signs conjugates
  intro j
  let v := quadraticValue (s j) (a j) (b j)
  have hn : (starRingEnd ℂ) v ≠ 0 := (_root_.map_ne_zero (starRingEnd ℂ)).2 (nonzero j)
  rcases hreal j with h | h
  · right
    have h' : v = (starRingEnd ℂ) v := by
      simpa using (div_eq_iff hn).1 h
    have eq := congrArg Complex.im h'
    simp only [v, quadraticValue, Complex.conj_im] at eq
    have sqpos : Real.sqrt (s j : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast hs j)).ne'
    have zero : (b j : ℝ) * Real.sqrt (s j : ℝ) = 0 := by linarith
    exact_mod_cast (mul_eq_zero.mp zero).resolve_right sqpos
  · left
    have h' : v = -(starRingEnd ℂ) v := by
      simpa using (div_eq_iff hn).1 h
    have eq := congrArg Complex.re h'
    simp only [v, quadraticValue, Complex.neg_re, Complex.conj_re] at eq
    have zero : (a j : ℝ) = 0 := by linarith
    exact_mod_cast zero

-- Laurent, Mascarin and Telen express a nonzero scalar times the square
-- of the cycle polynomial as this product over all sign choices.
theorem cycle_product_polynomial_zero {E : Type*} [Fintype E] [DecidableEq E] (c t : E → ℂ) :
    (∏ sign : E → Bool, ((∏ e, (if sign e then c e + t e else c e - t e)) - 1)) = 0 ↔
    ∃ sign : E → Bool, (∏ e, (if sign e then c e + t e else c e - t e)) = 1 := by
  classical
  simp [Finset.prod_eq_zero_iff, sub_eq_zero]

open IntermediateField

section RootAction
variable {L : Type*} [Field L] [CharZero L] [Algebra ℚ L]

omit [CharZero L] in
private theorem automorphism_root (r : L) (q : ℚ) (hr : r ^ 2 = (q : L))
    (g : L ≃ₐ[ℚ] L) : g r = r ∨ g r = -r := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hr, map_ratCast]

private noncomputable def radicalSign (r : L) (q : ℚ) (hr : r ^ 2 = (q : L)) (hn : r ≠ 0) :
    (L ≃ₐ[ℚ] L) →* ℤˣ := by
  classical
  refine { toFun := fun g => if g r = r then 1 else -1, map_one' := ?_, map_mul' := ?_ }
  · simp
  · intro g h
    have nr : -r ≠ r := by
      intro eq
      have k : (2 : L) * r = 0 := by linear_combination -eq
      exact hn ((mul_eq_zero.mp k).resolve_left (by norm_num))
    change (if g (h r) = r then (1 : ℤˣ) else -1) =
      (if g r = r then 1 else -1) * (if h r = r then 1 else -1)
    by_cases hg : g r = r <;> by_cases hh : h r = r
    · simp [hg, hh]
    · have hh' := (automorphism_root r q hr h).resolve_left hh
      simp [hg, hh, hh', nr]
    · simp [hg, hh]
    · have hg' := (automorphism_root r q hr g).resolve_left hg
      have hh' := (automorphism_root r q hr h).resolve_left hh
      simp [hg, hh, hg', hh', nr]

private theorem radical_action (r : L) (q : ℚ) (hr : r ^ 2 = (q : L)) (hn : r ≠ 0)
    (g : L ≃ₐ[ℚ] L) :
    g r = if radicalSign r q hr hn g = 1 then r else -r := by
  classical
  by_cases hg : g r = r
  · simp [radicalSign, hg]
  · have hg' := (automorphism_root r q hr g).resolve_left hg
    have ne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [radicalSign, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hg, if_neg ne]
    exact hg'

omit [CharZero L] in
private theorem rational_of_fixed [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (x : L) (hx : ∀ g : L ≃ₐ[ℚ] L, g x = x) : ∃ q : ℚ, (q : L) = x := by
  have hfix : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) := by
    rw [IntermediateField.mem_fixedField_iff]
    intro g _
    exact hx g
  have eq : IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) = ⊥ :=
    ((IsGalois.tfae (F := ℚ) (E := L)).out 0 1).1 (by infer_instance)
  rw [eq, IntermediateField.mem_bot] at hfix
  obtain ⟨q, hq⟩ := hfix
  exact ⟨q, (map_ratCast (algebraMap ℚ L) q).symm.trans hq⟩

end RootAction

private theorem complex_radical_square (s : ℚ) (hs : 0 < s) :
    quadraticValue s 0 1 ^ 2 = -(s : ℂ) := by
  have h := Real.sq_sqrt (by exact_mod_cast hs.le : 0 ≤ (s : ℝ))
  apply Complex.ext
  · simp [pow_two, quadraticValue, Complex.mul_re]
    nlinarith
  · simp [pow_two, quadraticValue, Complex.mul_im]

/-- If the product of nonzero factors from distinct imaginary quadratic
square classes is real, each factor is purely real or purely imaginary.
The sign action is constructed on the field generated by the radicals. -/
theorem pure_quadratic_factors {J : Type*} [Fintype J] (s a b : J → ℚ)
    (hs : ∀ j, 0 < s j)
    (nonzero : ∀ j, quadraticValue (s j) (a j) (b j) ≠ 0)
    (separate : ∀ i j, i ≠ j → ¬ ∃ q : ℚ, s i = q ^ 2 * s j)
    (real_product : (∏ j, quadraticValue (s j) (a j) (b j)).im = 0) :
    ∀ j, a j = 0 ∨ b j = 0 := by
  classical
  let p (j : J) : ℚ[X] := X ^ 2 + C (s j)
  let f := ∏ j, p j
  have pn (j : J) : p j ≠ 0 := by
    intro h
    have hc := congrArg (fun t : ℚ[X] => t.coeff 2) h
    norm_num [p, coeff_add, coeff_X_pow] at hc
  have hfn : f ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => pn j)
  have root_iff (z : ℂ) : z ∈ f.rootSet ℂ ↔ ∃ j, z ^ 2 = -(s j : ℂ) := by
    rw [Polynomial.mem_rootSet, and_iff_right hfn]
    simp [f, p, Finset.prod_eq_zero_iff, add_eq_zero_iff_eq_neg]
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (f.rootSet ℂ)
  letI : f.IsSplittingField ℚ K := IntermediateField.adjoin_rootSet_isSplittingField
    (IsAlgClosed.splits_codomain f)
  letI : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K f
  letI : Normal ℚ K := Normal.of_isSplittingField f
  letI : IsGalois ℚ K := ⟨⟩
  let r (j : J) : K := ⟨quadraticValue (s j) 0 1,
    IntermediateField.subset_adjoin _ _ ((root_iff _).2 ⟨j, complex_radical_square _ (hs j)⟩)⟩
  have hr (j : J) : r j ^ 2 = ((-s j : ℚ) : K) := by
    apply K.val.injective
    simpa [r] using complex_radical_square (s j) (hs j)
  have hn (j : J) : r j ≠ 0 := by
    intro h
    have z := hr j
    rw [h, zero_pow (by decide : 2 ≠ 0), Rat.cast_neg, zero_eq_neg, Rat.cast_eq_zero] at z
    exact (hs j).ne' z
  let G := K ≃ₐ[ℚ] K
  let C (j : J) : G →* ℤˣ := radicalSign (r j) (-(s j)) (hr j) (hn j)
  let act : G →* (J → ℤˣ) :=
    { toFun := fun g j => C j g
      map_one' := funext (fun j => map_one (C j))
      map_mul' := fun g h => funext (fun j => map_mul (C j) g h) }
  have action (j : J) (g : G) : g (r j) = if C j g = 1 then r j else -r j :=
    radical_action (r j) (-(s j)) (hr j) (hn j) g
  have faithful : Function.Injective act := by
    intro g h eq
    suffices eq' : g.toAlgHom = h.toAlgHom from AlgEquiv.ext (fun x => congrArg (fun f : K →ₐ[ℚ] K => f x) eq')
    apply IntermediateField.adjoin_algHom_ext ℚ
    intro x hx
    obtain ⟨j, hj⟩ := (root_iff x).1 hx
    have hhj := complex_radical_square (s j) (hs j)
    have hx' : (⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩ : K) = r j ∨
        (⟨x, IntermediateField.subset_adjoin ℚ _ hx⟩ : K) = -r j := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      apply K.val.injective
      exact hj.trans hhj.symm
    have eqC : C j g = C j h := congrFun eq j
    have eqR : g (r j) = h (r j) := by rw [action j g, action j h, eqC]
    change g _ = h _
    rcases hx' with hx' | hx' <;> simp [hx', eqR]
  letI : Fintype G := inferInstanceAs (Fintype (K ≃ₐ[ℚ] K))
  have hcard := Subgroup.card_dvd_of_injective act faithful
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_units_int] at hcard
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hcard
  let χ (j : J) : G →* ℤ := (Units.coeHom ℤ).comp (C j)
  have signs (j : J) (g : G) : χ j g = 1 ∨ χ j g = -1 := by
    rcases Int.units_eq_one_or (C j g) with h | h <;> simp [χ, h]
  have injective : Function.Injective χ := by
    intro i j eq
    by_contra hne
    have eqC (g : G) : C i g = C j g := Units.ext (congrArg (fun f : G →* ℤ => f g) eq)
    have fixed (g : G) : g (r i / r j) = r i / r j := by
      rw [map_div₀ g, action i g, action j g, eqC g]
      by_cases h : C j g = 1 <;> simp [h]
    obtain ⟨w, hw⟩ := rational_of_fixed _ fixed
    have eqR := (eq_div_iff (hn j)).1 hw
    have eqPow := congrArg (fun x : K => x ^ 2) eqR
    change ((w : K) * r j) ^ 2 = (r i) ^ 2 at eqPow
    rw [mul_pow, hr i, hr j, ← Rat.cast_pow, ← Rat.cast_mul] at eqPow
    have hq : w ^ 2 * -s j = -s i := Rat.cast_injective eqPow
    apply separate i j hne
    exact ⟨w, by linear_combination -hq.symm⟩
  let u (j : J) : K := (a j : K) + (b j : K) * r j
  let v (j : J) : K := (a j : K) - (b j : K) * r j
  have u_coe (j : J) : K.val (u j) = quadraticValue (s j) (a j) (b j) := by
    apply Complex.ext <;> simp [u, r, quadraticValue, Complex.mul_re, Complex.mul_im]
  have v_coe (j : J) : K.val (v j) = (starRingEnd ℂ) (quadraticValue (s j) (a j) (b j)) := by
    apply Complex.ext <;> simp [v, r, quadraticValue, Complex.mul_re, Complex.mul_im]
  have vn (j : J) : v j ≠ 0 := by
    have hh : K.val (v j) ≠ 0 := by
      rw [v_coe]
      exact (_root_.map_ne_zero (starRingEnd ℂ)).2 (nonzero j)
    exact (_root_.map_ne_zero K.val).1 hh
  have prod_eq : (∏ j, u j) = ∏ j, v j := by
    apply K.val.injective
    change K.val (∏ j, u j) = K.val (∏ j, v j)
    rw [map_prod K.val u, map_prod K.val v]
    simp only [u_coe, v_coe]
    rw [← map_prod]
    exact (Complex.conj_eq_iff_im.2 real_product).symm
  have total : (∏ j, u j / v j) = 1 := by
    rw [Finset.prod_div_distrib, prod_eq, div_self (Finset.prod_ne_zero_iff.2 fun j _ => vn j)]
  have conj_eq (g : G) : (∏ j, quadraticRatio (s j) (a j) (b j) (nonzero j) ^ χ j g) = 1 := by
    apply Units.ext
    simp only [Units.coe_prod, Units.val_one, Units.val_zpow_eq_zpow_val, quadraticRatio,
      Units.val_mk0]
    have term (j : J) : (quadraticValue (s j) (a j) (b j) /
        (starRingEnd ℂ) (quadraticValue (s j) (a j) (b j))) ^ χ j g =
        K.val (g (u j / v j)) := by
      rcases Int.units_eq_one_or (C j g) with h | h
      · have ep : χ j g = 1 := by simp [χ, h]
        have gu : g (u j) = u j := by simp [u, action, h]
        have gv : g (v j) = v j := by simp [v, action, h]
        rw [ep, zpow_one, map_div₀ g, gu, gv, map_div₀ K.val, u_coe, v_coe]
      · have ep : χ j g = -1 := by simp [χ, h]
        have ne : (-1 : ℤˣ) ≠ 1 := by decide
        have gu : g (u j) = v j := by simp [u, v, action, h, ne, sub_eq_add_neg]
        have gv : g (v j) = u j := by simp [v, u, action, h, ne]
        rw [ep, zpow_neg_one, inv_div, map_div₀ g, gu, gv, map_div₀ K.val, u_coe, v_coe]
    simp_rw [term]
    rw [← map_prod, ← map_prod, total, map_one, map_one]
  exact pure_quadratic_factors_of_sign_action s a b k hs hk nonzero separate χ injective signs conj_eq

end RankTwoPSDCompletion
