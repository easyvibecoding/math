import Mathlib

/-!
The finite-probability part of the basis-count bound for real KS sets.
The sphere-area bounds for the sampling law are supplied separately in the paper.
-/

open scoped BigOperators
open Finset MeasureTheory Set

namespace RealKSBasisBound

theorem budget_for_nine (n e b c : ℕ)
    (hn : n ≤ 3 * b) (hb : b ≤ 9)
    (he : 20 * e ≤ n * (n + 29))
    (hc₁ : c ≤ e + 3 * b)
    (hc₂ : (c : ℤ) ≤ e + 4 * (3 * (b : ℤ) - n)) :
    c ≤ 76 := by
  by_cases hs : n ≤ 20
  · have hmul : n * (n + 29) ≤ 20 * (20 + 29) := by gcongr
    omega
  · have hn₂ : n ≤ 27 := by omega
    have hlo : 21 ≤ (n : ℤ) := by exact_mod_cast (show 21 ≤ n by omega)
    have hhi : (n : ℤ) ≤ 30 := by exact_mod_cast (show n ≤ 30 by omega)
    have hh : 0 ≤ ((n : ℤ) - 21) * (30 - n) :=
      mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    have he' : 20 * (e : ℤ) ≤ n * ((n : ℤ) + 29) := by exact_mod_cast he
    have hb' : (b : ℤ) ≤ 9 := by exact_mod_cast hb
    have hc' : 20 * (c : ℤ) ≤ 1530 := by nlinarith
    omega

theorem pair_probability_arithmetic :
    (4 * (1 / 25 : ℝ) * (1 / 5)) /
      (3 * 3 * (24 / 25) * (99 / 100)) < 3 / 800 := by
  norm_num

theorem cap_probability_arithmetic : 3 * Real.sqrt (12 / 25) - 2 < (79 / 1000 : ℝ) := by
  have hs := Real.sq_sqrt (show 0 ≤ (12 / 25 : ℝ) by norm_num)
  have ht : Real.sqrt (12 / 25) < (693 / 1000 : ℝ) := by
    by_contra! hn
    nlinarith [mul_nonneg (sub_nonneg.mpr hn)
      (show 0 ≤ Real.sqrt (12 / 25) + (693 / 1000 : ℝ) by positivity)]
  linarith

private theorem arcsin_bound {x : ℝ} (hx : 0 ≤ x) (hupper : x ≤ 1 / 25) :
    Real.arcsin x ≤ x / (99 / 100) := by
  let f (u : ℝ) := u / (99 / 100) - Real.arcsin u
  have derivF (u : ℝ) (hu : u ∈ interior (Icc (0 : ℝ) (1 / 25))) :
      HasDerivAt f (1 / (99 / 100) - 1 / Real.sqrt (1 - u ^ 2)) u := by
    rw [interior_Icc] at hu
    have h₁ : u ≠ -1 := by linarith [hu.1]
    have h₂ : u ≠ 1 := by linarith [hu.2]
    exact (((hasDerivAt_id u).div_const _).sub (Real.hasDerivAt_arcsin h₁ h₂))
  have hmono : MonotoneOn f (Icc 0 (1 / 25)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact ((continuous_id.div_const _).sub Real.continuous_arcsin).continuousOn
    · intro u hu
      exact (derivF u hu).differentiableAt.differentiableWithinAt
    · intro u hu
      have hder := derivF u hu
      rw [interior_Icc] at hu
      have hs : (99 / 100 : ℝ) ≤ Real.sqrt (1 - u ^ 2) := by
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : u ≤ 1 / 25 := hu.2.le
        have husq : u ^ 2 ≤ (1 / 25 : ℝ) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hu1) (show 0 ≤ u + 1 / 25 by positivity)]
        have hpos : 0 ≤ 1 - u ^ 2 := by linarith
        have hsq := Real.sq_sqrt hpos
        by_contra! hsmall
        nlinarith [Real.sqrt_nonneg (1 - u ^ 2),
          mul_pos (sub_pos.mpr hsmall)
            (show 0 < Real.sqrt (1 - u ^ 2) + 99 / 100 by positivity)]
      rw [hder.deriv, sub_nonneg]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have h := hmono (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 25) by norm_num)
    (show x ∈ Set.Icc 0 (1 / 25) from ⟨hx, hupper⟩) hx
  simpa [f, sub_nonneg] using h

/-- The integral obtained from azimuth and height on the unit sphere. -/
theorem spherical_pair_integral_bound :
    (2 / Real.pi) * (∫ u in (0 : ℝ)..(1 / 5),
      Real.arcsin (((1 / 25 : ℝ) - u ^ 2) / (1 - u ^ 2))) < 3 / 800 := by
  let f (u : ℝ) := Real.arcsin (((1 / 25 : ℝ) - u ^ 2) / (1 - u ^ 2))
  let g (u : ℝ) := ((1 / 25 : ℝ) - u ^ 2) / ((24 / 25) * (99 / 100))
  have a_le_b : (0 : ℝ) ≤ 1 / 5 := by norm_num
  have box (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 5)) : u ^ 2 ≤ 1 / 25 := by
    nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2), hu.2]
  have fn : ContinuousOn f (Icc 0 (1 / 5)) := by
    refine Real.continuous_arcsin.comp_continuousOn
      (((continuous_const.sub (continuous_id.pow 2)).continuousOn).div
        ((continuous_const.sub (continuous_id.pow 2)).continuousOn) ?_)
    intro u hu
    change (1 : ℝ) - u ^ 2 ≠ 0
    linarith [box u hu]
  have gn : Continuous g :=
    (continuous_const.sub (continuous_id.pow 2)).div_const _
  have compare (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 5)) : f u ≤ g u := by
    have hsq := box u hu
    have hden : 0 < 1 - u ^ 2 := by linarith
    have htop : 0 ≤ (1 / 25 : ℝ) - u ^ 2 := sub_nonneg.mpr hsq
    have hsmall : ((1 / 25 : ℝ) - u ^ 2) / (1 - u ^ 2) ≤ 1 / 25 := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg u]
    apply (arcsin_bound (div_nonneg htop hden.le) hsmall).trans
    dsimp [g]
    rw [div_div]
    apply div_le_div_of_nonneg_left htop (by norm_num)
    gcongr
    linarith
  have hInt : (∫ u in (0 : ℝ)..(1 / 5), f u) ≤ ∫ u in (0 : ℝ)..(1 / 5), g u := by
    exact intervalIntegral.integral_mono_on a_le_b
      (fn.intervalIntegrable_of_Icc a_le_b) (gn.intervalIntegrable _ _) compare
  have integralG : (∫ u in (0 : ℝ)..(1 / 5), g u) = 5 / 891 := by
    dsimp [g]
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (f := fun _ : ℝ ↦ (1 / 25 : ℝ)) (g := fun u : ℝ ↦ u ^ 2)
      (continuous_const.intervalIntegrable _ _) ((continuous_id.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  have hpi : (2 : ℝ) / Real.pi ≤ 2 / 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_three.le
  change (2 / Real.pi) * (∫ u in (0 : ℝ)..(1 / 5), f u) < 3 / 800
  calc
    _ ≤ (2 / Real.pi) * (∫ u in (0 : ℝ)..(1 / 5), g u) :=
      mul_le_mul_of_nonneg_left hInt (by positivity)
    _ ≤ (2 / 3) * (5 / 891) := by
      rw [integralG]
      exact mul_le_mul_of_nonneg_right hpi (by norm_num)
    _ < _ := by norm_num

section Counts

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edge_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (common_unique : ∀ u v x y : V, u ≠ v →
      G.Adj u x → G.Adj v x → G.Adj u y → G.Adj v y → x = y) :
    20 * G.edgeFinset.card ≤ Fintype.card V * (Fintype.card V + 29) := by
  classical
  let pairs (v : V) := (G.neighborFinset v).offDiag
  have contains (v : V) : pairs v ⊆ (Finset.univ : Finset V).offDiag :=
    Finset.offDiag_mono (Finset.subset_univ _)
  have disjoint : (Finset.univ : Finset V).toSet.PairwiseDisjoint pairs := by
    intro x _hx y _hy hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hc, hd, _⟩ := Finset.mem_offDiag.mp hq
    simp only [SimpleGraph.mem_neighborFinset] at ha hb hc hd
    exact hne (common_unique p.1 p.2 x y hab ha.symm hb.symm hc.symm hd.symm)
  have hcount : ∑ v, (pairs v).card ≤ Fintype.card V * Fintype.card V - Fintype.card V := by
    rw [← Finset.card_biUnion disjoint]
    simpa only [Finset.offDiag_card, Finset.card_univ] using
      Finset.card_le_card (Finset.biUnion_subset.mpr (fun v _ ↦ contains v))
  have degree_lower (v : V) :
      10 * (G.degree v : ℤ) - 30 ≤ ((pairs v).card : ℤ) := by
    let d := G.degree v
    have hnat : d ≤ d * d := Nat.le_mul_self d
    have hcard : ((pairs v).card : ℤ) = (d : ℤ) ^ 2 - d := by
      dsimp [pairs]
      rw [Finset.offDiag_card, SimpleGraph.card_neighborFinset_eq_degree,
        Int.ofNat_sub hnat, Nat.cast_mul, pow_two]
    rw [hcard]
    by_cases hl : d ≤ 5
    · have hl' : (d : ℤ) ≤ 5 := by exact_mod_cast hl
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (d : ℤ) - 5 ≤ 0 by linarith)
        (show (d : ℤ) - 6 ≤ 0 by linarith)]
    · have hh : 6 ≤ (d : ℤ) := by exact_mod_cast (show 6 ≤ d by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 5 ≤ (d : ℤ) by linarith))
        (sub_nonneg.mpr hh)]
  have hall := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ degree_lower v)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul,
    Nat.cast_ofNat] at hall
  have hn : Fintype.card V ≤ Fintype.card V * Fintype.card V :=
    Nat.le_mul_self _
  have hcount' : ((∑ v, (pairs v).card : ℕ) : ℤ) ≤
      (Fintype.card V : ℤ) * Fintype.card V - Fintype.card V := by
    have h := Int.ofNat_le.mpr hcount
    rwa [Int.ofNat_sub hn, Nat.cast_mul] at h
  have hresult : 20 * (G.edgeFinset.card : ℤ) ≤
      Fintype.card V * ((Fintype.card V : ℤ) + 29) := by nlinarith
  exact_mod_cast hresult

omit [DecidableEq V] in
theorem shared_incidence_bound (multiplicity : V → ℕ) (b : ℕ)
    (covered : ∀ v, 1 ≤ multiplicity v)
    (incidences : ∑ v, multiplicity v = 3 * b) :
    (∑ v, (if 2 ≤ multiplicity v then multiplicity v else 0) : ℤ) ≤
      2 * (3 * (b : ℤ) - Fintype.card V) := by
  classical
  have hv (v : V) :
      (↑(if 2 ≤ multiplicity v then multiplicity v else 0) : ℤ) ≤
        2 * ((multiplicity v : ℤ) - 1) := by
    have hv' := covered v
    split_ifs <;> omega
  have hi : ∑ v, (multiplicity v : ℤ) = 3 * (b : ℤ) := by exact_mod_cast incidences
  have h := Finset.sum_le_sum (s := (univ : Finset V)) (fun v _ ↦ hv v)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, hi] at h
  simpa using h

end Counts

theorem projection_comparison (a b x₁ x₂ y₁ y₂ z : ℝ)
    (hx : a ^ 2 + x₁ ^ 2 + x₂ ^ 2 = 1)
    (hy : b ^ 2 + y₁ ^ 2 + y₂ ^ 2 = 1)
    (horth : a * b + x₁ * y₁ + x₂ * y₂ = 0)
    (hdet : x₁ * y₂ - x₂ * y₁ ≠ 0)
    (hmate : b ^ 2 + z ^ 2 = 1) : a ^ 2 < z ^ 2 := by
  have hdot : x₁ * y₁ + x₂ * y₂ = -(a * b) := by linarith
  have hident : (x₁ * y₁ + x₂ * y₂) ^ 2 + (x₁ * y₂ - x₂ * y₁) ^ 2 =
      (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by ring
  have hx' : x₁ ^ 2 + x₂ ^ 2 = 1 - a ^ 2 := by linarith
  have hy' : y₁ ^ 2 + y₂ ^ 2 = 1 - b ^ 2 := by linarith
  rw [hdot, hx', hy'] at hident
  nlinarith [sq_pos_of_ne_zero hdet]

section Colouring

variable {V Ω : Type*} [DecidableEq V]

def High (score : Ω → V → ℝ) (ω : Ω) (v : V) : Prop :=
  (12 / 25 : ℝ) < score ω v

def Miss (score : Ω → V → ℝ) (B : Finset V) : Set Ω :=
  {ω | ∀ v ∈ B, ¬ High score ω v}

def Both (score : Ω → V → ℝ) (e : V × V) : Set Ω :=
  {ω | High score ω e.1 ∧ High score ω e.2}

def Colouring (basis : Finset (Finset V)) (edges : Finset (V × V))
    (selected : V → Prop) : Prop :=
  (∀ B ∈ basis, ∃! v, v ∈ B ∧ selected v) ∧
  (∀ e ∈ edges, ¬ (selected e.1 ∧ selected e.2))

def Private (basis : Finset (Finset V)) (B : Finset V) (v : V) : Prop :=
  ∀ C ∈ basis, v ∈ C → C = B

theorem colouring_of_good_direction
    (basis : Finset (Finset V)) (edges checks : Finset (V × V))
    (score : Ω → V → ℝ) (ω : Ω)
    (complete : ∀ B ∈ basis, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      (u, v) ∈ edges ∨ (v, u) ∈ edges)
    (skip : ∀ e ∈ edges, e ∉ checks →
      ∃ B ∈ basis, Private basis B e.1 ∧ Private basis B e.2)
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (covered : ∀ B ∈ basis, ω ∉ Miss score B)
    (safe : ∀ e ∈ checks, ω ∉ Both score e) :
    ∃ selected, Colouring basis edges selected := by
  classical
  have existsPick (B : {B // B ∈ basis}) :
      ∃ v ∈ B.val, High score ω v := by
    simpa only [Miss, Set.mem_setOf_eq, not_forall, not_not, exists_prop]
      using covered B.val B.property
  let pick (B : {B // B ∈ basis}) : V := Classical.choose (existsPick B)
  have hp (B : {B // B ∈ basis}) : pick B ∈ B.val ∧ High score ω (pick B) :=
    Classical.choose_spec (existsPick B)
  let selected (v : V) : Prop := ∃ B : {B // B ∈ basis}, pick B = v
  have independent : ∀ e ∈ edges, ¬ (selected e.1 ∧ selected e.2) := by
    intro e he h
    rcases h with ⟨⟨B, hB⟩, ⟨C, hC⟩⟩
    by_cases hcheck : e ∈ checks
    · apply safe e hcheck
      exact ⟨hB ▸ (hp B).2, hC ▸ (hp C).2⟩
    · obtain ⟨D, _, hpB, hpC⟩ := skip e he hcheck
      have hEq : B = C := Subtype.ext <|
        (hpB B.val B.property (hB ▸ (hp B).1)).trans
          (hpC C.val C.property (hC ▸ (hp C).1)).symm
      exact loopless e he (hB.symm.trans ((congrArg pick hEq).trans hC))
  refine ⟨selected, ?_, independent⟩
  intro B hB
  refine ⟨pick ⟨B, hB⟩, ⟨(hp ⟨B, hB⟩).1, ⟨⟨B, hB⟩, rfl⟩⟩, ?_⟩
  intro v hv
  by_contra! hv'
  rcases complete B hB v hv.1 (pick ⟨B, hB⟩) (hp ⟨B, hB⟩).1 hv' with h | h
  · exact independent (v, pick ⟨B, hB⟩) h ⟨hv.2, ⟨⟨B, hB⟩, rfl⟩⟩
  · exact independent (pick ⟨B, hB⟩, v) h ⟨⟨⟨B, hB⟩, rfl⟩, hv.2⟩

variable [MeasurableSpace Ω]

theorem nine_basis_colouring
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (basis : Finset (Finset V)) (edges checks : Finset (V × V))
    (score : Ω → V → ℝ)
    (complete : ∀ B ∈ basis, ∀ u ∈ B, ∀ v ∈ B, u ≠ v →
      (u, v) ∈ edges ∨ (v, u) ∈ edges)
    (skip : ∀ e ∈ edges, e ∉ checks →
      ∃ B ∈ basis, Private basis B e.1 ∧ Private basis B e.2)
    (loopless : ∀ e ∈ edges, e.1 ≠ e.2)
    (hb : basis.card ≤ 9)
    (hc : 3 * basis.card + checks.card ≤ 76)
    (miss_bound : ∀ B ∈ basis, μ.real (Miss score B) ≤ 79 / 1000 + 3 * (3 / 800))
    (pair_bound : ∀ e ∈ checks, μ.real (Both score e) ≤ 3 / 800) :
    ∃ selected, Colouring basis edges selected := by
  classical
  let U := ⋃ B ∈ basis, Miss score B
  let W := ⋃ e ∈ checks, Both score e
  have hU : μ.real U ≤ (basis.card : ℝ) * (79 / 1000 + 3 * (3 / 800)) := by
    calc
      _ ≤ ∑ B ∈ basis, μ.real (Miss score B) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _B ∈ basis, (79 / 1000 + 3 * (3 / 800) : ℝ) :=
        Finset.sum_le_sum miss_bound
      _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]
  have hW : μ.real W ≤ (checks.card : ℝ) * (3 / 800) := by
    calc
      _ ≤ ∑ e ∈ checks, μ.real (Both score e) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _e ∈ checks, (3 / 800 : ℝ) := Finset.sum_le_sum pair_bound
      _ = _ := by simp
  have hb' : (basis.card : ℝ) ≤ 9 := by exact_mod_cast hb
  have hc' : 3 * (basis.card : ℝ) + checks.card ≤ 76 := by exact_mod_cast hc
  have hbad : μ.real (U ∪ W) ≤ 249 / 250 := by
    linarith [measureReal_union_le (μ := μ) U W]
  have hproper : U ∪ W ≠ univ := by
    intro h
    rw [h, measureReal_univ_eq_one] at hbad
    norm_num at hbad
  have hex : ∃ ω, ω ∉ U ∪ W := by
    by_contra! hall
    exact hproper (Set.eq_univ_of_forall hall)
  obtain ⟨ω, hω⟩ := hex
  apply colouring_of_good_direction basis edges checks score ω complete skip loopless
  · intro B hB hmiss
    exact hω (Or.inl <| mem_iUnion₂_of_mem hB hmiss)
  · intro e he hboth
    exact hω (Or.inr <| mem_iUnion₂_of_mem he hboth)

end Colouring

#print axioms budget_for_nine
#print axioms edge_bound
#print axioms shared_incidence_bound
#print axioms spherical_pair_integral_bound
#print axioms projection_comparison
#print axioms nine_basis_colouring

end RealKSBasisBound
