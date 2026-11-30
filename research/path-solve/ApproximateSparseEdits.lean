import PhysicalAffine
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Topology.Order.DenselyOrdered

namespace ApproximateSparseEdits

open Matrix SparseEditReduction
open scoped Matrix BigOperators

/-- The pair-strength coordinates are s/(1+s) and t/(1+t). -/
noncomputable def pairVoltage (r p q : ℝ) : ℝ :=
  (1 - r^2*p*q) / (1+p+q-(2*r+r^2)*p*q)

noncomputable def relativeDeviation (r p q : ℝ) : ℝ :=
  pairVoltage r p q * (1+p+q) - 1

private theorem denominator_pos {r p q : ℝ} (hr : |r| ≤ 1)
    (hp : p ∈ Set.Ico 0 1) (hq : q ∈ Set.Ico 0 1) :
    0 < 1+p+q-(2*r+r^2)*p*q := by
  have ⟨lo,hi⟩ := abs_le.mp hr
  have h0 : 0 ≤ p*q := mul_nonneg hp.1 hq.1
  have h1 : 2*r+r^2 ≤ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 3+r by linarith)]
  have base : 0 < 1+p+q-3*p*q := by
    nlinarith [mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr hq.2),
      mul_nonneg hp.1 (sub_nonneg.mpr hq.2.le), mul_nonneg hq.1 (sub_nonneg.mpr hp.2.le)]
  nlinarith [mul_le_mul_of_nonneg_right h1 h0]

private theorem twice_gap {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Icc 0 1) :
    2*p*q*(2-p-q) ≤ 1+p+q-3*p*q := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2),
    mul_nonneg hp.1 (sq_nonneg (1-q)), mul_nonneg hq.1 (sq_nonneg (1-p))]

private theorem factor_bound {r p q : ℝ} (hr : |r| ≤ 1)
    (hp : p ∈ Set.Ico 0 1) (hq : q ∈ Set.Ico 0 1) :
    ∃ L : ℝ, relativeDeviation r p q = r*L ∧ 0 ≤ L ∧ L ≤ 2/(3+r) := by
  have hd := denominator_pos hr hp hq
  have ⟨lo,hi⟩ := abs_le.mp hr
  have hr3 : 0 < 3+r := by linarith
  have hpq : 0 ≤ p*q := mul_nonneg hp.1 hq.1
  have hn : 0 ≤ p*q*(2-p-q) := mul_nonneg hpq (by linarith [hp.2,hq.2])
  let L := p*q*(2-r*(p+q))/(1+p+q-(2*r+r^2)*p*q)
  refine ⟨L, ?_, ?_, ?_⟩
  · unfold relativeDeviation pairVoltage L
    field_simp [hd.ne']
    ring
  · have npm : 0 ≤ p+q := add_nonneg hp.1 hq.1
    exact div_nonneg (mul_nonneg hpq (by nlinarith [mul_le_mul_of_nonneg_right hi npm, hp.2, hq.2])) hd.le
  · change p*q*(2-r*(p+q))/(1+p+q-(2*r+r^2)*p*q) ≤ 2/(3+r)
    rw [div_le_div_iff₀ hd hr3]
    have hgap := twice_gap ⟨hp.1,hp.2.le⟩ ⟨hq.1,hq.2.le⟩
    have hb : r*(3+r) ≤ 4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 4+r by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hb hn]

private theorem diagonal_deviation {r p : ℝ} (hr : |r| ≤ 1) (hp : p ∈ Set.Ico 0 1) :
    relativeDeviation r p p = 2*r*p^2/(1+(2+r)*p) := by
  have hd := denominator_pos hr hp hp
  have ⟨lo,hi⟩ := abs_le.mp hr
  have hpos : 0 < 1+(2+r)*p := by nlinarith [mul_nonneg (show 0 ≤ 2+r by linarith) hp.1]
  unfold relativeDeviation pairVoltage
  field_simp [hd.ne', hpos.ne']
  ring

/-- The worst signed deviation is reached as both strengths go to infinity.
This gives the exact asymmetric angular window for a calibrated pair. -/
theorem uniform_pair_error_iff {r ε : ℝ} (hr : |r| ≤ 1) (he : ε ∈ Set.Ico 0 2) :
    (∀ p q, p ∈ Set.Ico 0 1 → q ∈ Set.Ico 0 1 → |relativeDeviation r p q| ≤ ε) ↔
      -(3*ε)/(2+ε) ≤ r ∧ r ≤ (3*ε)/(2-ε) := by
  have ⟨lo,hi⟩ := abs_le.mp hr
  have hr3 : 0 < 3+r := by linarith
  have hplus : 0 < 2+ε := by linarith [he.1]
  have hminus : 0 < 2-ε := by linarith [he.2]
  have window : |2*r/(3+r)| ≤ ε ↔ -(3*ε)/(2+ε) ≤ r ∧ r ≤ (3*ε)/(2-ε) := by
    rw [abs_le, le_div_iff₀ hr3, div_le_iff₀ hr3, div_le_iff₀ hplus, le_div_iff₀ hminus]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← window]
  constructor
  · intro uniform
    let S : Set ℝ := {p | -ε*(1+(2+r)*p) ≤ 2*r*p^2 ∧ 2*r*p^2 ≤ ε*(1+(2+r)*p)}
    have closed : IsClosed S := by
      change IsClosed ({p : ℝ | -ε*(1+(2+r)*p) ≤ 2*r*p^2} ∩ {p : ℝ | 2*r*p^2 ≤ ε*(1+(2+r)*p)})
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop))
    have incl : Set.Ico (0:ℝ) 1 ⊆ S := by
      intro p hp
      have hpos : 0 < 1+(2+r)*p := by nlinarith [mul_nonneg (show 0 ≤ 2+r by linarith) hp.1]
      specialize uniform p p hp hp
      rw [diagonal_deviation hr hp, abs_le, le_div_iff₀ hpos, div_le_iff₀ hpos] at uniform
      exact uniform
    have one : (1:ℝ) ∈ closure (Set.Ico (0:ℝ) 1) := by rw [closure_Ico zero_ne_one]; simp
    have bound : 1 ∈ S := closure_minimal incl closed one
    change -ε*(1+(2+r)*1) ≤ 2*r*1^2 ∧ 2*r*1^2 ≤ ε*(1+(2+r)*1) at bound
    rw [abs_le, le_div_iff₀ hr3, div_le_iff₀ hr3]
    rw [show 1+(2+r)*1 = 3+r by ring] at bound
    simpa only [one_pow, mul_one] using bound
  · intro h p q hp hq
    obtain ⟨L,eq,n,b⟩ := factor_bound hr hp hq
    rw [eq, abs_mul, abs_of_nonneg n]
    exact (mul_le_mul_of_nonneg_left b (abs_nonneg r)).trans
      (by simpa [abs_div,abs_of_pos hr3,abs_mul,mul_div_assoc,mul_comm] using h)

section ActualResponse

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- Calibrated leaf columns have port overlap one, squared norm two and
inner product 1+r. The algebraic pair voltage is their actual solve. -/
theorem calibrated_pair_voltage (h v w : N → ℝ) {r s t : ℝ}
    (hh : h ⬝ᵥ h = 1) (hv : h ⬝ᵥ v = 1) (hw : h ⬝ᵥ w = 1)
    (vv : v ⬝ᵥ v = 2) (ww : w ⬝ᵥ w = 2) (vw : v ⬝ᵥ w = 1+r)
    (hr : |r| ≤ 1) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    PhysicalAffine.voltage (pencil (editMatrices (![v,w] : Fin 2 → N → ℝ))
      Finset.univ (![s,t] : Fin 2 → ℝ)) h = pairVoltage r (s/(1+s)) (t/(1+t)) := by
  let M := pencil (editMatrices (![v,w] : Fin 2 → N → ℝ)) Finset.univ (![s,t] : Fin 2 → ℝ)
  let D := 1+2*s+2*t+(4-(1+r)^2)*s*t
  have ⟨lo,hi⟩ := abs_le.mp hr
  have hn : 0 ≤ 4-(1+r)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 3+r by linarith)]
  have dpos : 0 < D := by dsimp [D]; positivity
  let a := s*(1+(1-r)*t)/D
  let b := t*(1+(1-r)*s)/D
  let y := h - a • v - b • w
  have vdot : v ⬝ᵥ y = 1-2*a-(1+r)*b := by
    simp [y,dotProduct_sub,dotProduct_smul,(dotProduct_comm v h).trans hv,vv,vw]
    ring
  have wdot : w ⬝ᵥ y = 1-(1+r)*a-2*b := by
    simp [y,dotProduct_sub,dotProduct_smul,(dotProduct_comm w h).trans hw,ww,
      (dotProduct_comm w v).trans vw]
    ring
  have ay : s*(v ⬝ᵥ y) = a := by
    rw [vdot]
    dsimp [a,b,D]
    field_simp [show 1+2*s+2*t+(4-(1+r)^2)*s*t ≠ 0 from dpos.ne']
    left
    ring
  have by' : t*(w ⬝ᵥ y) = b := by
    rw [wdot]
    dsimp [a,b,D]
    field_simp [show 1+2*s+2*t+(4-(1+r)^2)*s*t ≠ 0 from dpos.ne']
    left
    ring
  have solve : M *ᵥ y = h := by
    rw [show M = pencil (editMatrices (![v,w] : Fin 2 → N → ℝ)) Finset.univ (![s,t] : Fin 2 → ℝ) from rfl,
      pencil_mulVec]
    simp only [PatchTemplates.shifted, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ay, by']
    dsimp [y]
    abel
  have regular : IsUnit M.det :=
    positive_pencil _ _ _ (by intro i _; fin_cases i <;> assumption)
  have exactSolve : M⁻¹ *ᵥ h = y := by
    rw [← solve, mulVec_mulVec, M.nonsing_inv_mul regular, one_mulVec]
  change h ⬝ᵥ (M⁻¹ *ᵥ h) = _
  rw [exactSolve]
  simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hh, hv, hw, mul_one]
  unfold pairVoltage
  have ds : 1+s ≠ 0 := by positivity
  have dt : 1+t ≠ 0 := by positivity
  have den : 1+s/(1+s)+t/(1+t)-(2*r+r^2)*(s/(1+s))*(t/(1+t)) = D/((1+s)*(1+t)) := by
    dsimp [D]
    field_simp [ds,dt]
    ring
  have num : 1-r^2*(s/(1+s))*(t/(1+t)) = ((1+s)*(1+t)-r^2*s*t)/((1+s)*(1+t)) := by
    field_simp [ds,dt]
  rw [num,den]
  dsimp only [a,b]
  have proof : 1 - (s*(1+(1-r)*t))/D - (t*(1+(1-r)*s))/D =
      ((1+s)*(1+t)-r^2*s*t)/D := by
    field_simp [dpos.ne']
    dsimp [D]
    ring
  rw [proof]
  field_simp [ds,dt,dpos.ne']


end ActualResponse

section Budget

variable {V I : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]

/-- A finite intersection of kernels is determined by at most one selected
constraint for each dimension it removes. -/
theorem subfamily_intersection (K : I → Submodule ℝ V) (s : Finset I) :
    ∃ u ⊆ s, u.inf K = s.inf K ∧ u.card + Module.finrank ℝ ↥(s.inf K) ≤ Module.finrank ℝ V := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, Finset.Subset.rfl, rfl, by simp⟩
  | @insert i s ni ih =>
    obtain ⟨u,sub,eq,dim⟩ := ih
    rw [Finset.inf_insert]
    by_cases same : K i ⊓ s.inf K = s.inf K
    · exact ⟨u, sub.trans (Finset.subset_insert i s), eq.trans same.symm, by rw [same]; exact dim⟩
    · refine ⟨insert i u, Finset.insert_subset_insert i sub, ?_, ?_⟩
      · rw [Finset.inf_insert,eq]
      · rw [Finset.card_insert_of_not_mem (fun h => ni (sub h))]
        have lt : K i ⊓ s.inf K < s.inf K := lt_of_le_of_ne inf_le_right same
        have hd := Submodule.finrank_lt_finrank_of_lt lt
        omega

/-- Endpoint obstruction for any approximation whose terminal voltages
depend only on the common kernel. The manuscript verifies this property
for every regular symmetric affine pencil. -/
theorem endpoint_budget_bound (K : I → Submodule ℝ V) (terminal : Submodule ℝ V → ℝ)
    (s : Finset I) (ε : ℝ) (he : 0 ≤ ε)
    (accuracy : ∀ t ⊆ s,
      (1-ε)/(t.card+1) ≤ terminal (t.inf K) ∧ terminal (t.inf K) ≤ (1+ε)/(t.card+1)) :
    (1-ε)*(s.card+1) ≤ (1+ε)*(Module.finrank ℝ V+1) := by
  obtain ⟨u,sub,eq,dim⟩ := subfamily_intersection K s
  obtain ⟨left,_⟩ := accuracy u sub
  obtain ⟨_,right⟩ := accuracy s (Finset.Subset.rfl)
  rw [eq] at left
  have h := left.trans right
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h
  have card : u.card ≤ Module.finrank ℝ V := by omega
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ card) (by linarith))

end Budget
end ApproximateSparseEdits
