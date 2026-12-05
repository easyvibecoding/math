import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

namespace CGOpen15.CycleFlex

open Set Filter
open scoped Topology

section Circulation

variable {P L K : Type*} [Field K]

/-- At a stressed point-line realization, the edge flux computed from the
point velocity has zero net sum at either end of the bipartition. -/
theorem stress_flux_is_circulation [Fintype P] [Fintype L] (w a b : P → L → K)
    (hp : ∀ p, ∑ l, w p l * a p l = 0)
    (hl : ∀ l, ∑ p, w p l * b p l = 0)
    (he : ∀ p l, a p l + b p l = 0) :
    (∀ p, ∑ l, w p l * a p l = 0) ∧ (∀ l, ∑ p, w p l * a p l = 0) := by
  refine ⟨hp, ?_⟩
  intro l
  have hneg (p : P) : a p l = -b p l := by
    linear_combination he p l
  simp only [hneg, mul_neg, Finset.sum_neg_distrib, hl, neg_zero]

def evaluate (a u : K × K) : K :=
  a.1 * u.1 + a.2 * u.2

def rowDet (a b : K × K) : K :=
  a.1 * b.2 - a.2 * b.1

/-- The signed minors give an equilibrium for three two-dimensional rows. -/
theorem signed_minor_equilibrium (a b c : K × K) :
    rowDet b c • a + rowDet c a • b + rowDet a b • c = 0 := by
  apply Prod.ext <;> simp [rowDet, smul_eq_mul] <;> ring

/-- With two independent rows, every equilibrium has the signed-minor form. -/
theorem local_stress_proportional (a b c : K × K) (x y z : K)
    (hab : rowDet a b ≠ 0) (h : x • a + y • b + z • c = 0) :
    ∃ t : K, x = t * rowDet b c ∧ y = t * rowDet c a ∧ z = t * rowDet a b := by
  have h₁ : x * a.1 + y * b.1 + z * c.1 = 0 := congrArg Prod.fst h
  have h₂ : x * a.2 + y * b.2 + z * c.2 = 0 := congrArg Prod.snd h
  have hx : x * rowDet a b = z * rowDet b c := by
    unfold rowDet
    linear_combination b.2 * h₁ - b.1 * h₂
  have hy : y * rowDet a b = z * rowDet c a := by
    unfold rowDet
    linear_combination a.1 * h₂ - a.2 * h₁
  refine ⟨z / rowDet a b, ?_, ?_, (div_mul_cancel₀ z hab).symm⟩
  · rw [div_mul_eq_mul_div]
    exact (eq_div_iff hab).2 hx
  · rw [div_mul_eq_mul_div]
    exact (eq_div_iff hab).2 hy

theorem two_incidence_zeros_force_velocity_zero (a b u : K × K)
    (hdet : rowDet a b ≠ 0) (ha : evaluate a u = 0)
    (hb : evaluate b u = 0) : u = (0, 0) := by
  have h₁ : rowDet a b * u.1 = 0 := by
    unfold rowDet evaluate at *
    linear_combination b.2 * ha - a.2 * hb
  have h₂ : rowDet a b * u.2 = 0 := by
    unfold rowDet evaluate at *
    linear_combination a.1 * hb - b.1 * ha
  exact Prod.ext ((mul_eq_zero.mp h₁).resolve_left hdet)
    ((mul_eq_zero.mp h₂).resolve_left hdet)

/-- A full-support stress loses no tangent information when all incident
velocities are represented by their edge fluxes. -/
theorem zero_stress_flux_forces_zero_motion (w : P → L → K)
    (a b : P → L → K × K) (u : P → K × K) (v : L → K × K)
    (hp : ∀ p, ∃ l m, w p l ≠ 0 ∧ w p m ≠ 0 ∧ rowDet (a p l) (a p m) ≠ 0)
    (hl : ∀ l, ∃ p q, w p l ≠ 0 ∧ w q l ≠ 0 ∧ rowDet (b p l) (b q l) ≠ 0)
    (he : ∀ p l, evaluate (a p l) (u p) + evaluate (b p l) (v l) = 0)
    (hf : ∀ p l, w p l * evaluate (a p l) (u p) = 0) :
    (∀ p, u p = (0, 0)) ∧ (∀ l, v l = (0, 0)) := by
  have hpoint (p : P) (l : L) (hw : w p l ≠ 0) : evaluate (a p l) (u p) = 0 :=
    (mul_eq_zero.mp (hf p l)).resolve_left hw
  have hline (p : P) (l : L) (hw : w p l ≠ 0) : evaluate (b p l) (v l) = 0 := by
    simpa only [hpoint p l hw, zero_add] using he p l
  constructor
  · intro p
    obtain ⟨l, m, hw₁, hw₂, hd⟩ := hp p
    exact two_incidence_zeros_force_velocity_zero _ _ _ hd (hpoint p l hw₁) (hpoint p m hw₂)
  · intro l
    obtain ⟨p, q, hw₁, hw₂, hd⟩ := hl l
    exact two_incidence_zeros_force_velocity_zero _ _ _ hd (hline p l hw₁) (hline q l hw₂)

end Circulation

section StressTransport

variable {V Γ : Type*} {G : SimpleGraph V} [Group Γ]

/-- Product of the ratios of the local stress coefficients along a walk. -/
def walkGain {u v : V} (gain : G.Dart → Γ) (p : G.Walk u v) : Γ :=
  (p.darts.map gain).prod

@[simp] theorem walkGain_nil (gain : G.Dart → Γ) (u : V) :
    walkGain gain (SimpleGraph.Walk.nil : G.Walk u u) = 1 := rfl

@[simp] theorem walkGain_cons {u v w : V} (gain : G.Dart → Γ)
    (h : G.Adj u v) (p : G.Walk v w) :
    walkGain gain (.cons h p) = gain ⟨(u, v), h⟩ * walkGain gain p := rfl

theorem walkGain_append {u v w : V} (gain : G.Dart → Γ)
    (p : G.Walk u v) (q : G.Walk v w) :
    walkGain gain (p.append q) = walkGain gain p * walkGain gain q := by
  simp [walkGain, SimpleGraph.Walk.darts_append]

theorem walkGain_reverse {u v : V} (gain : G.Dart → Γ)
    (hgain : ∀ d : G.Dart, gain d.symm = (gain d)⁻¹) (p : G.Walk u v) :
    walkGain gain p.reverse = (walkGain gain p)⁻¹ := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkGain_append, ih]
    simp only [walkGain_cons, walkGain_nil, mul_one, mul_inv_rev]
    change (walkGain gain p)⁻¹ * gain (⟨(a, b), h⟩ : G.Dart).symm =
      (walkGain gain p)⁻¹ * (gain ⟨(a, b), h⟩)⁻¹
    rw [hgain]

theorem walkGain_transports {u v : V} (gain : G.Dart → Γ) (s : V → Γ)
    (hs : ∀ d : G.Dart, s d.snd = s d.fst * gain d) (p : G.Walk u v) :
    s u * walkGain gain p = s v := by
  induction p with
  | nil => simp
  | @cons a b c h p ih =>
    rw [walkGain_cons, ← mul_assoc, ← hs ⟨(a, b), h⟩, ih]

/-- Checking each edge against chosen root walks suffices to construct a
global multiplier. For root walks in a spanning tree these are its edge loops. -/
theorem root_loops_give_compatible_multipliers (gain : G.Dart → Γ)
    (hgain : ∀ d : G.Dart, gain d.symm = (gain d)⁻¹) {root : V}
    (p : ∀ v, G.Walk root v)
    (hloops : ∀ d : G.Dart, walkGain gain (((p d.fst).concat d.adj).append
      (p d.snd).reverse) = 1) :
    ∀ d : G.Dart, walkGain gain (p d.snd) = walkGain gain (p d.fst) * gain d := by
  intro d
  have h := hloops d
  simp only [SimpleGraph.Walk.concat_eq_append, walkGain_append, walkGain_cons,
    walkGain_nil, mul_one, walkGain_reverse gain hgain] at h
  have hc := congrArg (fun x : Γ => x * walkGain gain (p d.snd)) h
  simpa [mul_assoc] using hc.symm

/-- The multiplicative compatibility conditions for a nonzero stress have
a root-normalized solution exactly when all closed walk products are one. -/
theorem normalized_multipliers_iff_closed_walk_products (gain : G.Dart → Γ)
    (hgain : ∀ d : G.Dart, gain d.symm = (gain d)⁻¹) (hconn : G.Preconnected)
    (root : V) :
    (∃ s : V → Γ, s root = 1 ∧ ∀ d : G.Dart, s d.snd = s d.fst * gain d) ↔
      ∀ v (p : G.Walk v v), walkGain gain p = 1 := by
  classical
  constructor
  · rintro ⟨s, _, hs⟩ v p
    apply mul_left_cancel (a := s v)
    simpa using walkGain_transports gain s hs p
  · intro hclosed
    let p (v : V) : G.Walk root v := Classical.choice (hconn root v)
    exact ⟨fun v => walkGain gain (p v), hclosed root (p root),
      root_loops_give_compatible_multipliers gain hgain p (fun _ => hclosed root _)⟩

theorem multipliers_eq_of_same_root (gain : G.Dart → Γ) (hconn : G.Preconnected)
    (root : V) (s t : V → Γ) (hroot : s root = t root)
    (hs : ∀ d : G.Dart, s d.snd = s d.fst * gain d)
    (ht : ∀ d : G.Dart, t d.snd = t d.fst * gain d) :
    s = t := by
  funext v
  obtain ⟨p⟩ := hconn root v
  rw [← walkGain_transports gain s hs p, ← walkGain_transports gain t ht p, hroot]

end StressTransport

/-- With nonzero local coefficients, vanishing of a multiplier propagates
along every edge and hence throughout a connected graph. -/
theorem compatible_multiplier_zero_iff_root_zero {V K : Type*} [Field K]
    {G : SimpleGraph V} (hconn : G.Preconnected) (c : G.Dart → K) (s : V → K)
    (hc : ∀ d : G.Dart, c d ≠ 0)
    (hs : ∀ d : G.Dart, s d.fst * c d = s d.snd * c d.symm)
    (root v : V) : s v = 0 ↔ s root = 0 := by
  obtain ⟨p⟩ := hconn root v
  induction p with
  | nil => rfl
  | @cons a b w h p ih =>
    let d : G.Dart := ⟨(a, b), h⟩
    have hab : s b = 0 ↔ s a = 0 := by
      calc
        s b = 0 ↔ s b * c d.symm = 0 := by simp [hc d.symm]
        _ ↔ s a * c d = 0 := by rw [← hs d]
        _ ↔ s a = 0 := by simp [hc d]
    exact ih.trans hab

/-- Relabeling outgoing and incoming values along the cycle gives the
inverse stress product from the product of the linearized transports. -/
theorem cycle_transport_is_inverse_stress_product {ι K : Type*}
    [Fintype ι] [Field K] (next : ι ≃ ι)
    (aIn aOut cIn cOut : ι → K)
    (ha : ∀ i, aIn i ≠ 0) (hc : ∀ i, cOut i ≠ 0)
    (balance : ∀ i, cIn i * aIn i + cOut i * aOut i = 0) :
    (∏ i, -aOut i / aIn (next i)) = (∏ i, cOut i / cIn (next i))⁻¹ := by
  have hprod (f : ι → K) : (∏ i, f (next i)) = ∏ i, f i :=
    Fintype.prod_equiv next _ _ (fun _ => rfl)
  have hlocal (i : ι) : -aOut i / aIn i = cIn i / cOut i := by
    apply (div_eq_div_iff (ha i) (hc i)).2
    linear_combination -balance i
  calc
    _ = (∏ i, -aOut i / aIn i) := by simp only [Finset.prod_div_distrib, hprod]
    _ = (∏ i, cIn i / cOut i) := Finset.prod_congr rfl (fun i _ => hlocal i)
    _ = _ := by simp only [Finset.prod_div_distrib, hprod, inv_div]

/-- A nonzero minor of an integer matrix modulo two stays nonzero over ℝ. -/
theorem nonzero_mod_two_minor_nonzero_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (h : ((Int.castRingHom (ZMod 2)).mapMatrix A).det ≠ 0) :
    ((Int.castRingHom ℝ).mapMatrix A).det ≠ 0 := by
  rw [← RingHom.map_det] at h ⊢
  intro hreal
  apply h
  change (↑(A.det) : ℝ) = 0 at hreal
  have hz : A.det = 0 := by exact_mod_cast hreal
  rw [hz, map_zero]

section LocalImage

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_flex_image_is_neighborhood
    {f : E → F} {f' : E ≃L[ℝ] F} {x : E} {s : Set E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℝ] F) x) (hs : s ∈ 𝓝 x) :
    f '' s ∈ 𝓝 (f x) := by
  filter_upwards [hf.eventually_right_inverse, hf.localInverse_tendsto hs] with y hy hys
  exact ⟨hf.localInverse f f' x y, hys, hy⟩

/-- In local coordinates of the relaxed incidence manifold, full-rank
composed flexes make a closing polynomial vanish on the entire parameter
space whenever it vanishes on the local image of the flexes. -/
theorem full_rank_flexes_force_global_polynomial_vanishing
    {σ : Type*} [Fintype σ]
    {f : E → F} {f' : E ≃L[ℝ] F} {x : E} {s : Set E}
    (hf : HasStrictFDerivAt f (f' : E →L[ℝ] F) x) (hs : s ∈ 𝓝 x)
    (C : MvPolynomial σ ℝ) (peel : (σ → ℝ) → F) {z₀ : σ → ℝ}
    (hpeel : ContinuousAt peel z₀) (hbase : peel z₀ = f x)
    (hvalid : ∀ᶠ z in 𝓝 z₀, peel z ∈ f '' s → MvPolynomial.eval z C = 0) :
    ∀ z, MvPolynomial.eval z C = 0 := by
  have htarget : f '' s ∈ 𝓝 (peel z₀) := by
    rw [hbase]
    exact local_flex_image_is_neighborhood hf hs
  have hnear : ∀ᶠ z in 𝓝 z₀, peel z ∈ f '' s := hpeel htarget
  have hzero : (fun z => MvPolynomial.eval z C) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hnear, hvalid] with z hz hv
    exact hv hz
  have han := AnalyticOnNhd.eval_mvPolynomial C
  have hglob := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z₀) hzero
  exact fun z => hglob (Set.mem_univ z)

end LocalImage

/-- A real sign region that is open and nonempty contains a point at
which both the guard and the polynomial for an omitted incidence are
nonzero, provided neither polynomial is identically zero. -/
theorem joint_nonzero_on_open_chart {σ : Type*} [Fintype σ]
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {guard closing : MvPolynomial σ ℝ} (hg : guard ≠ 0) (hc : closing ≠ 0) :
    ∃ z ∈ U, MvPolynomial.eval z guard ≠ 0 ∧ MvPolynomial.eval z closing ≠ 0 := by
  by_contra! h
  obtain ⟨z₀, hz₀⟩ := hne
  have hzero : (fun z => MvPolynomial.eval z (guard * closing)) =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    change MvPolynomial.eval z (guard * closing) = 0
    rw [map_mul, mul_eq_zero]
    by_cases hzguard : MvPolynomial.eval z guard = 0
    · exact Or.inl hzguard
    · exact Or.inr (h z hz hzguard)
  have han := AnalyticOnNhd.eval_mvPolynomial (guard * closing)
  have hglob := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z₀) hzero
  exact (mul_ne_zero hg hc) (MvPolynomial.funext fun z => by
    simpa only [map_zero] using hglob (Set.mem_univ z))

#print axioms stress_flux_is_circulation
#print axioms signed_minor_equilibrium
#print axioms local_stress_proportional
#print axioms zero_stress_flux_forces_zero_motion
#print axioms root_loops_give_compatible_multipliers
#print axioms normalized_multipliers_iff_closed_walk_products
#print axioms multipliers_eq_of_same_root
#print axioms compatible_multiplier_zero_iff_root_zero
#print axioms cycle_transport_is_inverse_stress_product
#print axioms nonzero_mod_two_minor_nonzero_real
#print axioms local_flex_image_is_neighborhood
#print axioms full_rank_flexes_force_global_polynomial_vanishing
#print axioms joint_nonzero_on_open_chart

end CGOpen15.CycleFlex
