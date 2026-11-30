import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace OrthogonalEmbeddability

open Matrix Polynomial
open scoped BigOperators Matrix

abbrev VecOver (K : Type*) := Fin 3 → K

abbrev Vec := VecOver ℝ

/-- Distinct vertices represent distinct projective directions. -/
def RayInjective {K V : Type*} [CommRing K] (v : V → VecOver K) : Prop :=
  ∀ i j, i ≠ j → v i ×₃ v j ≠ 0

structure IsEmbedding {K V : Type*} [CommRing K] (G : SimpleGraph V) (v : V → VecOver K) : Prop where
  nonzero : ∀ i, v i ≠ 0
  distinct : RayInjective v
  orthogonal : ∀ i j, G.Adj i j → v i ⬝ᵥ v j = 0

structure IsIncidenceRealization {K P L : Type*} [CommRing K] (I : P → L → Prop)
    (point : P → VecOver K) (normal : L → VecOver K) : Prop where
  point_nonzero : ∀ p, point p ≠ 0
  normal_nonzero : ∀ l, normal l ≠ 0
  point_distinct : RayInjective point
  normal_distinct : RayInjective normal
  exact_incidence : ∀ p l, point p ⬝ᵥ normal l = 0 ↔ I p l

def incidenceGraph {P L : Type*} (I : P → L → Prop) : SimpleGraph (P ⊕ L) where
  Adj
    | .inl p, .inr l => I p l
    | .inr l, .inl p => I p l
    | _, _ => False
  symm := by
    intro a b h
    cases a <;> cases b <;> exact h
  loopless := by
    intro v h
    cases v <;> exact h

variable {K : Type*} [Field K]

theorem cross_zero_iff_multiple {u v : VecOver K} (hu : u ≠ 0) :
    u ×₃ v = 0 ↔ ∃ a : K, v = a • u := by
  rw [← not_iff_not, ← ne_eq, crossProduct_ne_zero_iff_linearIndependent,
    LinearIndependent.pair_iff' hu]
  constructor
  · rintro different ⟨a, same⟩
    exact different a same.symm
  · exact fun different a same => different ⟨a, same.symm⟩

theorem cross_triple (u v w : VecOver K) :
    u ×₃ (v ×₃ w) = (u ⬝ᵥ w) • v - (u ⬝ᵥ v) • w := by
  funext i
  fin_cases i <;> simp [cross_apply, vec3_dotProduct, Pi.smul_apply] <;> ring

/-- Two distinct point rays have a unique incident line ray. -/
theorem common_normals_parallel {p q l m : VecOver K} (hpq : p ×₃ q ≠ 0)
    (hpl : p ⬝ᵥ l = 0) (hpm : p ⬝ᵥ m = 0)
    (hql : q ⬝ᵥ l = 0) (hqm : q ⬝ᵥ m = 0) : l ×₃ m = 0 := by
  by_contra different
  have hp : p ×₃ (l ×₃ m) = 0 := by simp [cross_triple, hpl, hpm]
  have hq : q ×₃ (l ×₃ m) = 0 := by simp [cross_triple, hql, hqm]
  obtain ⟨a, pa⟩ := (cross_zero_iff_multiple different).mp (by rw [← cross_anticomm, hp, neg_zero])
  obtain ⟨b, qb⟩ := (cross_zero_iff_multiple different).mp (by rw [← cross_anticomm, hq, neg_zero])
  exact hpq (by simp [pa, qb, LinearMap.map_smul])

theorem collinear_of_incident {u v w n : VecOver K} (hn : n ≠ 0)
    (hu : u ⬝ᵥ n = 0) (hv : v ⬝ᵥ n = 0) (hw : w ⬝ᵥ n = 0) :
    (u ×₃ v) ⬝ᵥ w = 0 := by
  rw [dotProduct_comm]
  by_cases h : u ×₃ v = 0
  · simp [h]
  · obtain ⟨a, ha⟩ := (cross_zero_iff_multiple h).mp
      (common_normals_parallel h (dot_self_cross u v) hu (dot_cross_self u v) hv)
    have ha_ne : a ≠ 0 := fun zero => hn (by simp [ha, zero])
    simpa [ha, dotProduct_smul, ha_ne] using hw

theorem collinear_of_scaled {u v w : VecOver K} {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ((a • u) ×₃ (b • v)) ⬝ᵥ (c • w) = 0) : (u ×₃ v) ⬝ᵥ w = 0 := by
  simpa [LinearMap.map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul,
    ha, hb, hc] using h

/-- If every pair of points has a joining line, injectivity forces every
unspecified point-line pair to be nonincident. -/
theorem embedding_gives_incidence {P L : Type*} {I : P → L → Prop}
    (joined : ∀ p q, p ≠ q → ∃ l, I p l ∧ I q l)
    (occupied : ∀ l, ∃ p, I p l) {v : P ⊕ L → VecOver K}
    (embedding : IsEmbedding (incidenceGraph I) v) :
    IsIncidenceRealization I (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  refine ⟨fun p => embedding.nonzero (.inl p), fun l => embedding.nonzero (.inr l),
    fun p q distinct => embedding.distinct (.inl p) (.inl q) (by simpa using distinct),
    fun l m distinct => embedding.distinct (.inr l) (.inr m) (by simpa using distinct), ?_⟩
  intro p l
  change v (.inl p) ⬝ᵥ v (.inr l) = 0 ↔ I p l
  constructor
  · intro hpl
    by_contra missing
    obtain ⟨q, ql⟩ := occupied l
    have hpq : p ≠ q := fun same => missing (same ▸ ql)
    obtain ⟨m, pm, qm⟩ := joined p q hpq
    have hlm : l ≠ m := fun same => missing (same ▸ pm)
    have parallel := common_normals_parallel
      (embedding.distinct (.inl p) (.inl q) (by simpa using hpq))
      hpl (embedding.orthogonal (.inl p) (.inr m) pm)
      (embedding.orthogonal (.inl q) (.inr l) ql)
      (embedding.orthogonal (.inl q) (.inr m) qm)
    exact embedding.distinct (.inr l) (.inr m) (by simpa using hlm) parallel
  · exact embedding.orthogonal (.inl p) (.inr l)

private theorem simultaneous_nonroots {F ι : Type*} [Infinite F] [Fintype ι]
    (parameter : F ↪ K) (f : ι → K[X]) (nonzero : ∀ i, f i ≠ 0) :
    ∃ t : F, ∀ i, (f i).eval (parameter t) ≠ 0 := by
  classical
  by_contra! missing
  have product_ne : (∏ i, f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i
  apply (show ¬ Set.Finite (Set.range parameter) from
    Set.infinite_range_of_injective parameter.injective)
  refine (Polynomial.finite_setOf_isRoot product_ne).subset ?_
  rintro _ ⟨t, rfl⟩
  obtain ⟨i, root⟩ := missing t
  change (∏ i, f i).eval (parameter t) = 0
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) root

private noncomputable def quadratic (a b c : K) : K[X] :=
  C a * X ^ (0 : ℕ) + C b * X ^ (1 : ℕ) + C c * X ^ (2 : ℕ)

private theorem eval_quadratic (a b c t : K) :
    (quadratic a b c).eval t = a + b * t + c * t ^ 2 := by
  simp [quadratic]

private theorem quadratic_ne_zero {a b c : K} (hc : c ≠ 0) : quadratic a b c ≠ 0 := by
  intro eq
  have coeff := congrArg (fun p : K[X] => p.coeff 2) eq
  exact hc (by simpa [quadratic, coeff_add, coeff_C_mul_X_pow] using coeff)

private noncomputable def firstDirection (t : K) : VecOver K := ![1, t, t ^ 2]

private noncomputable def secondDirection (t : K) : VecOver K := ![-t - t ^ 4, 1, t ^ 2]

private noncomputable def pointPolynomial (p : VecOver K) : K[X] :=
  quadratic (p 1) (-p 0) (p 2) + C (-p 0) * X ^ (4 : ℕ)

private theorem pointPolynomial_ne {p : VecOver K} (hp : p ≠ 0) : pointPolynomial p ≠ 0 := by
  intro eq
  have h0 := congrArg (fun f : K[X] => f.coeff 4) eq
  have h1 := congrArg (fun f : K[X] => f.coeff 0) eq
  have h2 := congrArg (fun f : K[X] => f.coeff 2) eq
  simp [pointPolynomial, quadratic, coeff_add, coeff_C_mul_X_pow] at h0 h1 h2
  apply hp
  funext i
  fin_cases i <;> assumption

private theorem normalPolynomial_ne {n : VecOver K} (hn : n ≠ 0) :
    quadratic (n 0) (n 1) (n 2) ≠ 0 := by
  intro eq
  have h0 := congrArg (fun f : K[X] => f.coeff 0) eq
  have h1 := congrArg (fun f : K[X] => f.coeff 1) eq
  have h2 := congrArg (fun f : K[X] => f.coeff 2) eq
  simp [quadratic, coeff_add, coeff_C_mul_X_pow] at h0 h1 h2
  apply hn
  funext i
  fin_cases i <;> assumption

/-- Over an infinite field, a vector can be chosen outside finitely
many hyperplanes with nonzero normals. -/
theorem exists_vector_nonorthogonal [Infinite K] {ι : Type*} [Fintype ι]
    (v : ι → VecOver K) (nonzero : ∀ i, v i ≠ 0) :
    ∃ u : VecOver K, ∀ i, u ⬝ᵥ v i ≠ 0 := by
  obtain ⟨t, avoid⟩ := simultaneous_nonroots (Function.Embedding.refl K)
    (fun i => quadratic (v i 0) (v i 1) (v i 2)) (fun i => normalPolynomial_ne (nonzero i))
  refine ⟨firstDirection t, fun i => ?_⟩
  have value : (quadratic (v i 0) (v i 1) (v i 2)).eval t = firstDirection t ⬝ᵥ v i := by
    simp [eval_quadratic, firstDirection, vec3_dotProduct, vecHead, vecTail]
    ring
  rw [← value]
  exact avoid i

/-- Every family of nonzero polynomials indexed by `ι` has a common non-root
in the range of the parameter map. -/
def PolynomialAvoidance {F : Type*} (parameter : F ↪ K) (ι : Type*) : Prop :=
  ∀ f : ι → K[X], (∀ i, f i ≠ 0) → ∃ t : F, ∀ i, (f i).eval (parameter t) ≠ 0

private theorem axes {F P L : Type*}
    (parameter : F ↪ K) (point : P → VecOver K) (normal : L → VecOver K)
    (avoidance : PolynomialAvoidance parameter ((P ⊕ L) ⊕ Bool))
    (point_ne : ∀ p, point p ≠ 0) (normal_ne : ∀ l, normal l ≠ 0) :
    ∃ t : F, let u := firstDirection (parameter t)
      let v := secondDirection (parameter t)
      u ⬝ᵥ u ≠ 0 ∧ v ⬝ᵥ v ≠ 0 ∧ u ⬝ᵥ v = 0 ∧
      (∀ p, v ⬝ᵥ point p ≠ 0) ∧ (∀ l, u ⬝ᵥ normal l ≠ 0) := by
  let normU : K[X] := 1 + X ^ 2 + X ^ 4
  let normV : K[X] := 1 + X ^ 2 + X ^ 4 + C 2 * X ^ 5 + X ^ 8
  let f : (P ⊕ L) ⊕ Bool → K[X]
    | .inl (.inl p) => pointPolynomial (point p)
    | .inl (.inr l) => quadratic (normal l 0) (normal l 1) (normal l 2)
    | .inr false => normU
    | .inr true => normV
  have nonzero (i : (P ⊕ L) ⊕ Bool) : f i ≠ 0 := by
    rcases i with (p | l) | (b | b)
    · exact pointPolynomial_ne (point_ne p)
    · exact normalPolynomial_ne (normal_ne l)
    · intro eq
      have coeff := congrArg (fun p : K[X] => p.coeff 4) eq
      norm_num [f, normU, coeff_add, coeff_X_pow, coeff_one] at coeff
    · intro eq
      have coeff := congrArg (fun p : K[X] => p.coeff 8) eq
      norm_num [f, normV, coeff_add, coeff_X_pow, coeff_one, coeff_C_mul_X_pow] at coeff
  obtain ⟨sample, avoid⟩ := avoidance f nonzero
  let t := parameter sample
  refine ⟨sample, ?_, ?_, ?_, ?_, ?_⟩
  · have value : (f (.inr false)).eval t = firstDirection t ⬝ᵥ firstDirection t := by
      simp [f, normU, firstDirection, vec3_dotProduct]
      ring
    rw [← value]
    exact avoid (.inr false)
  · have value : (f (.inr true)).eval t = secondDirection t ⬝ᵥ secondDirection t := by
      simp [f, normV, secondDirection, vec3_dotProduct]
      ring
    rw [← value]
    exact avoid (.inr true)
  · simp [firstDirection, secondDirection, vec3_dotProduct]
    ring
  · intro p
    have value : (f (.inl (.inl p))).eval t = secondDirection t ⬝ᵥ point p := by
      simp [f, pointPolynomial, eval_quadratic, secondDirection, vec3_dotProduct, vecHead, vecTail]
      ring
    rw [← value]
    exact avoid (.inl (.inl p))
  · intro l
    have value : (f (.inl (.inr l))).eval t = firstDirection t ⬝ᵥ normal l := by
      simp [f, eval_quadratic, firstDirection, vec3_dotProduct, vecHead, vecTail]
      ring
    rw [← value]
    exact avoid (.inl (.inr l))

private noncomputable def shear (u v : VecOver K) (s : K) (x : VecOver K) : VecOver K :=
  x + (s * (v ⬝ᵥ x)) • u

private theorem shear_keeps_projection {u v : VecOver K} (h : v ⬝ᵥ u = 0) (t : K) (x : VecOver K) :
    v ⬝ᵥ shear u v t x = v ⬝ᵥ x := by
  simp [shear, dotProduct_add, dotProduct_smul, h]

private theorem shear_cancel {u v : VecOver K} (h : v ⬝ᵥ u = 0) (t : K) (x : VecOver K) :
    shear u v (-t) (shear u v t x) = x := by
  change shear u v t x + (-t * (v ⬝ᵥ shear u v t x)) • u = x
  rw [shear_keeps_projection h]
  simp [shear, neg_smul]

private theorem shear_nonzero {u v : VecOver K} (h : v ⬝ᵥ u = 0) (t : K) {x : VecOver K}
    (hx : x ≠ 0) : shear u v t x ≠ 0 := by
  intro zero
  apply hx
  rw [← shear_cancel h t x, zero]
  simp [shear]

private theorem shear_smul (u v : VecOver K) (t a : K) (x : VecOver K) :
    shear u v t (a • x) = a • shear u v t x := by
  simp only [shear, dotProduct_smul, smul_eq_mul, smul_add, smul_smul]
  rw [mul_left_comm t a]

private theorem shear_distinct {u v : VecOver K} (h : v ⬝ᵥ u = 0) (t : K) {x y : VecOver K}
    (hx : x ≠ 0) (different : x ×₃ y ≠ 0) : shear u v t x ×₃ shear u v t y ≠ 0 := by
  intro same
  obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (shear_nonzero h t hx)).mp same
  have back := congrArg (shear u v (-t)) eq
  rw [shear_smul, shear_cancel h, shear_cancel h] at back
  exact different ((cross_zero_iff_multiple hx).mpr ⟨a, back⟩)

private theorem dual_shear_preserves_dot {u v : VecOver K} (h : u ⬝ᵥ v = 0) (t : K) (x y : VecOver K) :
    shear u v t x ⬝ᵥ shear (-v) u t y = x ⬝ᵥ y := by
  simp only [shear, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_neg, h, neg_zero, mul_zero, add_zero]
  rw [dotProduct_comm x v]
  ring

private noncomputable def dotAfterShear (u v x y : VecOver K) : K[X] :=
  quadratic (x ⬝ᵥ y)
    ((v ⬝ᵥ y) * (x ⬝ᵥ u) + (v ⬝ᵥ x) * (u ⬝ᵥ y))
    ((v ⬝ᵥ x) * (v ⬝ᵥ y) * (u ⬝ᵥ u))

private theorem eval_dotAfterShear (u v x y : VecOver K) (t : K) :
    (dotAfterShear u v x y).eval t = shear u v t x ⬝ᵥ shear u v t y := by
  rw [dotAfterShear, eval_quadratic]
  simp only [shear, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private noncomputable def projectionDet (u v x y : VecOver K) : K :=
  (u ⬝ᵥ x) * (v ⬝ᵥ y) - (v ⬝ᵥ x) * (u ⬝ᵥ y)

private noncomputable def detAfterShear (u v x y : VecOver K) : K[X] :=
  quadratic (projectionDet u v x y)
    ((v ⬝ᵥ x) * (u ⬝ᵥ u) * (v ⬝ᵥ y) - (u ⬝ᵥ x) * (u ⬝ᵥ y) * (v ⬝ᵥ v))
    (-(v ⬝ᵥ x) * (u ⬝ᵥ y) * (u ⬝ᵥ u) * (v ⬝ᵥ v))

private theorem eval_detAfterShear {u v : VecOver K} (huv : u ⬝ᵥ v = 0) (t : K) (x y : VecOver K) :
    (detAfterShear u v x y).eval t =
      projectionDet u v (shear u v t x) (shear (-v) u t y) := by
  have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans huv
  simp only [detAfterShear, eval_quadratic, projectionDet, shear, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_neg, huv, hvu, neg_zero, mul_zero, add_zero]
  ring

private theorem projectionDet_nonparallel {u v x y : VecOver K} (hx : x ≠ 0)
    (det_ne : projectionDet u v x y ≠ 0) : x ×₃ y ≠ 0 := by
  intro parallel
  obtain ⟨a, eq⟩ := (cross_zero_iff_multiple hx).mp parallel
  apply det_ne
  simp only [projectionDet, eq, dotProduct_smul, smul_eq_mul]
  ring

/-- Apply a field automorphism in every coordinate. -/
def mapCoords (σ : K ≃+* K) (v : VecOver K) : VecOver K := σ ∘ v

@[simp] theorem dot_mapCoords (σ : K ≃+* K) (u v : VecOver K) :
    mapCoords σ u ⬝ᵥ mapCoords σ v = σ (u ⬝ᵥ v) := by
  simp [mapCoords, dotProduct, Fin.sum_univ_three]

@[simp] theorem cross_mapCoords (σ : K ≃+* K) (u v : VecOver K) :
    mapCoords σ u ×₃ mapCoords σ v = mapCoords σ (u ×₃ v) := by
  funext i
  fin_cases i <;> simp [mapCoords, cross_apply, cons_val]

@[simp] theorem mapCoords_eq_zero (σ : K ≃+* K) (u : VecOver K) :
    mapCoords σ u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    apply σ.injective
    simpa [mapCoords] using congrFun h i
  · rintro rfl
    funext i
    simp [mapCoords]

theorem mapCoords_involutive (σ : K ≃+* K) (h : Function.Involutive σ) :
    Function.Involutive (mapCoords σ) := by
  intro u
  funext i
  exact h (u i)

private theorem mapCoords_shear (σ : K ≃+* K) (u v x : VecOver K) (s : K) :
    mapCoords σ (shear u v s x) =
      shear (mapCoords σ u) (mapCoords σ v) (σ s) (mapCoords σ x) := by
  funext i
  simp [shear, mapCoords, Pi.smul_apply, dotProduct, Fin.sum_univ_three]

/-- A dual shear realizes the exact incidence pattern whenever both families
of exceptional parameters can be avoided. -/
theorem incidence_gives_faithful_pairing_of_avoidance {F P L : Type*}
    (σ : K ≃+* K) (involutive : Function.Involutive σ)
    (parameter : F ↪ K) (fixed : ∀ t, σ (parameter t) = parameter t)
    (avoid_axes : PolynomialAvoidance parameter ((P ⊕ L) ⊕ Bool))
    (avoid_shear : PolynomialAvoidance parameter ((P × P) ⊕ ((L × L) ⊕ (P × L))))
    {I : P → L → Prop} {point : P → VecOver K} {normal : L → VecOver K}
    (realization : IsIncidenceRealization I point normal) :
    ∃ w : P ⊕ L → VecOver K, (∀ a, w a ≠ 0) ∧ RayInjective w ∧
      ∀ a b, mapCoords σ (w a) ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b := by
  obtain ⟨sample, uu, vv, uv, point_projection, normal_projection⟩ :=
    axes parameter point normal avoid_axes realization.point_nonzero realization.normal_nonzero
  let u := firstDirection (parameter sample)
  let v := secondDirection (parameter sample)
  change u ⬝ᵥ v = 0 at uv
  have vu : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans uv
  have u_neg_v : u ⬝ᵥ (-v) = 0 := by simp [uv]
  have neg_vv : (-v : VecOver K) ⬝ᵥ (-v) ≠ 0 := by simpa using vv
  have fixed_u : mapCoords σ u = u := by
    funext i
    fin_cases i <;> simp [mapCoords, u, firstDirection, cons_val, fixed]
  have fixed_v : mapCoords σ v = v := by
    funext i
    fin_cases i <;> simp [mapCoords, v, secondDirection, cons_val, fixed]
  have fixed_neg_v : mapCoords σ (-v) = -v := by
    calc
      mapCoords σ (-v) = -mapCoords σ v := by
        funext i
        simp [mapCoords]
      _ = -v := by rw [fixed_v]
  have projected_point (p : P) : v ⬝ᵥ mapCoords σ (point p) ≠ 0 := by
    nth_rw 1 [← fixed_v]
    rw [dot_mapCoords, ne_eq, ← σ.map_zero, σ.injective.eq_iff]
    exact point_projection p
  have projected_normal (l : L) : u ⬝ᵥ mapCoords σ (normal l) ≠ 0 := by
    nth_rw 1 [← fixed_u]
    rw [dot_mapCoords, ne_eq, ← σ.map_zero, σ.injective.eq_iff]
    exact normal_projection l
  let checks : (P × P) ⊕ ((L × L) ⊕ (P × L)) → K[X]
    | .inl (p, q) => dotAfterShear u v (mapCoords σ (point p)) (point q)
    | .inr (.inl (l, m)) => dotAfterShear (-v) u (mapCoords σ (normal l)) (normal m)
    | .inr (.inr (p, l)) => detAfterShear u v (point p) (mapCoords σ (normal l))
  have nonzero (i : (P × P) ⊕ ((L × L) ⊕ (P × L))) : checks i ≠ 0 := by
    rcases i with ⟨p, q⟩ | (⟨l, m⟩ | ⟨p, l⟩)
    · exact quadratic_ne_zero (mul_ne_zero (mul_ne_zero (projected_point p) (point_projection q)) uu)
    · exact quadratic_ne_zero
        (mul_ne_zero (mul_ne_zero (projected_normal l) (normal_projection m)) neg_vv)
    · exact quadratic_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (point_projection p))
          (projected_normal l)) uu) vv)
  obtain ⟨sample', avoid⟩ := avoid_shear checks nonzero
  let t := parameter sample'
  let p' := fun p => shear u v t (point p)
  let l' := fun l => shear (-v) u t (normal l)
  let w : P ⊕ L → VecOver K := Sum.elim p' (fun l => mapCoords σ (l' l))
  have point_map (p) : mapCoords σ (p' p) = shear u v t (mapCoords σ (point p)) := by
    simp only [p', mapCoords_shear, fixed_u, fixed_v, t, fixed]
  have line_map (l) : mapCoords σ (l' l) = shear (-v) u t (mapCoords σ (normal l)) := by
    simp only [l', mapCoords_shear, fixed_u, fixed_neg_v, t, fixed]
  have pp (p q) : mapCoords σ (p' p) ⬝ᵥ p' q ≠ 0 := by
    rw [point_map p]
    simpa [checks, p', eval_dotAfterShear] using avoid (.inl (p, q))
  have ll (l m) : mapCoords σ (l' l) ⬝ᵥ l' m ≠ 0 := by
    rw [line_map l]
    simpa [checks, l', eval_dotAfterShear] using avoid (.inr (.inl (l, m)))
  have pl (p l) : p' p ×₃ mapCoords σ (l' l) ≠ 0 := by
    apply projectionDet_nonparallel (u := u) (v := v)
      (shear_nonzero vu t (realization.point_nonzero p))
    rw [line_map l]
    simpa [checks, p', eval_detAfterShear uv] using avoid (.inr (.inr (p, l)))
  have cross_inc (p l) : p' p ⬝ᵥ l' l = 0 ↔ I p l := by
    simpa only [p', l', dual_shear_preserves_dot uv] using realization.exact_incidence p l
  have faithful (a b : P ⊕ L) :
      mapCoords σ (w a) ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b := by
    rcases a with p | l <;> rcases b with q | m
    · exact iff_false_intro (pp p q)
    · change mapCoords σ (p' p) ⬝ᵥ mapCoords σ (l' m) = 0 ↔ I p m
      rw [dot_mapCoords, ← σ.map_zero, σ.injective.eq_iff]
      exact cross_inc p m
    · change mapCoords σ (mapCoords σ (l' l)) ⬝ᵥ p' q = 0 ↔ I q l
      rw [mapCoords_involutive σ involutive, dotProduct_comm]
      exact cross_inc q l
    · change mapCoords σ (mapCoords σ (l' l)) ⬝ᵥ mapCoords σ (l' m) = 0 ↔ False
      rw [mapCoords_involutive σ involutive, dotProduct_comm]
      exact iff_false_intro (ll m l)
  refine ⟨w, ?_, ?_, faithful⟩
  · rintro (p | l)
    · exact shear_nonzero vu t (realization.point_nonzero p)
    · exact (not_congr (mapCoords_eq_zero σ _)).mpr
        (shear_nonzero u_neg_v t (realization.normal_nonzero l))
  · rintro (p | l) (q | m) different
    · exact shear_distinct vu t (realization.point_nonzero p)
        (realization.point_distinct p q (fun h => different (congrArg Sum.inl h)))
    · exact pl p m
    · change mapCoords σ (l' l) ×₃ p' q ≠ 0
      rw [← cross_anticomm]
      exact neg_ne_zero.mpr (pl q l)
    · change mapCoords σ (l' l) ×₃ mapCoords σ (l' m) ≠ 0
      rw [cross_mapCoords, ne_eq, mapCoords_eq_zero]
      exact shear_distinct u_neg_v t (realization.normal_nonzero l)
        (realization.normal_distinct l m (fun h => different (congrArg Sum.inr h)))

/-- If the involution fixes an infinite set of scalar parameters, a dual
shear realizes a finite exact incidence pattern using the associated pairing. -/
theorem incidence_gives_faithful_pairing {F P L : Type*} [Infinite F] [Fintype P] [Fintype L]
    (σ : K ≃+* K) (involutive : Function.Involutive σ)
    (parameter : F ↪ K) (fixed : ∀ t, σ (parameter t) = parameter t)
    {I : P → L → Prop} {point : P → VecOver K} {normal : L → VecOver K}
    (realization : IsIncidenceRealization I point normal) :
    ∃ w : P ⊕ L → VecOver K, (∀ a, w a ≠ 0) ∧ RayInjective w ∧
      ∀ a b, mapCoords σ (w a) ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b :=
  incidence_gives_faithful_pairing_of_avoidance σ involutive parameter fixed
    (simultaneous_nonroots parameter) (simultaneous_nonroots parameter) realization

/-- A common projective coordinate change makes the two sets of rays disjoint,
and removes all orthogonal pairs within each set without altering incidences. -/
theorem incidence_gives_faithful_embedding [Infinite K] {P L : Type*} [Fintype P] [Fintype L]
    {I : P → L → Prop} {point : P → VecOver K} {normal : L → VecOver K}
    (realization : IsIncidenceRealization I point normal) :
    ∃ w : P ⊕ L → VecOver K, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b) := by
  obtain ⟨w, hn, hd, hw⟩ := incidence_gives_faithful_pairing
    (RingEquiv.refl K) (fun _ => rfl) (Function.Embedding.refl K) (fun _ => rfl) realization
  exact ⟨w, ⟨hn, hd, fun a b h => (hw a b).mpr h⟩, fun a b _ => hw a b⟩

/-- The produced graph is equivalent to the exact incidence problem even if
orthogonality is checked only on edges. -/
theorem embeddability_iff_incidence [Infinite K] {P L : Type*} [Fintype P] [Fintype L]
    (I : P → L → Prop) (joined : ∀ p q, p ≠ q → ∃ l, I p l ∧ I q l)
    (occupied : ∀ l, ∃ p, I p l) :
    (∃ w : P ⊕ L → VecOver K, IsEmbedding (incidenceGraph I) w) ↔
      ∃ (point : P → VecOver K) (normal : L → VecOver K), IsIncidenceRealization I point normal := by
  constructor
  · rintro ⟨w, embedding⟩
    exact ⟨_, _, embedding_gives_incidence joined occupied embedding⟩
  · rintro ⟨point, normal, realization⟩
    obtain ⟨w, embedding, _⟩ := incidence_gives_faithful_embedding realization
    exact ⟨w, embedding⟩

/-- The point and rank-two-flat incidences of a simple rank-three matroid
have these properties. -/
structure LineSystem {P L : Type*} (I : P → L → Prop) : Prop where
  joins : ∀ p q, p ≠ q → ∃ l, I p l ∧ I q l
  has_two_points : ∀ l, ∃ p q, p ≠ q ∧ I p l ∧ I q l
  unique_join : ∀ p q l m, p ≠ q → I p l → I q l → I p m → I q m → l = m

def RealizesTriples {P L : Type*} (I : P → L → Prop) (point : P → VecOver K) : Prop :=
  (∀ p, point p ≠ 0) ∧ RayInjective point ∧
  ∀ p q r, p ≠ q →
    (point r ⬝ᵥ point p ×₃ point q = 0 ↔ ∃ l, I p l ∧ I q l ∧ I r l)

private theorem incidence_preserves_triples {P L : Type*} {I : P → L → Prop}
    (lines : LineSystem I) {point : P → VecOver K} {normal : L → VecOver K}
    (realization : IsIncidenceRealization I point normal) : RealizesTriples I point := by
  refine ⟨realization.point_nonzero, realization.point_distinct, ?_⟩
  intro p q r distinct
  obtain ⟨l, pl, ql⟩ := lines.joins p q distinct
  have pq_ne := realization.point_distinct p q distinct
  have parallel := common_normals_parallel pq_ne
    ((realization.exact_incidence p l).mpr pl) (dot_self_cross _ _)
    ((realization.exact_incidence q l).mpr ql) (dot_cross_self _ _)
  obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (realization.normal_nonzero l)).mp parallel
  have a_ne : a ≠ 0 := by
    intro az
    exact pq_ne (by simp [eq, az])
  rw [eq, dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right a_ne,
    realization.exact_incidence]
  constructor
  · exact fun rl => ⟨l, pl, ql, rl⟩
  · rintro ⟨m, pm, qm, rm⟩
    exact (lines.unique_join p q l m distinct pl ql pm qm).symm ▸ rm

private theorem triples_give_incidence {P L : Type*} {I : P → L → Prop}
    (lines : LineSystem I) {point : P → VecOver K} (realizes : RealizesTriples I point) :
    ∃ normal, IsIncidenceRealization I point normal := by
  classical
  rcases realizes with ⟨point_ne, distinct, triples⟩
  choose p q different pl ql using lines.has_two_points
  let normal := fun l => point (p l) ×₃ point (q l)
  have normal_ne (l : L) : normal l ≠ 0 := distinct _ _ (different l)
  have incident (r : P) (l : L) : point r ⬝ᵥ normal l = 0 ↔ I r l := by
    change point r ⬝ᵥ point (p l) ×₃ point (q l) = 0 ↔ I r l
    rw [triples _ _ _ (different l)]
    constructor
    · rintro ⟨m, pm, qm, rm⟩
      exact (lines.unique_join _ _ _ _ (different l) (pl l) (ql l) pm qm).symm ▸ rm
    · exact fun rl => ⟨l, pl l, ql l, rl⟩
  refine ⟨normal, ⟨point_ne, normal_ne, distinct, ?_, incident⟩⟩
  intro l m distinct_lines parallel
  obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (normal_ne l)).mp parallel
  have reaches (r : P) (rl : I r l) : I r m := by
    apply (incident r m).mp
    simp [eq, dotProduct_smul, (incident r l).mpr rl]
  exact distinct_lines (lines.unique_join _ _ _ _ (different l) (pl l) (ql l)
    (reaches _ (pl l)) (reaches _ (ql l)))

/-- The incidence graph recognizes exactly the realizable rank-three
triple relations of the line system. -/
theorem embeddability_iff_triple_realization [Infinite K] {P L : Type*} [Fintype P] [Fintype L]
    (I : P → L → Prop) (lines : LineSystem I) :
    (∃ w : P ⊕ L → VecOver K, IsEmbedding (incidenceGraph I) w) ↔ ∃ point : P → VecOver K, RealizesTriples I point := by
  constructor
  · rintro ⟨w, embedding⟩
    have occupied (l : L) : ∃ p, I p l := by
      obtain ⟨p, _, _, pl, _⟩ := lines.has_two_points l
      exact ⟨p, pl⟩
    exact ⟨_, incidence_preserves_triples lines
      (embedding_gives_incidence lines.joins occupied embedding)⟩
  · rintro ⟨point, realizes⟩
    obtain ⟨_, realization⟩ := triples_give_incidence lines realizes
    obtain ⟨w, embedding, _⟩ := incidence_gives_faithful_embedding realization
    exact ⟨w, embedding⟩

theorem faithful_embeddability_iff_triple_realization [Infinite K] {P L : Type*} [Fintype P] [Fintype L]
    (I : P → L → Prop) (lines : LineSystem I) :
    (∃ w : P ⊕ L → VecOver K, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b)) ↔
      ∃ point : P → VecOver K, RealizesTriples I point := by
  constructor
  · rintro ⟨w, embedding, _⟩
    exact (embeddability_iff_triple_realization I lines).mp ⟨w, embedding⟩
  · rintro ⟨point, realizes⟩
    obtain ⟨_, realization⟩ := triples_give_incidence lines realizes
    exact incidence_gives_faithful_embedding realization

end OrthogonalEmbeddability

#print axioms OrthogonalEmbeddability.embedding_gives_incidence
#print axioms OrthogonalEmbeddability.incidence_gives_faithful_embedding
#print axioms OrthogonalEmbeddability.embeddability_iff_incidence
#print axioms OrthogonalEmbeddability.embeddability_iff_triple_realization
#print axioms OrthogonalEmbeddability.faithful_embeddability_iff_triple_realization
