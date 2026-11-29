import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic

namespace OrthogonalEmbeddability

open Matrix Polynomial
open scoped BigOperators Matrix

abbrev Vec := Fin 3 → ℝ

/-- Distinct vertices represent distinct projective directions. -/
def RayInjective {V : Type*} (v : V → Vec) : Prop :=
  ∀ i j, i ≠ j → v i ×₃ v j ≠ 0

structure IsEmbedding {V : Type*} (G : SimpleGraph V) (v : V → Vec) : Prop where
  nonzero : ∀ i, v i ≠ 0
  distinct : RayInjective v
  orthogonal : ∀ i j, G.Adj i j → v i ⬝ᵥ v j = 0

structure IsIncidenceRealization {P L : Type*} (I : P → L → Prop)
    (point : P → Vec) (normal : L → Vec) : Prop where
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

private theorem cross_zero_iff_multiple {u v : Vec} (hu : u ≠ 0) :
    u ×₃ v = 0 ↔ ∃ a : ℝ, v = a • u := by
  rw [← not_iff_not, ← ne_eq, crossProduct_ne_zero_iff_linearIndependent,
    LinearIndependent.pair_iff' hu]
  constructor
  · rintro different ⟨a, same⟩
    exact different a same.symm
  · exact fun different a same => different ⟨a, same.symm⟩

private theorem cross_triple (u v w : Vec) :
    u ×₃ (v ×₃ w) = (u ⬝ᵥ w) • v - (u ⬝ᵥ v) • w := by
  funext i
  fin_cases i <;> simp [cross_apply, vec3_dotProduct, Pi.smul_apply] <;> ring

/-- Two distinct point rays have a unique incident line ray. -/
theorem common_normals_parallel {p q l m : Vec} (hpq : p ×₃ q ≠ 0)
    (hpl : p ⬝ᵥ l = 0) (hpm : p ⬝ᵥ m = 0)
    (hql : q ⬝ᵥ l = 0) (hqm : q ⬝ᵥ m = 0) : l ×₃ m = 0 := by
  by_contra different
  have hp : p ×₃ (l ×₃ m) = 0 := by simp [cross_triple, hpl, hpm]
  have hq : q ×₃ (l ×₃ m) = 0 := by simp [cross_triple, hql, hqm]
  obtain ⟨a, pa⟩ := (cross_zero_iff_multiple different).mp (by rw [← cross_anticomm, hp, neg_zero])
  obtain ⟨b, qb⟩ := (cross_zero_iff_multiple different).mp (by rw [← cross_anticomm, hq, neg_zero])
  exact hpq (by simp [pa, qb, LinearMap.map_smul])

/-- If every pair of points has a joining line, injectivity forces every
unspecified point-line pair to be nonincident. -/
theorem embedding_gives_incidence {P L : Type*} {I : P → L → Prop}
    (joined : ∀ p q, p ≠ q → ∃ l, I p l ∧ I q l)
    (occupied : ∀ l, ∃ p, I p l) {v : P ⊕ L → Vec}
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

private theorem simultaneous_nonroots {ι : Type*} [Fintype ι]
    (f : ι → ℝ[X]) (nonzero : ∀ i, f i ≠ 0) : ∃ t : ℝ, ∀ i, (f i).eval t ≠ 0 := by
  classical
  by_contra! missing
  have product_ne : (∏ i, f i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => nonzero i
  apply product_ne
  apply Polynomial.zero_of_eval_zero
  intro t
  obtain ⟨i, root⟩ := missing t
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) root

private noncomputable def quadratic (a b c : ℝ) : ℝ[X] :=
  C a * X ^ (0 : ℕ) + C b * X ^ (1 : ℕ) + C c * X ^ (2 : ℕ)

private theorem eval_quadratic (a b c t : ℝ) :
    (quadratic a b c).eval t = a + b * t + c * t ^ 2 := by
  simp [quadratic]

private theorem quadratic_ne_zero {a b c : ℝ} (hc : c ≠ 0) : quadratic a b c ≠ 0 := by
  intro eq
  have coeff := congrArg (fun p : ℝ[X] => p.coeff 2) eq
  exact hc (by simpa [quadratic, coeff_add, coeff_C_mul_X_pow] using coeff)

private noncomputable def firstDirection (t : ℝ) : Vec := ![1, t, t ^ 2]

private noncomputable def secondDirection (t : ℝ) : Vec := ![-t - t ^ 4, 1, t ^ 2]

private noncomputable def pointPolynomial (p : Vec) : ℝ[X] :=
  quadratic (p 1) (-p 0) (p 2) + C (-p 0) * X ^ (4 : ℕ)

private theorem pointPolynomial_ne {p : Vec} (hp : p ≠ 0) : pointPolynomial p ≠ 0 := by
  intro eq
  have h0 := congrArg (fun f : ℝ[X] => f.coeff 4) eq
  have h1 := congrArg (fun f : ℝ[X] => f.coeff 0) eq
  have h2 := congrArg (fun f : ℝ[X] => f.coeff 2) eq
  simp [pointPolynomial, quadratic, coeff_add, coeff_C_mul_X_pow] at h0 h1 h2
  apply hp
  funext i
  fin_cases i <;> assumption

private theorem normalPolynomial_ne {n : Vec} (hn : n ≠ 0) :
    quadratic (n 0) (n 1) (n 2) ≠ 0 := by
  intro eq
  have h0 := congrArg (fun f : ℝ[X] => f.coeff 0) eq
  have h1 := congrArg (fun f : ℝ[X] => f.coeff 1) eq
  have h2 := congrArg (fun f : ℝ[X] => f.coeff 2) eq
  simp [quadratic, coeff_add, coeff_C_mul_X_pow] at h0 h1 h2
  apply hn
  funext i
  fin_cases i <;> assumption

private theorem axes {P L : Type*} [Fintype P] [Fintype L]
    (point : P → Vec) (normal : L → Vec)
    (point_ne : ∀ p, point p ≠ 0) (normal_ne : ∀ l, normal l ≠ 0) :
    ∃ u v : Vec, u ≠ 0 ∧ v ≠ 0 ∧ u ⬝ᵥ v = 0 ∧
      (∀ p, v ⬝ᵥ point p ≠ 0) ∧ (∀ l, u ⬝ᵥ normal l ≠ 0) := by
  let f : P ⊕ L → ℝ[X]
    | .inl p => pointPolynomial (point p)
    | .inr l => quadratic (normal l 0) (normal l 1) (normal l 2)
  have nonzero (i : P ⊕ L) : f i ≠ 0 := by
    cases i with
    | inl p => exact pointPolynomial_ne (point_ne p)
    | inr l => exact normalPolynomial_ne (normal_ne l)
  obtain ⟨t, avoid⟩ := simultaneous_nonroots f nonzero
  refine ⟨firstDirection t, secondDirection t, ?_, ?_, ?_, ?_, ?_⟩
  · intro zero
    have coord := congrFun zero 0
    norm_num [firstDirection] at coord
  · intro zero
    have coord := congrFun zero 1
    norm_num [secondDirection] at coord
  · simp [firstDirection, secondDirection, vec3_dotProduct]
    ring
  · intro p
    have value : (f (.inl p)).eval t = secondDirection t ⬝ᵥ point p := by
      simp [f, pointPolynomial, eval_quadratic, secondDirection, vec3_dotProduct, vecHead, vecTail]
      ring
    rw [← value]
    exact avoid (.inl p)
  · intro l
    have value : (f (.inr l)).eval t = firstDirection t ⬝ᵥ normal l := by
      simp [f, eval_quadratic, firstDirection, vec3_dotProduct, vecHead, vecTail]
      ring
    rw [← value]
    exact avoid (.inr l)

private noncomputable def shear (u v : Vec) (s : ℝ) (x : Vec) : Vec :=
  x + (s * (v ⬝ᵥ x)) • u

private theorem shear_keeps_projection {u v : Vec} (h : v ⬝ᵥ u = 0) (t : ℝ) (x : Vec) :
    v ⬝ᵥ shear u v t x = v ⬝ᵥ x := by
  simp [shear, dotProduct_add, dotProduct_smul, h]

private theorem shear_cancel {u v : Vec} (h : v ⬝ᵥ u = 0) (t : ℝ) (x : Vec) :
    shear u v (-t) (shear u v t x) = x := by
  change shear u v t x + (-t * (v ⬝ᵥ shear u v t x)) • u = x
  rw [shear_keeps_projection h]
  simp [shear, neg_smul]

private theorem shear_nonzero {u v : Vec} (h : v ⬝ᵥ u = 0) (t : ℝ) {x : Vec}
    (hx : x ≠ 0) : shear u v t x ≠ 0 := by
  intro zero
  apply hx
  rw [← shear_cancel h t x, zero]
  simp [shear]

private theorem shear_smul (u v : Vec) (t a : ℝ) (x : Vec) :
    shear u v t (a • x) = a • shear u v t x := by
  simp only [shear, dotProduct_smul, smul_eq_mul, smul_add, smul_smul]
  rw [mul_left_comm t a]

private theorem shear_distinct {u v : Vec} (h : v ⬝ᵥ u = 0) (t : ℝ) {x y : Vec}
    (hx : x ≠ 0) (different : x ×₃ y ≠ 0) : shear u v t x ×₃ shear u v t y ≠ 0 := by
  intro same
  obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (shear_nonzero h t hx)).mp same
  have back := congrArg (shear u v (-t)) eq
  rw [shear_smul, shear_cancel h, shear_cancel h] at back
  exact different ((cross_zero_iff_multiple hx).mpr ⟨a, back⟩)

private theorem dual_shear_preserves_dot {u v : Vec} (h : u ⬝ᵥ v = 0) (t : ℝ) (x y : Vec) :
    shear u v t x ⬝ᵥ shear (-v) u t y = x ⬝ᵥ y := by
  simp only [shear, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, dotProduct_neg, h, neg_zero, mul_zero, add_zero]
  rw [dotProduct_comm x v]
  ring

private noncomputable def dotAfterShear (u v x y : Vec) : ℝ[X] :=
  quadratic (x ⬝ᵥ y)
    ((v ⬝ᵥ y) * (x ⬝ᵥ u) + (v ⬝ᵥ x) * (u ⬝ᵥ y))
    ((v ⬝ᵥ x) * (v ⬝ᵥ y) * (u ⬝ᵥ u))

private theorem eval_dotAfterShear (u v x y : Vec) (t : ℝ) :
    (dotAfterShear u v x y).eval t = shear u v t x ⬝ᵥ shear u v t y := by
  rw [dotAfterShear, eval_quadratic]
  simp only [shear, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private noncomputable def projectionDet (u v x y : Vec) : ℝ :=
  (u ⬝ᵥ x) * (v ⬝ᵥ y) - (v ⬝ᵥ x) * (u ⬝ᵥ y)

private noncomputable def detAfterShear (u v x y : Vec) : ℝ[X] :=
  quadratic (projectionDet u v x y)
    ((v ⬝ᵥ x) * (u ⬝ᵥ u) * (v ⬝ᵥ y) - (u ⬝ᵥ x) * (u ⬝ᵥ y) * (v ⬝ᵥ v))
    (-(v ⬝ᵥ x) * (u ⬝ᵥ y) * (u ⬝ᵥ u) * (v ⬝ᵥ v))

private theorem eval_detAfterShear {u v : Vec} (huv : u ⬝ᵥ v = 0) (t : ℝ) (x y : Vec) :
    (detAfterShear u v x y).eval t =
      projectionDet u v (shear u v t x) (shear (-v) u t y) := by
  have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans huv
  simp only [detAfterShear, eval_quadratic, projectionDet, shear, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_neg, huv, hvu, neg_zero, mul_zero, add_zero]
  ring

private theorem projectionDet_nonparallel {u v x y : Vec} (hx : x ≠ 0)
    (det_ne : projectionDet u v x y ≠ 0) : x ×₃ y ≠ 0 := by
  intro parallel
  obtain ⟨a, eq⟩ := (cross_zero_iff_multiple hx).mp parallel
  apply det_ne
  simp only [projectionDet, eq, dotProduct_smul, smul_eq_mul]
  ring

/-- A common projective coordinate change makes the two sets of rays disjoint,
and removes all orthogonal pairs within each set without altering incidences. -/
theorem incidence_gives_faithful_embedding {P L : Type*} [Fintype P] [Fintype L]
    {I : P → L → Prop} {point : P → Vec} {normal : L → Vec}
    (realization : IsIncidenceRealization I point normal) :
    ∃ w : P ⊕ L → Vec, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b) := by
  obtain ⟨u, v, u_ne, v_ne, uv, point_projection, normal_projection⟩ :=
    axes point normal realization.point_nonzero realization.normal_nonzero
  have vu : v ⬝ᵥ u = 0 := (dotProduct_comm v u).trans uv
  have u_neg_v : u ⬝ᵥ (-v) = 0 := by simp [uv]
  have uu : u ⬝ᵥ u ≠ 0 := fun h => u_ne (dotProduct_self_eq_zero.mp h)
  have vv : v ⬝ᵥ v ≠ 0 := fun h => v_ne (dotProduct_self_eq_zero.mp h)
  have neg_vv : (-v : Vec) ⬝ᵥ (-v) ≠ 0 := by simpa using vv
  let checks : (P × P) ⊕ ((L × L) ⊕ (P × L)) → ℝ[X]
    | .inl (p, q) => dotAfterShear u v (point p) (point q)
    | .inr (.inl (l, m)) => dotAfterShear (-v) u (normal l) (normal m)
    | .inr (.inr (p, l)) => detAfterShear u v (point p) (normal l)
  have nonzero (i : (P × P) ⊕ ((L × L) ⊕ (P × L))) : checks i ≠ 0 := by
    rcases i with ⟨p, q⟩ | (⟨l, m⟩ | ⟨p, l⟩)
    · exact quadratic_ne_zero (mul_ne_zero (mul_ne_zero (point_projection p) (point_projection q)) uu)
    · exact quadratic_ne_zero
        (mul_ne_zero (mul_ne_zero (normal_projection l) (normal_projection m)) neg_vv)
    · exact quadratic_ne_zero
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (point_projection p))
          (normal_projection l)) uu) vv)
  obtain ⟨t, avoid⟩ := simultaneous_nonroots checks nonzero
  let p' := fun p => shear u v t (point p)
  let l' := fun l => shear (-v) u t (normal l)
  let w : P ⊕ L → Vec := Sum.elim p' l'
  have pp (p q) : p' p ⬝ᵥ p' q ≠ 0 := by
    simpa [checks, p', eval_dotAfterShear] using avoid (.inl (p, q))
  have ll (l m) : l' l ⬝ᵥ l' m ≠ 0 := by
    simpa [checks, l', eval_dotAfterShear] using avoid (.inr (.inl (l, m)))
  have pl (p l) : p' p ×₃ l' l ≠ 0 := by
    apply projectionDet_nonparallel (shear_nonzero vu t (realization.point_nonzero p))
    simpa [checks, p', l', eval_detAfterShear uv] using avoid (.inr (.inr (p, l)))
  have faithful (a b : P ⊕ L) :
      w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b := by
    rcases a with p | l <;> rcases b with q | m
    · exact iff_false_intro (pp p q)
    · change p' p ⬝ᵥ l' m = 0 ↔ I p m
      simpa only [p', l', dual_shear_preserves_dot uv] using realization.exact_incidence p m
    · change l' l ⬝ᵥ p' q = 0 ↔ I q l
      rw [dotProduct_comm]
      simpa only [p', l', dual_shear_preserves_dot uv] using realization.exact_incidence q l
    · exact iff_false_intro (ll l m)
  refine ⟨w, ⟨?_, ?_, fun a b h => (faithful a b).mpr h⟩, fun a b _ => faithful a b⟩
  · rintro (p | l)
    · exact shear_nonzero vu t (realization.point_nonzero p)
    · exact shear_nonzero u_neg_v t (realization.normal_nonzero l)
  · rintro (p | l) (q | m) different
    · exact shear_distinct vu t (realization.point_nonzero p)
        (realization.point_distinct p q (fun h => different (congrArg Sum.inl h)))
    · exact pl p m
    · change l' l ×₃ p' q ≠ 0
      rw [← cross_anticomm]
      exact neg_ne_zero.mpr (pl q l)
    · exact shear_distinct u_neg_v t (realization.normal_nonzero l)
        (realization.normal_distinct l m (fun h => different (congrArg Sum.inr h)))

/-- The produced graph is equivalent to the exact incidence problem even if
orthogonality is checked only on edges. -/
theorem embeddability_iff_incidence {P L : Type*} [Fintype P] [Fintype L]
    (I : P → L → Prop) (joined : ∀ p q, p ≠ q → ∃ l, I p l ∧ I q l)
    (occupied : ∀ l, ∃ p, I p l) :
    (∃ w, IsEmbedding (incidenceGraph I) w) ↔
      ∃ point normal, IsIncidenceRealization I point normal := by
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

def RealizesTriples {P L : Type*} (I : P → L → Prop) (point : P → Vec) : Prop :=
  (∀ p, point p ≠ 0) ∧ RayInjective point ∧
  ∀ p q r, p ≠ q →
    (point r ⬝ᵥ point p ×₃ point q = 0 ↔ ∃ l, I p l ∧ I q l ∧ I r l)

private theorem incidence_preserves_triples {P L : Type*} {I : P → L → Prop}
    (lines : LineSystem I) {point : P → Vec} {normal : L → Vec}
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
    (lines : LineSystem I) {point : P → Vec} (realizes : RealizesTriples I point) :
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
theorem embeddability_iff_triple_realization {P L : Type*} [Fintype P] [Fintype L]
    (I : P → L → Prop) (lines : LineSystem I) :
    (∃ w, IsEmbedding (incidenceGraph I) w) ↔ ∃ point, RealizesTriples I point := by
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

theorem faithful_embeddability_iff_triple_realization {P L : Type*} [Fintype P] [Fintype L]
    (I : P → L → Prop) (lines : LineSystem I) :
    (∃ w, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b)) ↔
      ∃ point, RealizesTriples I point := by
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
