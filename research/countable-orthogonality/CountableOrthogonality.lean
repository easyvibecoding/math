import OrthogonalEmbeddability
import Mathlib.Data.Real.Cardinality
import Mathlib.Data.Real.Hyperreal
import Mathlib.Combinatorics.SimpleGraph.Path

namespace CountableOrthogonality

open Matrix OrthogonalEmbeddability
open scoped Matrix

/-- A countable union of finite exceptional root sets does not exhaust the real line. -/
theorem real_polynomial_avoidance {F : Type*} [Field F] (parameter : ℝ ↪ F)
    (ι : Type*) [Countable ι] : PolynomialAvoidance parameter ι := by
  intro f hf
  by_contra! h
  apply Cardinal.not_countable_real
  refine (Set.countable_iUnion fun i =>
    (Polynomial.finite_setOf_isRoot (hf i)).countable.preimage parameter.injective).mono ?_
  intro x _
  obtain ⟨i, hi⟩ := h x
  exact Set.mem_iUnion.mpr ⟨i, hi⟩

/-- In a field admitting an injection from the reals, countable exact incidence
realizations lift to faithful direction-injective orthogonal realizations. -/
theorem countable_incidence_gives_faithful_over {F P L : Type*}
    [Field F] [Countable P] [Countable L] (parameter : ℝ ↪ F)
    {I : P → L → Prop} {point : P → VecOver F} {normal : L → VecOver F}
    (h : IsIncidenceRealization I point normal) :
    ∃ w : P ⊕ L → VecOver F, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, (w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b) := by
  obtain ⟨w, hn, hd, hw⟩ := incidence_gives_faithful_pairing_of_avoidance
    (RingEquiv.refl F) (fun _ => rfl) parameter (fun _ => rfl)
    (real_polynomial_avoidance parameter _) (real_polynomial_avoidance parameter _) h
  exact ⟨w, ⟨hn, hd, fun a b h => (hw a b).mpr h⟩, hw⟩

/-- Countable real incidence systems admit a simultaneous faithful placement. -/
theorem countable_incidence_gives_faithful {P L : Type*} [Countable P] [Countable L]
    {I : P → L → Prop} {point : P → Vec} {normal : L → Vec}
    (h : IsIncidenceRealization I point normal) :
    ∃ w : P ⊕ L → Vec, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, (w a ⬝ᵥ w b = 0 ↔ (incidenceGraph I).Adj a b) :=
  countable_incidence_gives_faithful_over (Function.Embedding.refl ℝ) h

/-- Representatives are normalized at the last nonzero coordinate. The same
coordinate type is used for points and for line normals. -/
inductive ProjectivePoint (K : Type*)
  | affine (x y : K)
  | direction (x : K)
  | east
  deriving DecidableEq

open ProjectivePoint

instance {K : Type*} [Countable K] : Countable (ProjectivePoint K) := by
  let encode : ProjectivePoint K → (K × K) ⊕ (K ⊕ Unit)
    | affine x y => .inl (x, y)
    | direction x => .inr (.inl x)
    | east => .inr (.inr ())
  have injective : Function.Injective encode := by
    intro a b h
    cases a <;> cases b <;> simp_all [encode]
  exact injective.countable

variable {K : Type*} [Field K]

private def rep : ProjectivePoint K → VecOver K
  | affine x y => ![x, y, 1]
  | direction x => ![x, 1, 0]
  | east => ![1, 0, 0]

@[local simp] private theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

private theorem rep_ne (p : ProjectivePoint K) : rep p ≠ 0 := by
  intro h
  cases p with
  | affine => exact one_ne_zero (congrFun h 2)
  | direction => exact one_ne_zero (congrFun h 1)
  | east => exact one_ne_zero (congrFun h 0)

private theorem rep_distinct : RayInjective (rep (K := K)) := by
  intro p q hne hc
  obtain ⟨a, ha⟩ := (cross_zero_iff_multiple (rep_ne p)).mp hc
  have hna : a ≠ 0 := fun h => rep_ne q (by simp [ha, h])
  have h₀ := congrFun ha 0
  have h₁ := congrFun ha 1
  have h₂ := congrFun ha 2
  apply hne
  cases p <;> cases q <;>
    simp_all [rep, cons_val, Pi.smul_apply, smul_eq_mul, hna] <;> aesop

private theorem normalize {v : VecOver K} (hv : v ≠ 0) :
    ∃ p : ProjectivePoint K, ∃ a : K, a ≠ 0 ∧ v = a • rep p := by
  by_cases z : v 2 = 0
  · by_cases y : v 1 = 0
    · have x : v 0 ≠ 0 := by
        intro hx
        apply hv
        funext i
        fin_cases i <;> assumption
      refine ⟨east, v 0, x, ?_⟩
      funext i
      fin_cases i <;> simp [rep, Pi.smul_apply, y, z]
    · refine ⟨direction (v 0 / v 1), v 1, y, ?_⟩
      funext i
      fin_cases i <;> simp [rep, Pi.smul_apply, z, mul_div_cancel₀, y, smul_eq_mul]
  · refine ⟨affine (v 0 / v 2) (v 1 / v 2), v 2, z, ?_⟩
    funext i
    fin_cases i <;> simp [rep, Pi.smul_apply, mul_div_cancel₀, z, smul_eq_mul]

def incident (p l : ProjectivePoint K) : Prop := rep p ⬝ᵥ rep l = 0

def planeGraph (K : Type*) [Field K] : SimpleGraph (ProjectivePoint K ⊕ ProjectivePoint K) :=
  incidenceGraph incident

private theorem raw_points_on (l : ProjectivePoint K) :
    ∃ u v : VecOver K, u ⬝ᵥ rep l = 0 ∧ v ⬝ᵥ rep l = 0 ∧ u ×₃ v ≠ 0 := by
  cases l with
  | affine x y =>
    refine ⟨![1, 0, -x], ![0, 1, -y], ?_, ?_, ?_⟩
    · simp [rep, dotProduct, Fin.sum_univ_three]
    · simp [rep, dotProduct, Fin.sum_univ_three]
    · intro h
      have h' := congrFun h 2
      simp [cross_apply, cons_val] at h'
  | direction x =>
    refine ⟨![0, 0, 1], ![1, -x, 0], ?_, ?_, ?_⟩
    · simp [rep, dotProduct, Fin.sum_univ_three]
    · simp [rep, dotProduct, Fin.sum_univ_three]
    · intro h
      have h' := congrFun h 1
      simp [cross_apply, cons_val] at h'
  | east =>
    refine ⟨![0, 0, 1], ![0, 1, 0], ?_, ?_, ?_⟩
    · simp [rep, dotProduct, Fin.sum_univ_three]
    · simp [rep, dotProduct, Fin.sum_univ_three]
    · intro h
      have h' := congrFun h 0
      simp [cross_apply, cons_val] at h'

theorem lineSystem : LineSystem (incident (K := K)) where
  joins := by
    intro p q h
    obtain ⟨l, a, ha, eq⟩ := normalize (rep_distinct p q h)
    exact ⟨l, by simpa [eq, incident, dotProduct_smul, ha] using dot_self_cross (rep p) (rep q),
      by simpa [eq, incident, dotProduct_smul, ha] using dot_cross_self (rep p) (rep q)⟩
  has_two_points := by
    intro l
    obtain ⟨u, v, hu, hv, hd⟩ := raw_points_on l
    obtain ⟨p, a, ha, pe⟩ := normalize (v := u) (fun z => hd (by simp [z]))
    obtain ⟨q, b, hb, qe⟩ := normalize (v := v) (fun z => hd (by simp [z]))
    refine ⟨p, q, ?_, ?_, ?_⟩
    · rintro rfl
      exact hd (by simp [pe, qe, LinearMap.map_smul, LinearMap.smul_apply])
    · simpa [pe, incident, smul_dotProduct, ha] using hu
    · simpa [qe, incident, smul_dotProduct, hb] using hv
  unique_join := by
    intro p q l m hpq pl ql pm qm
    by_contra h
    exact rep_distinct l m h (common_normals_parallel (rep_distinct p q hpq) pl pm ql qm)

theorem planeGraph_bipartite (a b : ProjectivePoint K ⊕ ProjectivePoint K)
    (h : (planeGraph K).Adj a b) : a.isLeft ≠ b.isLeft := by
  cases a <;> cases b <;> simp_all [planeGraph, incidenceGraph]

theorem planeGraph_no_four_cycle {a b c d : ProjectivePoint K ⊕ ProjectivePoint K}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : (planeGraph K).Adj a b) (hbc : (planeGraph K).Adj b c)
    (hcd : (planeGraph K).Adj c d) (hda : (planeGraph K).Adj d a) : False := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [planeGraph, incidenceGraph]
  · exact hbd (lineSystem.unique_join _ _ _ _ hac hab hbc hda hcd)
  · exact hac (lineSystem.unique_join _ _ _ _ hbd hab hda hbc hcd)

private theorem point_reachable (p q : ProjectivePoint K) :
    (planeGraph K).Reachable (.inl p) (.inl q) := by
  by_cases h : p = q
  · subst q
    exact SimpleGraph.Reachable.refl _
  · obtain ⟨l, pl, ql⟩ := lineSystem.joins p q h
    exact (SimpleGraph.Adj.reachable (G := planeGraph K) (u := .inl p) (v := .inr l) pl).trans
      (SimpleGraph.Adj.reachable (G := planeGraph K) (u := .inr l) (v := .inl q) ql)

theorem planeGraph_connected : (planeGraph K).Connected := by
  letI : Nonempty (ProjectivePoint K ⊕ ProjectivePoint K) := ⟨.inl east⟩
  have reachable (v : ProjectivePoint K ⊕ ProjectivePoint K) :
      (planeGraph K).Reachable (.inl east) v := by
    cases v with
    | inl p => exact point_reachable east p
    | inr l =>
      obtain ⟨p, _, _, hp, _⟩ := lineSystem.has_two_points l
      exact (point_reachable east p).trans (SimpleGraph.Adj.reachable hp)
  exact ⟨fun u v => (reachable u).symm.trans (reachable v)⟩

section FieldRecovery

variable {F : Type*} [Field F]

/-- A faithful incidence realization of the whole projective plane recovers a
field homomorphism by affine-coordinate addition and multiplication. -/
theorem field_of_incidence {point normal : ProjectivePoint K → VecOver F}
    (r : IsIncidenceRealization incident point normal) : Nonempty (K →+* F) := by
  let axes : Fin 3 → ProjectivePoint K := ![east, direction 0, affine 0 0]
  let T : ProjectivePoint K := affine 1 1
  have t_ne (j : Fin 3) : point T ⬝ᵥ normal (axes j) ≠ 0 := by
    intro h
    have he := (r.exact_incidence T (axes j)).mp h
    fin_cases j <;> simp [T, axes, incident, rep, dotProduct, Fin.sum_univ_three] at he
  let A : Matrix (Fin 3) (Fin 3) F :=
    fun i j => normal (axes j) i / (point T ⬝ᵥ normal (axes j))
  let c (p : ProjectivePoint K) := point p ᵥ* A
  have coordinate (p : ProjectivePoint K) (j : Fin 3) :
      c p j = (point p ⬝ᵥ normal (axes j)) / (point T ⬝ᵥ normal (axes j)) := by
    change (∑ i : Fin 3, point p i * (normal (axes j) i / (point T ⬝ᵥ normal (axes j)))) = _
    simp [dotProduct, Finset.sum_div, mul_div_assoc]
  have zero_coord (p : ProjectivePoint K) (j : Fin 3) :
      c p j = 0 ↔ incident p (axes j) := by
    rw [coordinate, div_eq_zero_iff, or_iff_left (t_ne j), r.exact_incidence]
  have collinear (p q s : ProjectivePoint K) (line : VecOver K) (hne : line ≠ 0)
      (hp : rep p ⬝ᵥ line = 0) (hq : rep q ⬝ᵥ line = 0) (hs : rep s ⬝ᵥ line = 0) :
      (c p ×₃ c q) ⬝ᵥ c s = 0 := by
    obtain ⟨l, a, ha, he⟩ := normalize hne
    have edge (u : ProjectivePoint K) (h : rep u ⬝ᵥ line = 0) :
        point u ⬝ᵥ normal l = 0 :=
      (r.exact_incidence u l).mpr (by simpa [incident, he, dotProduct_smul, ha] using h)
    have prod : Matrix.of ![c s, c p, c q] = Matrix.of ![point s, point p, point q] * A := by
      ext i j
      fin_cases i <;> rfl
    have det0 : (Matrix.of ![point s, point p, point q]).det = 0 := by
      change Matrix.det ![point s, point p, point q] = 0
      rw [← triple_product_eq_det, dotProduct_comm (point s)]
      exact collinear_of_incident (r.normal_nonzero l) (edge p hp) (edge q hq) (edge s hs)
    rw [dotProduct_comm, triple_product_eq_det]
    change (Matrix.of ![c s, c p, c q]).det = 0
    rw [prod, det_mul, det0, zero_mul]
  have scaled_collinear (p q s : ProjectivePoint K) (line : VecOver K) (hne : line ≠ 0)
      (hp : rep p ⬝ᵥ line = 0) (hq : rep q ⬝ᵥ line = 0) (hs : rep s ⬝ᵥ line = 0)
      {u v w : VecOver F} {a b d : F}
      (hu : c p = a • u) (hv : c q = b • v) (hw : c s = d • w)
      (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) : (u ×₃ v) ⬝ᵥ w = 0 := by
    have h := collinear p q s line hne hp hq hs
    rw [hu, hv, hw] at h
    exact collinear_of_scaled ha hb hd h
  have vector_ne (v : VecOver K) (i : Fin 3) (hi : v i ≠ 0) : v ≠ 0 :=
    fun h => hi (congrFun h i)
  have affine_ne (x y : K) : c (affine x y) 2 ≠ 0 := by
    rw [ne_eq, zero_coord]
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three]
  have east_ne : c east 0 ≠ 0 := by
    rw [ne_eq, zero_coord]
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three]
  have dir_ne (x : K) : c (direction x) 1 ≠ 0 := by
    rw [ne_eq, zero_coord]
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three]
  have east_y : c east 1 = 0 := (zero_coord east 1).mpr (by
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three])
  have east_z : c east 2 = 0 := (zero_coord east 2).mpr (by
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three])
  have dir_z (x : K) : c (direction x) 2 = 0 := (zero_coord (direction x) 2).mpr (by
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three])
  have north_x : c (direction 0) 0 = 0 := (zero_coord (direction 0) 0).mpr (by
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three])
  have x_zero (y : K) : c (affine 0 y) 0 = 0 := (zero_coord _ _).mpr (by
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three])
  have y_zero (x : K) : c (affine x 0) 1 = 0 := (zero_coord _ _).mpr (by
    simp [axes, incident, rep, dotProduct, Fin.sum_univ_three])
  have east_scale : c east = c east 0 • ![1, 0, 0] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, east_y, east_z]
  have north_scale : c (direction 0) = c (direction 0) 1 • ![0, 1, 0] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, north_x, dir_z]
  have cT : c T = (1 : F) • ![1, 1, 1] := by
    funext j
    rw [coordinate, div_self (t_ne j)]
    fin_cases j <;> simp
  let X (x y : K) := c (affine x y) 0 / c (affine x y) 2
  let Y (x y : K) := c (affine x y) 1 / c (affine x y) 2
  have affine_scale (x y : K) : c (affine x y) = c (affine x y) 2 • ![X x y, Y x y, 1] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, mul_div_cancel₀, smul_eq_mul, X, Y, affine_ne]
  have Xzero (y : K) : X 0 y = 0 := by simp [X, x_zero]
  have Yzero (x : K) : Y x 0 = 0 := by simp [Y, y_zero]
  have vertical (x y : K) : X x y = X x 0 := by
    have h := scaled_collinear (direction 0) (affine x 0) (affine x y) ![1, 0, -x]
      (vector_ne _ 0 one_ne_zero)
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      north_scale (affine_scale x 0) (affine_scale x y) (dir_ne 0) (affine_ne x 0)
      (affine_ne x y)
    simp [cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at h
    linear_combination h
  have horizontal (x y : K) : Y x y = Y 0 y := by
    have h := scaled_collinear east (affine 0 y) (affine x y) ![0, 1, -y]
      (vector_ne _ 1 one_ne_zero)
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      east_scale (affine_scale 0 y) (affine_scale x y) east_ne (affine_ne 0 y) (affine_ne x y)
    simp [cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at h
    linear_combination -h
  have origin_scale : c (affine 0 0) = c (affine 0 0) 2 • ![0, 0, 1] := by
    simpa [Xzero, Yzero] using affine_scale 0 0
  have diag (x : K) : X x 0 = Y 0 x := by
    have h := scaled_collinear (affine 0 0) T (affine x x) ![1, -1, 0]
      (vector_ne _ 0 one_ne_zero)
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [T, rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      origin_scale cT (affine_scale x x) (affine_ne 0 0) one_ne_zero (affine_ne x x)
    simp [cross_apply, dotProduct, Fin.sum_univ_three, cons_val, vertical x x, horizontal x x] at h
    linear_combination -h
  let f (x : K) := X x 0
  have affine_f (x y : K) : c (affine x y) = c (affine x y) 2 • ![f x, f y, 1] := by
    have hx : X x y = f x := vertical x y
    have hy : Y x y = f y := (horizontal x y).trans (diag y).symm
    simpa [hx, hy] using affine_scale x y
  have f0 : f 0 = 0 := Xzero 0
  have f1 : f 1 = 1 := by
    have hx : c (affine 1 1) 0 = 1 := by simpa [T, Pi.smul_apply] using congrFun cT 0
    have hz : c (affine 1 1) 2 = 1 := by simpa [T, Pi.smul_apply] using congrFun cT 2
    have h : X 1 1 = 1 := by simp [X, hx, hz]
    exact (vertical 1 1).symm.trans h
  have diagonal_direction : c (direction 1) = c (direction 1) 1 • ![1, 1, 0] := by
    have h := scaled_collinear (affine 0 0) T (direction 1) ![1, -1, 0]
      (vector_ne _ 0 one_ne_zero)
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [T, rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      origin_scale cT (by simp : c (direction 1) = (1 : F) • c (direction 1))
      (affine_ne 0 0) one_ne_zero one_ne_zero
    simp [cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at h
    have hx : c (direction 1) 0 = c (direction 1) 1 := by linear_combination -h
    funext j
    fin_cases j <;> simp [Pi.smul_apply, hx, dir_z]
  have add (x y : K) : f (x + y) = f x + f y := by
    have h := scaled_collinear (direction 1) (affine x 0) (affine (x + y) y) ![1, -1, -x]
      (vector_ne _ 0 one_ne_zero)
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      diagonal_direction (affine_f x 0) (affine_f (x + y) y) (dir_ne 1) (affine_ne x 0)
      (affine_ne (x + y) y)
    simp [cross_apply, dotProduct, Fin.sum_univ_three, cons_val, f0] at h
    linear_combination h
  have mul (x y : K) : f (x * y) = f x * f y := by
    have h := scaled_collinear (affine 0 0) (affine x 1) (affine (x * y) y) ![1, -x, 0]
      (vector_ne _ 0 one_ne_zero)
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three])
      (by simp [rep, dotProduct, Fin.sum_univ_three, mul_comm x y])
      origin_scale (affine_f x 1) (affine_f (x * y) y) (affine_ne 0 0) (affine_ne x 1)
      (affine_ne (x * y) y)
    simp [cross_apply, dotProduct, Fin.sum_univ_three, cons_val, f1] at h
    linear_combination -h
  exact ⟨{ toFun := f, map_zero' := f0, map_one' := f1, map_add' := add, map_mul' := mul }⟩

theorem field_of_embedding {w : ProjectivePoint K ⊕ ProjectivePoint K → VecOver F}
    (h : IsEmbedding (planeGraph K) w) : Nonempty (K →+* F) :=
  field_of_incidence (embedding_gives_incidence lineSystem.joins (fun l => by
    obtain ⟨p, _, _, hp, _⟩ := lineSystem.has_two_points l
    exact ⟨p, hp⟩) h)

private theorem incidence_of_field (f : K →+* F) :
    IsIncidenceRealization incident (fun p => f ∘ rep p) (fun l => f ∘ rep l) := by
  have ne (v : VecOver K) (hv : v ≠ 0) : f ∘ v ≠ 0 := fun h => hv (by
    funext i
    apply f.injective
    simpa using congrFun h i)
  have inj : RayInjective (fun p : ProjectivePoint K => f ∘ rep p) := by
    intro p q hne h
    have h' : (f ∘ rep p) ×₃ (f ∘ rep q) = f ∘ (rep p ×₃ rep q) := by
      funext i
      fin_cases i <;> simp [cross_apply]
    exact ne _ (rep_distinct p q hne) (h' ▸ h)
  refine ⟨fun p => ne _ (rep_ne p), fun l => ne _ (rep_ne l), inj, inj, ?_⟩
  intro p l
  rw [show (f ∘ rep p) ⬝ᵥ (f ∘ rep l) = f (rep p ⬝ᵥ rep l) from by
    simp [dotProduct, Fin.sum_univ_three], ← f.map_zero, f.injective.eq_iff]
  rfl

end FieldRecovery

/-- A countable projective incidence graph has a direction-injective real
embedding exactly when its field embeds in the reals. That condition also
suffices for a faithful embedding. -/
theorem planeGraph_field_iff [Countable K] :
    (∃ w : ProjectivePoint K ⊕ ProjectivePoint K → Vec, IsEmbedding (planeGraph K) w) ↔
      Nonempty (K →+* ℝ) := by
  constructor
  · rintro ⟨_, h⟩
    exact field_of_embedding h
  · rintro ⟨f⟩
    obtain ⟨w, hw, _⟩ := countable_incidence_gives_faithful (incidence_of_field f)
    exact ⟨w, hw⟩

theorem planeGraph_faithful_of_field [Countable K] (f : K →+* ℝ) :
    ∃ w : ProjectivePoint K ⊕ ProjectivePoint K → Vec, IsEmbedding (planeGraph K) w ∧
      ∀ a b, (w a ⬝ᵥ w b = 0 ↔ (planeGraph K).Adj a b) :=
  countable_incidence_gives_faithful (incidence_of_field f)

/-- Squares above every natural threshold produce a real obstruction. -/
theorem no_real_field_of_square_thresholds (t : K) (h : ∀ n : ℕ, ∃ u : K, u ^ 2 = t - n) :
    ¬ Nonempty (K →+* ℝ) := by
  rintro ⟨f⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (f t)
  obtain ⟨u, hu⟩ := h n
  have he : (f u) ^ 2 = f t - n := by simpa using congrArg f hu
  linarith [sq_nonneg (f u)]

theorem no_real_embedding_of_square_thresholds (t : K)
    (h : ∀ n : ℕ, ∃ u : K, u ^ 2 = t - n) :
    ¬∃ w : ProjectivePoint K ⊕ ProjectivePoint K → Vec, IsEmbedding (planeGraph K) w := by
  rintro ⟨_, he⟩
  exact no_real_field_of_square_thresholds t h (field_of_embedding he)

section FiniteTransfer

open Filter

private theorem germ_scalar_zero (f : ℕ → ℝ) :
    Hyperreal.ofSeq f = 0 ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), f n = 0 :=
  Germ.coe_eq

private def germVector (v : ℕ → Vec) : VecOver Hyperreal :=
  fun i => Hyperreal.ofSeq (fun n => v n i)

private theorem germ_vector_zero (v : ℕ → Vec) :
    germVector v = 0 ↔ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), v n = 0 := by
  simp only [funext_iff, Pi.zero_apply, eventually_all, germVector, germ_scalar_zero]

private theorem germ_dot (u v : ℕ → Vec) :
    germVector u ⬝ᵥ germVector v = Hyperreal.ofSeq (fun n => u n ⬝ᵥ v n) := by
  simp only [vec3_dotProduct, germVector]
  rfl

private theorem germ_cross (u v : ℕ → Vec) :
    germVector u ×₃ germVector v = germVector (fun n => u n ×₃ v n) := by
  funext j
  fin_cases j <;> rfl

/-- A faithful hyperreal placement of a finite graph can be sampled at one
sequence index to give a faithful real placement. -/
theorem finite_faithful_of_hyperreal {V : Type*} [Finite V] {G : SimpleGraph V}
    {w : V → VecOver Hyperreal} (h : IsEmbedding G w)
    (faithful : ∀ a b, w a ⬝ᵥ w b = 0 ↔ G.Adj a b) :
    ∃ u : V → Vec, IsEmbedding G u ∧ ∀ a b, u a ⬝ᵥ u b = 0 ↔ G.Adj a b := by
  choose seq repr using Hyperreal.ofSeq_surjective
  let eval (n : ℕ) (a : V) : Vec := fun i => seq (w a i) n
  have rwv (a : V) : germVector (fun n => eval n a) = w a := funext fun i => repr (w a i)
  have nonzero (a : V) : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), eval n a ≠ 0 :=
    Ultrafilter.eventually_not.mpr (fun hz => h.nonzero a (rwv a ▸ (germ_vector_zero _).mpr hz))
  have distinct (a b : V) :
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a ≠ b → eval n a ×₃ eval n b ≠ 0 := by
    by_cases eq : a = b
    · exact Eventually.of_forall (fun _ neq => (neq eq).elim)
    refine (Ultrafilter.eventually_not.mpr ?_).mono (fun _ hn _ => hn)
    intro parallel
    apply h.distinct a b eq
    rw [← rwv a, ← rwv b, germ_cross]
    exact (germ_vector_zero _).mpr parallel
  have exact_edges (a b : V) :
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), eval n a ⬝ᵥ eval n b = 0 ↔ G.Adj a b := by
    have eq := germ_dot (fun n => eval n a) (fun n => eval n b)
    rw [rwv a, rwv b] at eq
    by_cases edge : G.Adj a b
    · simpa only [edge, iff_true] using
        (germ_scalar_zero _).mp (eq ▸ (faithful a b).mpr edge)
    · simp only [edge, iff_false]
      exact Ultrafilter.eventually_not.mpr (fun hz =>
        edge ((faithful a b).mp (eq.symm ▸ (germ_scalar_zero _).mpr hz)))
  have all_nonzero : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ a, eval n a ≠ 0 :=
    eventually_all.mpr nonzero
  have all_distinct : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ a b : V, a ≠ b → eval n a ×₃ eval n b ≠ 0 :=
    eventually_all.mpr (fun a => eventually_all.mpr (distinct a))
  have all_edges : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ∀ a b : V, eval n a ⬝ᵥ eval n b = 0 ↔ G.Adj a b :=
    eventually_all.mpr (fun a => eventually_all.mpr (exact_edges a))
  obtain ⟨n, hn, hd, he⟩ := (all_nonzero.and (all_distinct.and all_edges)).exists
  exact ⟨eval n, ⟨hn, hd, fun a b h => (he a b).mpr h⟩, he⟩

private noncomputable def hyperRoot (n : ℕ) : Hyperreal :=
  Hyperreal.ofSeq (fun k => Real.sqrt ((k : ℝ) - n))

private theorem hyper_root_sq (n : ℕ) : hyperRoot n ^ 2 = Hyperreal.omega - n := by
  change (↑(fun k : ℕ => Real.sqrt ((k : ℝ) - n) ^ (2 : ℕ)) :
    Germ (hyperfilter ℕ : Filter ℕ) ℝ) = ↑(fun k : ℕ => (k : ℝ) - n)
  exact Germ.coe_eq.mpr (Nat.hyperfilter_le_atTop ((eventually_ge_atTop n).mono fun k hk =>
    Real.sq_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr hk))))

/-- Terms using the infinite element and its square thresholds. -/
private inductive ThresholdTerm
  | zero
  | one
  | infinite
  | root (n : ℕ)
  | add (a b : ThresholdTerm)
  | mul (a b : ThresholdTerm)
  | neg (a : ThresholdTerm)
  | inv (a : ThresholdTerm)

private def ThresholdTerm.encode : ThresholdTerm → ℕ
  | .zero => Nat.pair 0 0
  | .one => Nat.pair 1 0
  | .infinite => Nat.pair 2 0
  | .root n => Nat.pair 3 n
  | .add a b => Nat.pair 4 (Nat.pair (ThresholdTerm.encode a) (ThresholdTerm.encode b))
  | .mul a b => Nat.pair 5 (Nat.pair (ThresholdTerm.encode a) (ThresholdTerm.encode b))
  | .neg a => Nat.pair 6 (ThresholdTerm.encode a)
  | .inv a => Nat.pair 7 (ThresholdTerm.encode a)

private instance : Countable ThresholdTerm := by
  have injective : Function.Injective ThresholdTerm.encode := by
    intro a
    induction a <;> intro b he <;> cases b <;> simp_all [ThresholdTerm.encode, Nat.pair_eq_pair] <;> aesop
  exact injective.countable

private noncomputable def ThresholdTerm.eval : ThresholdTerm → Hyperreal
  | .zero => 0
  | .one => 1
  | .infinite => Hyperreal.omega
  | .root n => hyperRoot n
  | .add a b => ThresholdTerm.eval a + ThresholdTerm.eval b
  | .mul a b => ThresholdTerm.eval a * ThresholdTerm.eval b
  | .neg a => -ThresholdTerm.eval a
  | .inv a => (ThresholdTerm.eval a)⁻¹

private noncomputable def thresholdField : Subfield Hyperreal where
  carrier := Set.range ThresholdTerm.eval
  zero_mem' := ⟨.zero, rfl⟩
  one_mem' := ⟨.one, rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.add a b, by simp [ThresholdTerm.eval, ha, hb]⟩
  mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨.mul a b, by simp [ThresholdTerm.eval, ha, hb]⟩
  neg_mem' := fun ⟨a, ha⟩ => ⟨.neg a, by simp [ThresholdTerm.eval, ha]⟩
  inv_mem' := fun _ ⟨a, ha⟩ => ⟨.inv a, by simp [ThresholdTerm.eval, ha]⟩

private theorem countable_thresholdField : Countable ↥thresholdField :=
  (Set.countable_range ThresholdTerm.eval).to_subtype

/-- Countable direction-injective orthogonal realizability fails compactness
even for connected bipartite graphs without four-cycles and with faithful
realizations on all finite induced subgraphs. -/
theorem noncompactness :
    ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (side : V → Bool),
      G.Connected ∧ (∀ a b, G.Adj a b → side a ≠ side b) ∧
      (∀ a b c d, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) ∧
      (∀ s : Finset V, ∃ u : ↥(s : Set V) → Vec, IsEmbedding (G.induce s) u ∧
        ∀ a b, u a ⬝ᵥ u b = 0 ↔ (G.induce s).Adj a b) ∧
      ¬∃ w : V → Vec, IsEmbedding G w := by
  letI := countable_thresholdField
  let P := ProjectivePoint ↥thresholdField
  refine ⟨P ⊕ P, inferInstance, planeGraph ↥thresholdField, Sum.isLeft, planeGraph_connected,
    planeGraph_bipartite, fun _ _ _ _ => planeGraph_no_four_cycle, ?_, ?_⟩
  · intro s
    let parameter : ℝ ↪ Hyperreal := ⟨Hyperreal.ofReal, fun _ _ e => Hyperreal.coe_eq_coe.mp e⟩
    obtain ⟨w, hw, faithful⟩ := countable_incidence_gives_faithful_over parameter
      (incidence_of_field thresholdField.subtype)
    exact finite_faithful_of_hyperreal
      (w := fun (a : ↥(s : Set (P ⊕ P))) => w a.val)
      ⟨fun a => hw.nonzero a.val,
        fun a b ne => hw.distinct a.val b.val (fun eq => ne (Subtype.ext eq)),
        fun a b h => hw.orthogonal a.val b.val h⟩
      (fun a b => faithful a.val b.val)
  · let t : ↥thresholdField := ⟨Hyperreal.omega, ⟨.infinite, rfl⟩⟩
    refine no_real_embedding_of_square_thresholds t (fun n => ?_)
    refine ⟨⟨hyperRoot n, ⟨.root n, rfl⟩⟩, Subtype.ext ?_⟩
    change hyperRoot n ^ 2 = Hyperreal.omega - n
    exact hyper_root_sq n

end FiniteTransfer

section TreeSigns

/-- Strict positivity can always be achieved by amplifying one positive term
in a finite weighted sum of this form. -/
theorem positive_weighted_sum_iff {I : Type*} [Fintype I] (a : I → ℝ) :
    (∃ z : I → ℝ, (∀ i, 0 < z i) ∧ 0 < ∑ i, z i ^ 2 * a i) ↔ ∃ i, 0 < a i := by
  classical
  constructor
  · rintro ⟨z, _, hz⟩
    by_contra! nonpos
    exact (not_lt_of_ge (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (nonpos i))) hz
  · rintro ⟨i, hi⟩
    let rest := ∑ j ∈ (Finset.univ : Finset I).erase i, a j
    let amp := (|rest| + 1) / a i
    have hamp : 0 < amp := div_pos (by positivity) hi
    let z (j : I) := if j = i then Real.sqrt amp else 1
    refine ⟨z, fun j => ?_, ?_⟩
    · by_cases h : j = i <;> simp [z, h, Real.sqrt_pos.2 hamp]
    have others : ∑ j ∈ (Finset.univ : Finset I).erase i, z j ^ 2 * a j = rest := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [z, (Finset.mem_erase.1 hj).1]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), others]
    have at_i : z i ^ 2 * a i = |rest| + 1 := by
      rw [show z i = Real.sqrt amp by simp [z], Real.sq_sqrt hamp.le]
      exact div_mul_cancel₀ _ hi.ne'
    rw [at_i]
    linarith [neg_abs_le rest]

def intervalProduct (x : ℝ) (a : ℕ) : ℝ :=
  (x - a) * (x - a - 1)

/-- Its positive region parses a forbidden digit as inequality of floors. -/
theorem intervalProduct_pos_iff (x : ℝ) (a : ℕ) (hx : 0 ≤ x) (hn : ∀ n : ℕ, x ≠ n) :
    0 < intervalProduct x a ↔ ⌊x⌋₊ ≠ a := by
  by_cases h : ⌊x⌋₊ = a
  · have bounds := (Nat.floor_eq_iff hx).mp h
    have neg : intervalProduct x a < 0 := mul_neg_of_pos_of_neg
      (sub_pos.2 (lt_of_le_of_ne bounds.1 (Ne.symm (hn a)))) (by linarith [bounds.2])
    simp [h, not_lt_of_ge neg.le]
  · refine iff_of_true ?_ h
    by_cases below : x < a
    · exact mul_pos_of_neg_of_neg (sub_neg.2 below) (by linarith)
    · have above : (a : ℝ) + 1 ≤ x := le_of_not_gt (fun lt =>
        h ((Nat.floor_eq_iff hx).mpr ⟨le_of_not_gt below, lt⟩))
      have strict : (a : ℝ) + 1 < x := lt_of_le_of_ne above (Ne.symm (by simpa using hn (a + 1)))
      exact mul_pos (by linarith) (by linarith)

/-- The real sign constraints for forbidden finite words have a solution
exactly when the allowed words admit an infinite branch. -/
theorem branch_iff_real_sign_system (T : ∀ n, (Fin n → ℕ) → Prop) :
    (∃ b : ℕ → ℕ, ∀ n, T n (fun i => b i)) ↔
      ∃ x : ℕ → ℝ, (∀ i, 0 ≤ x i) ∧ (∀ i a : ℕ, x i ≠ a) ∧
        ∀ n (word : Fin n → ℕ), ¬T n word →
          ∃ z : Fin n → ℝ, (∀ i, 0 < z i) ∧ 0 < ∑ i, z i ^ 2 * intervalProduct (x i) (word i) := by
  classical
  constructor
  · rintro ⟨b, hb⟩
    let x (i : ℕ) := (b i : ℝ) + 1 / 2
    have hx (i : ℕ) : 0 ≤ x i := by dsimp [x]; positivity
    have floor (i : ℕ) : ⌊x i⌋₊ = b i := (Nat.floor_eq_iff (hx i)).mpr
      (by dsimp [x]; constructor <;> linarith)
    have hn (i a : ℕ) : x i ≠ a := by
      intro eq
      have ha : ⌊x i⌋₊ = a := by simp [eq]
      rw [← (floor i).symm.trans ha] at eq
      dsimp [x] at eq
      linarith
    refine ⟨x, hx, hn, fun n word forbidden => (positive_weighted_sum_iff _).2 ?_⟩
    have different : ∃ i : Fin n, b i ≠ word i := by
      by_contra! eq
      have same : (fun i : Fin n => b i) = word := funext eq
      exact forbidden (same ▸ hb n)
    obtain ⟨i, hi⟩ := different
    exact ⟨i, (intervalProduct_pos_iff _ _ (hx i) (hn i)).2 (by rwa [floor i])⟩
  · rintro ⟨x, hx, hn, valid⟩
    have follows (n : ℕ) : T n (fun i : Fin n => ⌊x i⌋₊) := by
      apply Classical.byContradiction
      intro rejected
      obtain ⟨i, hi⟩ := (positive_weighted_sum_iff _).1 (valid n _ rejected)
      exact (intervalProduct_pos_iff _ _ (hx i) (hn i)).1 hi rfl
    exact ⟨fun i => ⌊x i⌋₊, follows⟩

end TreeSigns

end CountableOrthogonality
