import OrthogonalGuards
import SparseEditHardness
import Mathlib.Combinatorics.Hall.Basic

namespace OrthogonalConventions

open OrthogonalEmbeddability OrthogonalGuards SparseEditReduction Matrix
open scoped Matrix

/-- Distinct Cartesian triples, with no prescribed lengths. -/
def CoordinateEmbedding {V : Type*} (G : SimpleGraph V) (v : V → Vec) : Prop :=
  Function.Injective v ∧ ∀ i j, G.Adj i j → v i ⬝ᵥ v j = 0

theorem weak_iff_distinct_nonzero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasOrthogonalVectors G ↔ ∃ v, CoordinateEmbedding G v ∧ ∀ i, v i ≠ 0 := by
  constructor
  · rintro ⟨u,unit,orth⟩
    let code := Fintype.equivFin V
    let r (i : V) : ℝ := (code i).val + 1
    have pos (i : V) : 0 < r i := by dsimp [r]; positivity
    let v (i : V) := r i • u i
    have sq (i : V) : v i ⬝ᵥ v i = (r i)^2 := by
      simp [v,smul_dotProduct,dotProduct_smul,unit,pow_two]
    refine ⟨v, ⟨?_, ?_⟩, ?_⟩
    · intro i j h
      have hsq := (sq i).symm.trans ((congrArg (fun x : Vec => x ⬝ᵥ x) h).trans (sq j))
      have eq := (sq_eq_sq_iff_abs_eq_abs _ _).mp hsq
      rw [abs_of_pos (pos i), abs_of_pos (pos j)] at eq
      apply code.injective
      apply Fin.ext
      have rEq : ((code i).val : ℝ) = (code j).val := by
        dsimp [r] at eq
        linarith
      exact_mod_cast rEq
    · intro i j h
      simp [v,smul_dotProduct,dotProduct_smul,orth i j h]
    · intro i eq
      have h := sq i
      rw [eq,zero_dotProduct] at h
      exact (pow_ne_zero _ (pos i).ne') h.symm
  · rintro ⟨v,⟨_,edges⟩,nonzero⟩
    exact ⟨fun i => normalize (v i), fun i => normalize_unit (nonzero i),
      fun i j h => normalize_dot (edges i j h)⟩

/-- A zero vector can be used once when coordinate triples must be distinct,
so one of two disjoint copies supplies a nonzero orthogonality witness. -/
theorem weak_iff_distinct_on_two_copies {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasOrthogonalVectors G ↔ ∃ v, CoordinateEmbedding (G.sum G) v := by
  constructor
  · rintro ⟨v,u,e⟩
    have both : HasOrthogonalVectors (G.sum G) := by
      refine ⟨Sum.elim v v, ?_, ?_⟩
      · rintro (i | i) <;> exact u i
      · rintro (i | i) (j | j) adj
        · exact e i j adj
        · simp at adj
        · simp at adj
        · exact e i j adj
    obtain ⟨w,embed,_⟩ := (weak_iff_distinct_nonzero _).mp both
    exact ⟨w,embed⟩
  · rintro ⟨v,inj,edges⟩
    by_cases nonzero : ∀ i, v (Sum.inl i) ≠ 0
    · exact ⟨fun i => normalize (v (.inl i)), fun i => normalize_unit (nonzero i),
        fun i j h => normalize_dot (edges (.inl i) (.inl j) h)⟩
    · push_neg at nonzero
      obtain ⟨i,zero⟩ := nonzero
      refine ⟨fun j => normalize (v (.inr j)), ?_,
        fun j k h => normalize_dot (edges (.inr j) (.inr k) h)⟩
      intro j
      apply normalize_unit
      intro zero'
      exact Sum.inl_ne_inr (inj (zero.trans zero'.symm))

/-- Replace every vertex by two independent copies. Each original edge
induces all four edges between its two pairs of copies. -/
def twinGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  G.comap Prod.fst

open Classical in
private noncomputable def direction (v : Vec) : Finset Vec := {v, -v}

private theorem direction_eq_iff (u v : Vec) :
    direction u = direction v ↔ u = v ∨ u = -v := by
  classical
  constructor
  · intro h
    have mem : u ∈ direction u := Finset.mem_insert_self _ _
    rw [h] at mem
    simpa [direction] using mem
  · rintro (rfl | eq)
    · rfl
    · ext w
      simp [direction, eq, or_comm]

private theorem parallel_unit_vectors {u v : Vec} (hu : UnitVector u) (hv : UnitVector v)
    (parallel : u ×₃ v = 0) : v = u ∨ v = -u := by
  obtain ⟨c, eq⟩ := (cross_zero_iff_multiple hu.ne_zero).mp parallel
  have unit : c ^ 2 = (1 : ℝ) ^ 2 := by
    change v ⬝ᵥ v = 1 at hv
    rw [eq, smul_dotProduct, dotProduct_smul, show u ⬝ᵥ u = 1 from hu] at hv
    simpa [pow_two] using hv
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp unit with one | neg
  · exact Or.inl (by simp [eq, one])
  · exact Or.inr (by simp [eq, neg])

/-- Hall's theorem selects one copy per vertex on pairwise distinct
directions. A direction can occur at most twice in an injective unit assignment. -/
private theorem choose_twin_directions {V : Type*} (u : V × Bool → Vec)
    (inj : Function.Injective u) :
    ∃ b : V → Bool, Function.Injective (fun i => direction (u (i, b i))) := by
  classical
  let q (x : V × Bool) := direction (u x)
  let choices (i : V) : Finset (Finset Vec) := {q (i, false), q (i, true)}
  have hall (s : Finset V) : s.card ≤ (s.biUnion choices).card := by
    let copies := s.product (Finset.univ : Finset Bool)
    have union : copies.image q = s.biUnion choices := by
      ext d
      constructor
      · intro h
        obtain ⟨⟨i,b⟩, hi, rfl⟩ := Finset.mem_image.mp h
        refine Finset.mem_biUnion.mpr ⟨i, (Finset.mem_product.mp hi).1, ?_⟩
        cases b <;> simp [choices]
      · intro h
        obtain ⟨i, hi, hd⟩ := Finset.mem_biUnion.mp h
        rcases (show d = q (i, false) ∨ d = q (i, true) by simpa [choices] using hd) with h | h
        · exact Finset.mem_image.mpr ⟨(i, false), Finset.mem_product.mpr ⟨hi, by simp⟩, h.symm⟩
        · exact Finset.mem_image.mpr ⟨(i, true), Finset.mem_product.mpr ⟨hi, by simp⟩, h.symm⟩
    have capacity (d : Finset Vec) (hd : d ∈ copies.image q) :
        (copies.filter fun p => q p = d).card ≤ 2 := by
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hd
      let fiber := copies.filter fun p => q p = d
      calc
        fiber.card = (fiber.image u).card := (Finset.card_image_of_injective _ inj).symm
        _ ≤ (direction (u a)).card := by
          apply Finset.card_le_card
          intro w hw
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hw
          have same : direction (u b) = direction (u a) := (Finset.mem_filter.mp hb).2.trans ha.symm
          rw [← same]
          exact Finset.mem_insert_self _ _
        _ ≤ 2 := by
          unfold direction
          exact (Finset.card_insert_le _ _).trans (by simp)
    have bound := Finset.card_le_mul_card_image copies 2 capacity
    rw [union] at bound
    have size : copies.card = s.card * 2 := by simp [copies]
    omega
  obtain ⟨f, hf, mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
  have exists_sign (i : V) : ∃ b : Bool, q (i,b) = f i := by
    rcases (show f i = q (i, false) ∨ f i = q (i, true) by simpa [choices] using mem i) with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  choose b hb using exists_sign
  refine ⟨b, fun i j eq => hf ?_⟩
  exact (hb i).symm.trans (eq.trans (hb j))

/-- Distinct unit vectors can use both signs on a direction. The two-copy
construction converts their injectivity to projective injectivity. -/
theorem rays_iff_distinct_unit_on_twins {V : Type*} (G : SimpleGraph V) :
    (∃ v : V → Vec, IsEmbedding G v) ↔
      ∃ u, CoordinateEmbedding (twinGraph G) u ∧ ∀ p, UnitVector (u p) := by
  classical
  constructor
  · rintro ⟨v, h⟩
    let w (i : V) := OrthogonalGuards.normalize (v i)
    let u (p : V × Bool) := if p.2 then -w p.1 else w p.1
    have unit (i : V) : UnitVector (w i) := normalize_unit (h.nonzero i)
    have signed_unit (p : V × Bool) : UnitVector (u p) := by
      rcases p with ⟨i, b⟩
      cases b <;> simpa [u, UnitVector] using unit i
    have multiple (p : V × Bool) : ∃ c : ℝ, c ≠ 0 ∧ u p = c • v p.1 := by
      have pos : 0 ≤ v p.1 ⬝ᵥ v p.1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have nz := (Real.sqrt_pos.2 (lt_of_le_of_ne pos
        (Ne.symm (dotProduct_self_eq_zero.not.mpr (h.nonzero p.1))))).ne'
      rcases p with ⟨i,b⟩
      cases b
      · exact ⟨_, inv_ne_zero nz, rfl⟩
      · exact ⟨_, neg_ne_zero.mpr (inv_ne_zero nz), by simp [u, w, OrthogonalGuards.normalize, neg_smul]⟩
    refine ⟨u, ⟨?_, ?_⟩, signed_unit⟩
    · rintro ⟨i, b⟩ ⟨j, c⟩ eq
      have ij : i = j := by
        by_contra different
        obtain ⟨a, ha, ui⟩ := multiple (i,b)
        obtain ⟨d, hd, uj⟩ := multiple (j,c)
        have cross : u (i,b) ×₃ u (j,c) = 0 := by rw [eq, cross_self]
        rw [ui, uj] at cross
        exact h.distinct i j different (by simpa [LinearMap.map_smul, ha, hd] using cross)
      subst j
      have distinct_sign : w i ≠ -w i := by
        intro neg
        have dot := congrArg (fun x : Vec => x ⬝ᵥ w i) neg
        norm_num [neg_dotProduct, show w i ⬝ᵥ w i = 1 from unit i] at dot
      cases b <;> cases c
      · rfl
      · exact (distinct_sign (by simpa [u] using eq)).elim
      · exact (distinct_sign (by simpa [u] using eq.symm)).elim
      · rfl
    · intro p q edge
      obtain ⟨a, _, ha⟩ := multiple p
      obtain ⟨b, _, hb⟩ := multiple q
      simp [ha, hb, smul_dotProduct, dotProduct_smul, h.orthogonal p.1 q.1 edge]
  · rintro ⟨u, ⟨inj, edges⟩, unit⟩
    obtain ⟨b, distinct⟩ := choose_twin_directions u inj
    refine ⟨fun i => u (i, b i), ⟨fun i => (unit (i, b i)).ne_zero, ?_,
      fun i j e => edges (i, b i) (j, b j) e⟩⟩
    intro i j ne cross
    apply ne
    apply distinct
    have same := parallel_unit_vectors (unit (i, b i)) (unit (j, b j)) cross
    exact ((direction_eq_iff _ _).mpr same).symm

theorem etrInv_iff_distinct_nonzero {n m : ℕ}
    (clauses : Fin m → SparseEditHardness.Clause (Fin n)) :
    SparseEditHardness.Feasible clauses ↔
      ∃ v, CoordinateEmbedding (SparseEditHardness.orthogonalityGraph clauses) v ∧
        ∀ i, v i ≠ 0 :=
  (SparseEditHardness.etrInv_iff_orthogonality clauses).trans (weak_iff_distinct_nonzero _)

theorem etrInv_iff_distinct_zero_allowed {n m : ℕ}
    (clauses : Fin m → SparseEditHardness.Clause (Fin n)) :
    SparseEditHardness.Feasible clauses ↔
      ∃ v, CoordinateEmbedding ((SparseEditHardness.orthogonalityGraph clauses).sum
        (SparseEditHardness.orthogonalityGraph clauses)) v :=
  (SparseEditHardness.etrInv_iff_orthogonality clauses).trans (weak_iff_distinct_on_two_copies _)

end OrthogonalConventions
