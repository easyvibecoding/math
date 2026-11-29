import OrthogonalGuards
import SparseEditReduction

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

end OrthogonalConventions
