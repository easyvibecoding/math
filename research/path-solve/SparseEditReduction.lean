import SparseEdits
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.LeftRightLim

namespace SparseEditReduction

open scoped BigOperators Matrix Topology
open Filter

variable {ι n p : Type*} [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]

/-- An identity-baseline affine matrix for the specified edit support. -/
def pencil (A : ι → Matrix n n ℝ) (s : Finset ι) (z : ι → ℝ) : Matrix n n ℝ :=
  1 + ∑ i ∈ s, z i • A i

/-- The selected scalar voltage minus its voltage at the reference. -/
noncomputable def correction (M : Matrix n n ℝ) (h : n → ℝ) : ℝ :=
  dotProduct h (M⁻¹.mulVec h - h)

def editMatrices (w : ι → n → ℝ) (i : ι) : Matrix n n ℝ :=
  Matrix.vecMulVec (w i) (w i)

/-- Exactness requires a regular solve at every allowed nonnegative query.
The reference subtraction allows one fixed scalar feedthrough. -/
def HasRealization (w : ι → n → ℝ) (h : n → ℝ) (allows : Finset ι → Prop)
    (p : Type*) [Fintype p] [DecidableEq p] : Prop :=
  ∃ (A : ι → Matrix p p ℝ) (c : p → ℝ),
    (∀ i, (A i)ᵀ = A i) ∧
      ∀ s, allows s → ∀ z, (∀ i ∈ s, 0 ≤ z i) →
        IsUnit (pencil A s z).det ∧
        correction (pencil A s z) c = correction (pencil (editMatrices w) s z) h

/-- The port overlaps, the edit norms and all co-occurring entries of the
Gram matrix. The port norm is free. -/
def HasGramVectors (w : ι → n → ℝ) (h : n → ℝ) (allows : Finset ι → Prop)
    (p : Type*) [Fintype p] : Prop :=
  ∃ (v : ι → p → ℝ) (c : p → ℝ),
    (∀ i, dotProduct c (v i) = dotProduct (w i) h) ∧
      ∀ s, allows s → ∀ i ∈ s, ∀ j ∈ s, dotProduct (v i) (v j) = dotProduct (w i) (w j)

/-- Reference-subtracted exactness is exactly total voltage agreement with
one query-independent constant feedthrough. -/
theorem realization_iff_affine_voltage (w : ι → n → ℝ) (h : n → ℝ)
    (allows : Finset ι → Prop) (empty : allows ∅) :
    HasRealization w h allows p ↔
      ∃ (A : ι → Matrix p p ℝ) (c : p → ℝ) (γ : ℝ), (∀ i, (A i)ᵀ = A i) ∧
        ∀ s, allows s → ∀ z, (∀ i ∈ s, 0 ≤ z i) →
          IsUnit (pencil A s z).det ∧
          γ + dotProduct c ((pencil A s z)⁻¹.mulVec c) =
            dotProduct h ((pencil (editMatrices w) s z)⁻¹.mulVec h) := by
  constructor
  · rintro ⟨A, c, symm, correct⟩
    refine ⟨A, c, dotProduct h h - dotProduct c c, symm, ?_⟩
    intro s hs z nn
    obtain ⟨unit, eq⟩ := correct s hs z nn
    refine ⟨unit, ?_⟩
    simp only [correction, dotProduct_sub] at eq
    linarith
  · rintro ⟨A, c, γ, symm, correct⟩
    have base := (correct ∅ empty (fun _ => 0) (fun _ _ => le_rfl)).2
    simp [pencil] at base
    refine ⟨A, c, symm, ?_⟩
    intro s hs z nn
    obtain ⟨unit, eq⟩ := correct s hs z nn
    refine ⟨unit, ?_⟩
    simp only [correction, dotProduct_sub]
    linarith

omit [DecidableEq n] in
private theorem rank_one_mulVec (w x : n → ℝ) :
    (Matrix.vecMulVec w w).mulVec x = dotProduct w x • w := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem pencil_mulVec (w : ι → n → ℝ) (s : Finset ι) (z : ι → ℝ) (x : n → ℝ) :
    (pencil (editMatrices w) s z).mulVec x = PatchTemplates.shifted w z s x := by
  classical
  simp only [pencil, PatchTemplates.shifted, Matrix.add_mulVec, Matrix.one_mulVec, add_right_inj]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, ih]
    simp only [editMatrices, rank_one_mulVec, smul_smul]

theorem positive_pencil (w : ι → n → ℝ) (s : Finset ι) (z : ι → ℝ)
    (nonnegative : ∀ i ∈ s, 0 ≤ z i) : IsUnit (pencil (editMatrices w) s z).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y same
  simp only [pencil_mulVec] at same
  exact PatchTemplates.shifted_injective w z s nonnegative same

private theorem solution (M : Matrix n n ℝ) (h : n → ℝ) (regular : IsUnit M.det) :
    M.mulVec (M⁻¹.mulVec h) = h := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ regular, Matrix.one_mulVec]

omit [Fintype n] [DecidableEq n] in
private theorem rank_one_symmetric (w : ι → n → ℝ) (i : ι) :
    (editMatrices w i)ᵀ = editMatrices w i := by
  ext j k
  exact mul_comm _ _

private theorem state_continuous_at_zero (B : Matrix n n ℝ) (h : n → ℝ) :
    ContinuousAt (fun t : ℝ => ((1 + t • B : Matrix n n ℝ)⁻¹).mulVec h) 0 := by
  let P := fun t : ℝ => (1 + t • B : Matrix n n ℝ)
  have regular : (P 0).det ≠ 0 := by simp [P]
  have inv_at : ContinuousAt Inv.inv (P 0) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ regular
  have cont : Continuous P := by
    unfold P
    fun_prop
  have evaluate : Continuous (fun M : Matrix n n ℝ => M.mulVec h) :=
    continuous_id.matrix_mulVec continuous_const
  exact evaluate.continuousAt.comp (inv_at.comp cont.continuousAt)

omit [DecidableEq n] in
private theorem continuous_apply_matrix (B : Matrix n n ℝ) : Continuous B.mulVec :=
  continuous_const.matrix_mulVec continuous_id

omit [DecidableEq n] in
private theorem continuous_observe (h : n → ℝ) : Continuous (dotProduct h) :=
  continuous_const.matrix_dotProduct continuous_id

private theorem equal_at_zero {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0) (same : ∀ t > 0, f t = g t) :
    f 0 = g 0 := by
  letI : NeBot (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := inferInstance
  apply tendsto_nhds_unique_of_eventuallyEq
    (l := 𝓝[Set.Ioi (0 : ℝ)] 0) hf.continuousWithinAt hg.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with t ht
  exact same t ht

private theorem state_delta (B : Matrix n n ℝ) (h : n → ℝ) (t : ℝ)
    (regular : IsUnit (1 + t • B : Matrix n n ℝ).det) :
    let x := ((1 + t • B : Matrix n n ℝ)⁻¹).mulVec h
    x - h = -(t • B.mulVec x) := by
  intro x
  have solves := solution (1 + t • B) h regular
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec_assoc] at solves
  change x + t • B.mulVec x = h at solves
  rw [← solves]
  abel

/-- Equal exact scalar responses on a positive ray force its first two
moments. Dividing the solve identity twice and taking limits avoids any
assumption that the entries of the competing pencil are rank one. -/
theorem ray_moments (B : Matrix n n ℝ) (C : Matrix p p ℝ) (h : n → ℝ) (c : p → ℝ)
    (same : ∀ t : ℝ, 0 < t →
      IsUnit (1 + t • B : Matrix n n ℝ).det ∧
      IsUnit (1 + t • C : Matrix p p ℝ).det ∧
      correction (1 + t • B) h = correction (1 + t • C) c) :
    dotProduct h (B.mulVec h) = dotProduct c (C.mulVec c) ∧
      dotProduct h (B.mulVec (B.mulVec h)) = dotProduct c (C.mulVec (C.mulVec c)) := by
  let x := fun t : ℝ => ((1 + t • B : Matrix n n ℝ)⁻¹).mulVec h
  let y := fun t : ℝ => ((1 + t • C : Matrix p p ℝ)⁻¹).mulVec c
  have hx : ContinuousAt x 0 := state_continuous_at_zero B h
  have hy : ContinuousAt y 0 := state_continuous_at_zero C c
  have x0 : x 0 = h := by simp [x]
  have y0 : y 0 = c := by simp [y]
  have first (t : ℝ) (ht : 0 < t) : dotProduct h (B.mulVec (x t)) = dotProduct c (C.mulVec (y t)) := by
    obtain ⟨breg, creg, eq⟩ := same t ht
    change dotProduct h (x t - h) = dotProduct c (y t - c) at eq
    rw [state_delta B h t breg, state_delta C c t creg] at eq
    simp only [dotProduct_neg, dotProduct_smul, smul_eq_mul, neg_inj] at eq
    exact mul_left_cancel₀ ht.ne' eq
  have hcX : ContinuousAt (fun t => B.mulVec (x t)) 0 := (continuous_apply_matrix B).continuousAt.comp hx
  have hcY : ContinuousAt (fun t => C.mulVec (y t)) 0 := (continuous_apply_matrix C).continuousAt.comp hy
  have first0 := equal_at_zero ((continuous_observe h).continuousAt.comp hcX)
    ((continuous_observe c).continuousAt.comp hcY) first
  simp only [Function.comp_apply, x0, y0] at first0
  refine ⟨first0, ?_⟩
  have second (t : ℝ) (ht : 0 < t) :
      dotProduct h (B.mulVec (B.mulVec (x t))) = dotProduct c (C.mulVec (C.mulVec (y t))) := by
    obtain ⟨breg, creg, _⟩ := same t ht
    have eq : dotProduct h (B.mulVec (x t - h)) = dotProduct c (C.mulVec (y t - c)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, dotProduct_sub, dotProduct_sub, first t ht, first0]
    rw [state_delta B h t breg, state_delta C c t creg] at eq
    simp only [Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul,
      smul_eq_mul, neg_inj] at eq
    exact mul_left_cancel₀ ht.ne' eq
  have second0 := equal_at_zero
    ((continuous_observe h).continuousAt.comp ((continuous_apply_matrix B).continuousAt.comp hcX))
    ((continuous_observe c).continuousAt.comp ((continuous_apply_matrix C).continuousAt.comp hcY)) second
  simpa only [Function.comp_apply, x0, y0] using second0

private theorem uniform_moments (w : ι → n → ℝ) (h : n → ℝ)
    (A : ι → Matrix p p ℝ) (c : p → ℝ) (s : Finset ι)
    (same : ∀ z, (∀ i ∈ s, 0 ≤ z i) →
      IsUnit (pencil A s z).det ∧
      correction (pencil A s z) c = correction (pencil (editMatrices w) s z) h) :
    let B := ∑ i ∈ s, editMatrices w i
    let C := ∑ i ∈ s, A i
    dotProduct h (B.mulVec h) = dotProduct c (C.mulVec c) ∧
      dotProduct h (B.mulVec (B.mulVec h)) = dotProduct c (C.mulVec (C.mulVec c)) := by
  intro B C
  apply ray_moments
  intro t ht
  have nn : ∀ i ∈ s, 0 ≤ (fun _ => t) i := fun _ _ => ht.le
  have full := positive_pencil w s (fun _ => t) nn
  obtain ⟨regular, eq⟩ := same (fun _ => t) nn
  simpa only [B, C, pencil, Finset.smul_sum] using And.intro full (And.intro regular eq.symm)

/-- Agreement on the allowed exact queries is equivalent to the existence
of Gram vectors in the candidate state dimension. -/
theorem realization_iff_gram [DecidableEq ι] (w : ι → n → ℝ) (h : n → ℝ)
    (allows : Finset ι → Prop) (hereditary : ∀ ⦃t s⦄, t ⊆ s → allows s → allows t)
    (singletons : ∀ i, allows {i}) (visible : ∀ i, dotProduct (w i) h ≠ 0) :
    HasRealization w h allows p ↔ HasGramVectors w h allows p := by
  constructor
  · rintro ⟨A, c, symm, exactOn⟩
    let a := fun i => dotProduct (w i) h
    let known := fun i j => ∃ s, allows s ∧ i ∈ s ∧ j ∈ s
    have axes (i : ι) := uniform_moments w h A c {i} (exactOn {i} (singletons i))
    have first (i : ι) : dotProduct c ((A i).mulVec c) = a i ^ 2 := by
      have ax := axes i
      simp only [Finset.sum_singleton] at ax
      rw [← ax.1]
      simp only [editMatrices, rank_one_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm h (w i), a, pow_two]
    have from_axis (i : ι) :
        dotProduct c ((A i).mulVec ((A i).mulVec c)) =
          dotProduct h ((editMatrices w i).mulVec ((editMatrices w i).mulVec h)) := by
      have ax := axes i
      simpa only [Finset.sum_singleton] using ax.2.symm
    have original (i j : ι) :
        dotProduct h ((editMatrices w i).mulVec ((editMatrices w j).mulVec h)) =
          a i * a j * dotProduct (w i) (w j) := by
      simp only [editMatrices, rank_one_mulVec, dotProduct_smul, smul_eq_mul,
        dotProduct_comm h (w i), a]
      ring
    have second (i j : ι) (pair : known i j) :
        dotProduct c ((A i).mulVec ((A j).mulVec c)) +
          dotProduct c ((A j).mulVec ((A i).mulVec c)) =
            2 * a i * a j * dotProduct (w i) (w j) := by
      by_cases ij : i = j
      · subst j
        rw [from_axis, original]
        ring
      obtain ⟨s, allowS, hi, hj⟩ := pair
      have subset : ({i, j} : Finset ι) ⊆ s := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact hi
        · exact hj
      have pairAllowed : allows {i, j} := hereditary subset allowS
      have eq := (uniform_moments w h A c {i, j} (exactOn {i, j} pairAllowed)).2
      simp only [Finset.sum_pair ij, Matrix.add_mulVec, Matrix.mulVec_add, dotProduct_add] at eq
      rw [from_axis i, from_axis j, original i i, original i j, original j i, original j j,
        dotProduct_comm (w j) (w i)] at eq
      linarith
    obtain ⟨v, overlaps, entries⟩ :=
      SparseEdits.gram_from_symmetric_moments A c a
        (fun i j => dotProduct (w i) (w j)) known visible symm first second
    exact ⟨v, c, overlaps, fun s hs i hi j hj => entries i j ⟨s, hs, hi, hj⟩⟩
  · rintro ⟨v, c, overlap, entries⟩
    refine ⟨editMatrices v, c, rank_one_symmetric v, ?_⟩
    intro s hs z nn
    have fullReg := positive_pencil w s z nn
    have smallReg := positive_pencil v s z nn
    have full := solution (pencil (editMatrices w) s z) h fullReg
    have small := solution (pencil (editMatrices v) s z) c smallReg
    rw [pencil_mulVec] at full small
    refine ⟨smallReg, ?_⟩
    exact (SparseEdits.gram_preserves_response w v h _ c _ s z nn
      (fun i _ => ((dotProduct_comm (v i) c).trans (overlap i)).symm)
      (fun i hi j hj => (entries s hs i hi j hj).symm) full small).symm

omit [DecidableEq n] in
/-- Isometric zero padding preserves each specified Gram entry. -/
theorem pad_gram (w : ι → n → ℝ) (h : n → ℝ) (allows : Finset ι → Prop)
    {d k : ℕ} (le : d ≤ k) (gram : HasGramVectors w h allows (Fin d)) :
    HasGramVectors w h allows (Fin k) := by
  obtain ⟨v, c, overlaps, entries⟩ := gram
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le le
  let pad (x : Fin d → ℝ) : Fin (d + extra) → ℝ := Fin.addCases x (fun _ => 0)
  have preserves (x y : Fin d → ℝ) : dotProduct (pad x) (pad y) = dotProduct x y := by
    simp [pad, dotProduct, Fin.sum_univ_add]
  exact ⟨fun i => pad (v i), pad c, fun i => (preserves c (v i)).trans (overlaps i),
    fun s hs i hi j hj => (preserves (v i) (v j)).trans (entries s hs i hi j hj)⟩

/-- The partially specified matrix uses `none` for the port and `some i`
for edit i. Its port diagonal is unconstrained. -/
def HasPSDCompletion [Fintype ι] (w : ι → n → ℝ) (h : n → ℝ)
    (allows : Finset ι → Prop) (d : ℕ) : Prop :=
  ∃ P : Matrix (Option ι) (Option ι) ℝ, P.PosSemidef ∧ P.rank ≤ d ∧
    (∀ i, P none (some i) = dotProduct (w i) h) ∧
    ∀ s, allows s → ∀ i ∈ s, ∀ j ∈ s, P (some i) (some j) = dotProduct (w i) (w j)

/-- A real PSD matrix is the Gram matrix of vectors in its rank dimension. -/
theorem psd_rank_vectors {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : Matrix σ σ ℝ) (psd : P.PosSemidef) :
    ∃ v : σ → Fin P.rank → ℝ, ∀ i j, dotProduct (v i) (v j) = P i j := by
  classical
  let eigen := psd.1.eigenvalues
  let U : Matrix σ σ ℝ := psd.1.eigenvectorUnitary
  let active := {k : σ // eigen k ≠ 0}
  have count : P.rank = Fintype.card active := psd.1.rank_eq_card_non_zero_eigs
  let enumerate : Fin P.rank ≃ active := (finCongr count).trans (Fintype.equivFin active).symm
  let w (i k : σ) := Real.sqrt (eigen k) * U i k
  have spectral : P = U * Matrix.diagonal eigen * Uᵀ := by
    have eq := psd.1.spectral_theorem
    change P = U * Matrix.diagonal (RCLike.ofReal ∘ eigen) * Uᴴ at eq
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp,
      Matrix.conjTranspose_eq_transpose_of_trivial] using eq
  refine ⟨fun i k => w i (enumerate k), ?_⟩
  intro i j
  have partition := Fintype.sum_subtype_add_sum_subtype (fun k => eigen k ≠ 0)
    (fun k => w i k * w j k)
  have zero : (∑ k : {k // ¬ eigen k ≠ 0}, w i k * w j k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [w, not_ne_iff.mp k.property]
  rw [zero, add_zero] at partition
  calc
    _ = ∑ k : active, w i k * w j k := enumerate.sum_comp (fun k => w i k * w j k)
    _ = ∑ k : σ, w i k * w j k := partition
    _ = P i j := by
      rw [congrArg (fun M : Matrix σ σ ℝ => M i j) spectral, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      calc
        w i k * w j k = (Real.sqrt (eigen k) * Real.sqrt (eigen k)) * (U i k * U j k) := by
          unfold w
          ring
        _ = U i k * eigen k * U j k := by
          rw [Real.mul_self_sqrt (psd.eigenvalues_nonneg k)]
          ring

omit [DecidableEq n] in
theorem gram_iff_psd_completion [Fintype ι] [DecidableEq ι] (w : ι → n → ℝ)
    (h : n → ℝ) (allows : Finset ι → Prop) (d : ℕ) :
    HasGramVectors w h allows (Fin d) ↔ HasPSDCompletion w h allows d := by
  constructor
  · rintro ⟨v, c, overlaps, entries⟩
    let B : Matrix (Fin d) (Option ι) ℝ := fun j i => (i.elim c v) j
    refine ⟨Bᵀ * B, ?_, ?_, overlaps, entries⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    · rw [Matrix.rank_transpose_mul_self]
      exact (Matrix.rank_le_card_height B).trans_eq (Fintype.card_fin d)
  · rintro ⟨P, psd, rank, overlaps, entries⟩
    obtain ⟨v, recovers⟩ := psd_rank_vectors P psd
    exact pad_gram w h allows rank
      ⟨fun i => v (some i), v none, fun i => (recovers none (some i)).trans (overlaps i),
        fun s hs i hi j hj => (recovers (some i) (some j)).trans (entries s hs i hi j hj)⟩

/-- Feasibility at each order is governed by exactly the minimum rank of
the positive semidefinite completion, with the port diagonal free. -/
theorem realization_iff_psd_completion [Fintype ι] [DecidableEq ι] (w : ι → n → ℝ)
    (h : n → ℝ) (allows : Finset ι → Prop) (hereditary : ∀ ⦃t s⦄, t ⊆ s → allows s → allows t)
    (singletons : ∀ i, allows {i}) (visible : ∀ i, dotProduct (w i) h ≠ 0) (d : ℕ) :
    HasRealization w h allows (Fin d) ↔ HasPSDCompletion w h allows d :=
  (realization_iff_gram w h allows hereditary singletons visible).trans
    (gram_iff_psd_completion w h allows d)

private def incidence {σ : Type*} [DecidableEq σ] (center i : σ) : σ → ℝ :=
  if i = center then Pi.single center 1 else Pi.single center 1 - Pi.single i 1

private theorem incidence_overlap {σ : Type*} [DecidableEq σ] [Fintype σ] (center i : σ) :
    dotProduct (incidence center i) (Pi.single center 1) = 1 := by
  by_cases e : i = center
  · simp [incidence, e, dotProduct_single]
  · simp [incidence, e, dotProduct_single, Pi.single_eq_of_ne (Ne.symm e)]

private theorem incidence_gram {σ : Type*} [DecidableEq σ] [Fintype σ] (center i j : σ) :
    dotProduct (incidence center i) (incidence center j) =
      if i = center ∨ j = center then 1 else 1 + if i = j then 1 else 0 := by
  by_cases hi : i = center
  · subst i
    rw [if_pos (Or.inl rfl), dotProduct_comm]
    simpa only [incidence, if_pos rfl] using incidence_overlap center j
  by_cases hj : j = center
  · subst j
    rw [if_pos (Or.inr rfl)]
    simpa only [incidence, if_pos rfl] using incidence_overlap center i
  rw [if_neg (not_or.mpr ⟨hi, hj⟩)]
  simp only [incidence, if_neg hi, if_neg hj, sub_dotProduct, dotProduct_sub, dotProduct_single,
    Pi.single_eq_same, mul_one, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, zero_mul, sub_zero,
    mul_zero, zero_sub, sub_neg_eq_add, Pi.single_apply]
  split_ifs <;> simp_all [eq_comm]

section Star

variable {V : Type*}

abbrev StarIndex (V : Type*) := Fin 4 ⊕ V

def center : StarIndex V := Sum.inl 0

/-- The full reference is the identity with a unit shunt on every vertex. -/
def starPort [DecidableEq V] : StarIndex V → ℝ := Pi.single center 1

/-- The editable center shunt and center-to-leaf branches. -/
def starEdits [DecidableEq V] (i : StarIndex V) : StarIndex V → ℝ :=
  incidence center i

theorem starEdits_center [DecidableEq V] : starEdits (center : StarIndex V) = Pi.single center 1 := by
  simp [starEdits, incidence]

theorem starEdits_leaf [DecidableEq V] {i : StarIndex V} (h : i ≠ center) :
    starEdits i = Pi.single center 1 - Pi.single i 1 := by
  simp [starEdits, incidence, h]

/-- The allowed pair graph copies the input graph on ordinary leaves and
adds the six pairs between the four anchors. -/
def pairGraph (G : SimpleGraph V) : SimpleGraph (StarIndex V) :=
  (⊤ : SimpleGraph (Fin 4)).sum G

def starAllows (G : SimpleGraph V) (s : Finset (StarIndex V)) : Prop :=
  s.card ≤ 2 ∧ (pairGraph G).IsClique (s : Set (StarIndex V))

theorem star_hereditary (G : SimpleGraph V) {t s : Finset (StarIndex V)}
    (sub : t ⊆ s) (allowed : starAllows G s) : starAllows G t :=
  ⟨(Finset.card_le_card sub).trans allowed.1, allowed.2.subset sub⟩

theorem star_empty (G : SimpleGraph V) : starAllows G ∅ := by
  simp [starAllows]

theorem star_singletons (G : SimpleGraph V) (i : StarIndex V) : starAllows G {i} :=
  ⟨by simp, by simp⟩

theorem star_pair [DecidableEq V] (G : SimpleGraph V) {i j : StarIndex V}
    (edge : (pairGraph G).Adj i j) : starAllows G {i, j} :=
  ⟨Finset.card_le_two, by simpa only [Finset.coe_insert, Finset.coe_singleton] using
    SimpleGraph.isClique_pair.mpr fun _ => edge⟩

def HasOrthogonalVectors (G : SimpleGraph V) : Prop :=
  ∃ u : V → Fin 3 → ℝ, (∀ i, dotProduct (u i) (u i) = 1) ∧
    ∀ i j, G.Adj i j → dotProduct (u i) (u j) = 0

private theorem star_gram_iff [DecidableEq V] [Fintype V] (G : SimpleGraph V) :
    HasGramVectors starEdits starPort (starAllows G) (Fin 4) ↔ HasOrthogonalVectors G := by
  constructor
  · rintro ⟨v, c, overlaps, gram⟩
    have known (i j : StarIndex V) (specified : i = j ∨ (pairGraph G).Adj i j) :
        dotProduct (v i) (v j) = dotProduct (starEdits i) (starEdits j) := by
      rcases specified with rfl | edge
      · exact gram {i} (star_singletons G i) i (by simp) i (by simp)
      · exact gram {i, j} (star_pair G edge) i (by simp) j (by simp)
    have anchors (i j : Fin 4) :
        dotProduct (v (Sum.inl i)) (v (Sum.inl j)) =
          dotProduct (starEdits (V := V) (Sum.inl i)) (starEdits (Sum.inl j)) := by
      apply known
      by_cases e : i = j
      · exact Or.inl (congrArg Sum.inl e)
      · exact Or.inr (by simp [pairGraph, e])
    have all_overlap (i : StarIndex V) : dotProduct (v i) c = 1 := by
      rw [dotProduct_comm, overlaps]
      exact incidence_overlap center i
    let pin := v center
    let dummy := fun i : Fin 3 => v (Sum.inl i.succ)
    have pin_unit : dotProduct pin pin = 1 := by
      simpa [pin, center, starEdits, incidence_gram] using anchors 0 0
    have pin_dummy (i : Fin 3) : dotProduct pin (dummy i) = 1 := by
      simpa [pin, dummy, center, starEdits, incidence_gram] using anchors 0 i.succ
    have dummy_gram (i j : Fin 3) :
        dotProduct (dummy i) (dummy j) = 1 + if i = j then 1 else 0 := by
      simpa [dummy, center, starEdits, incidence_gram] using anchors i.succ j.succ
    obtain ⟨coords, fixed, first, preserves⟩ := SparseEdits.star_anchor_coordinates 3 pin c dummy
      pin_unit pin_dummy dummy_gram (all_overlap center) (fun i => all_overlap (Sum.inl i.succ))
    apply (SparseEdits.normalized_star_equiv 3 G.Adj).mp
    refine ⟨fun i => coords (v (Sum.inr i)), ?_, ?_, ?_⟩
    · intro i
      change coords (v (Sum.inr i)) 0 = 1
      rw [first, ← fixed, dotProduct_comm]
      exact all_overlap (Sum.inr i)
    · intro i
      rw [preserves, known _ _ (Or.inl rfl)]
      simp [starEdits, incidence_gram, center, one_add_one_eq_two]
    · intro i j edge
      have adj : (pairGraph G).Adj (Sum.inr i) (Sum.inr j) := edge
      rw [preserves, known _ _ (Or.inr adj)]
      simp [starEdits, incidence_gram, center, edge.ne]
  · intro ortho
    obtain ⟨u, first, unit, pairs⟩ := (SparseEdits.normalized_star_equiv 3 G.Adj).mpr ortho
    let c : Fin 4 → ℝ := Pi.single 0 1
    let v : StarIndex V → Fin 4 → ℝ := Sum.elim (incidence 0) u
    refine ⟨v, c, ?_, ?_⟩
    · intro i
      have goal : dotProduct (starEdits i) starPort = 1 := incidence_overlap center i
      rw [goal]
      cases i with
      | inl i => simpa [v, c, dotProduct_comm] using incidence_overlap (0 : Fin 4) i
      | inr i => simp [v, c, single_dotProduct, first]
    · intro s allowed i hi j hj
      by_cases same : i = j
      · subst j
        cases i with
        | inl i => simp [v, starEdits, center, incidence_gram]
        | inr i => simp [v, starEdits, center, incidence_gram, unit, one_add_one_eq_two]
      have adj := allowed.2 hi hj same
      cases i with
      | inl i =>
        cases j with
        | inl j => simp [v, starEdits, center, incidence_gram]
        | inr j => simp [pairGraph] at adj
      | inr i =>
        cases j with
        | inl j => simp [pairGraph] at adj
        | inr j =>
          have edge : G.Adj i j := adj
          simp [v, starEdits, center, incidence_gram, edge.ne, pairs i j edge]

/-- The reduction acts on the exact four-state symmetric affine decision
problem, with a free scalar feedthrough and all allowed edit magnitudes. -/
theorem fourth_order_star_iff [DecidableEq V] [Fintype V] (G : SimpleGraph V) :
    (∃ d ≤ 4, HasRealization starEdits starPort (starAllows G) (Fin d)) ↔
      HasOrthogonalVectors G := by
  have gram (d : ℕ) :
      HasRealization starEdits starPort (starAllows G) (Fin d) ↔
        HasGramVectors starEdits starPort (starAllows G) (Fin d) :=
    realization_iff_gram _ _ _ (fun _ _ => star_hereditary G) (star_singletons G)
      (fun i => by change dotProduct (incidence center i) (Pi.single center 1) ≠ 0
                   rw [incidence_overlap]; exact one_ne_zero)
  constructor
  · rintro ⟨d, le, real⟩
    exact (star_gram_iff G).mp (pad_gram _ _ _ le ((gram d).mp real))
  · intro orthogonal
    exact ⟨4, le_rfl, (gram 4).mpr ((star_gram_iff G).mpr orthogonal)⟩

/-- The instance has exactly four additional vertices. Its support family
has no query with more than two edits. -/
theorem star_instance_size [Fintype V] (G : SimpleGraph V) :
    Fintype.card (StarIndex V) = Fintype.card V + 4 ∧
      ∀ s, starAllows G s → s.card ≤ 2 := by
  exact ⟨by simp [StarIndex, Nat.add_comm], fun _ h => h.1⟩

end Star

end SparseEditReduction

#print axioms SparseEditReduction.ray_moments
#print axioms SparseEditReduction.realization_iff_gram
#print axioms SparseEditReduction.realization_iff_psd_completion
#print axioms SparseEditReduction.fourth_order_star_iff
