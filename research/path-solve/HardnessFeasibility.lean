import OrthogonalGuards
import ProjectiveArithmetic
import SparseEditReduction
import Mathlib.Algebra.MvPolynomial.CommRing

namespace HardnessFeasibility

open MvPolynomial OrthogonalEmbeddability Matrix
open scoped BigOperators Matrix

abbrev Polynomial (V : Type*) := MvPolynomial V ℚ

noncomputable def eval {V : Type*} (x : V → ℝ) (p : Polynomial V) : ℝ :=
  eval₂ (Rat.castHom ℝ) x p

noncomputable def dot {V : Type*} (d : ℕ) (i j : V) : Polynomial (V × Fin d) :=
  ∑ k, X (i,k) * X (j,k)

noncomputable def dotEquation {V : Type*} (d : ℕ) (i j : V) (c : ℚ) : Polynomial (V × Fin d) :=
  dot d i j - C c

theorem eval_dot {V : Type*} {d : ℕ} (x : V × Fin d → ℝ) (i j : V) :
    eval x (dot d i j) = (fun k => x (i,k)) ⬝ᵥ (fun k => x (j,k)) := by
  simp [eval, dot, dotProduct, MvPolynomial.eval₂_sum]

theorem eval_equation {V : Type*} {d : ℕ} (x : V × Fin d → ℝ) (i j : V) (c : ℚ) :
    eval x (dotEquation d i j c) = 0 ↔
      (fun k => x (i,k)) ⬝ᵥ (fun k => x (j,k)) = (c : ℝ) := by
  have h : eval x (dotEquation d i j c) = eval x (dot d i j) - c := by
    simp [eval, dotEquation, MvPolynomial.eval₂_sub]
  rw [h, sub_eq_zero, eval_dot]

theorem dot_degree {V : Type*} (d : ℕ) (i j : V) : (dot d i j).totalDegree ≤ 2 := by
  apply totalDegree_finsetSum_le
  intro k _
  exact (totalDegree_mul _ _).trans (by simp)

theorem equation_degree {V : Type*} (d : ℕ) (i j : V) (c : ℚ) :
    (dotEquation d i j c).totalDegree ≤ 2 :=
  (totalDegree_sub_C_le ..).trans (dot_degree d i j)

section Affine

open SparseEditReduction

/-- Two finite blocks of equations, on four coordinates for each edit and
four for the port. The coefficient blocks can be computed from rational
reference moments. -/
def AffineConstraints {ι : Type*} [DecidableEq ι] (allows : Finset ι → Prop)
    (overlap : ι → ℚ) (gram : ι → ι → ℚ) : Prop :=
  ∃ x : Option ι × Fin 4 → ℝ,
    (∀ i, eval x (dotEquation 4 none (some i) (overlap i)) = 0) ∧
    ∀ i j, allows {i,j} → eval x (dotEquation 4 (some i) (some j) (gram i j)) = 0

theorem affine_iff_quadratic {ι N : Type*} [Fintype N] [DecidableEq N] [DecidableEq ι]
    (w : ι → N → ℝ) (h : N → ℝ) (allows : Finset ι → Prop)
    (hereditary : ∀ ⦃t s⦄, t ⊆ s → allows s → allows t) (singletons : ∀ i, allows {i})
    (overlap : ι → ℚ) (gram : ι → ι → ℚ)
    (ov : ∀ i, (overlap i : ℝ) = w i ⬝ᵥ h)
    (vis : ∀ i, overlap i ≠ 0) (gr : ∀ i j, (gram i j : ℝ) = w i ⬝ᵥ w j) :
    (∃ d ≤ 4, HasRealization w h allows (Fin d)) ↔ AffineConstraints allows overlap gram := by
  have g (d : ℕ) := realization_iff_gram (p := Fin d) w h allows hereditary singletons
    (fun i => by rw [← ov]; exact_mod_cast vis i)
  constructor
  · rintro ⟨d, hd, real⟩
    obtain ⟨v, c, ovs, grs⟩ := pad_gram w h allows hd ((g d).mp real)
    let x : Option ι × Fin 4 → ℝ
      | (none,k) => c k
      | (some i,k) => v i k
    refine ⟨x, ?_, ?_⟩
    · intro i
      apply (eval_equation ..).mpr
      exact (ovs i).trans (ov i).symm
    · intro i j hij
      apply (eval_equation ..).mpr
      exact (grs {i,j} hij i (by simp) j (by simp)).trans (gr i j).symm
  · rintro ⟨x, xv, xg⟩
    refine ⟨4, le_rfl, (g 4).mpr ⟨fun i k => x (some i,k), fun k => x (none,k), ?_, ?_⟩⟩
    · intro i
      exact ((eval_equation ..).mp (xv i)).trans (ov i)
    · intro s hs i hi j hj
      have hij : allows {i,j} := hereditary (Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩) hs
      exact ((eval_equation ..).mp (xg i j hij)).trans (gr i j)

end Affine

section Graph

open OrthogonalGuards

variable {V : Type*}

noncomputable def crossCoordinate (i j : V) (a b : Fin 3) : Polynomial (V × Fin 3) :=
  X (i,a) * X (j,b) - X (i,b) * X (j,a)

noncomputable def crossSquare (i j : V) : Polynomial (V × Fin 3) :=
  crossCoordinate i j 1 2 ^ 2 + crossCoordinate i j 2 0 ^ 2 + crossCoordinate i j 0 1 ^ 2

theorem eval_crossSquare (x : V × Fin 3 → ℝ) (i j : V) :
    0 < eval x (crossSquare i j) ↔
      (fun k => x (i,k)) ×₃ (fun k => x (j,k)) ≠ 0 := by
  let v : V → Vec := fun i k => x (i,k)
  let z := v i ×₃ v j
  have eq : eval x (crossSquare i j) = z ⬝ᵥ z := by
    simp [crossSquare, crossCoordinate, eval, MvPolynomial.eval₂_sub,
      z, v, cross_apply, vec3_dotProduct]
    ring
  rw [eq]
  have nonneg : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg (fun k _ => mul_self_nonneg (z k))
  exact (lt_iff_le_and_ne.trans (and_iff_right nonneg)).trans
    (ne_comm.trans dotProduct_self_eq_zero.not)

theorem crossSquare_degree (i j : V) : (crossSquare i j).totalDegree ≤ 4 := by
  have hd (a b : Fin 3) : (crossCoordinate i j a b).totalDegree ≤ 2 := by
    apply (totalDegree_sub ..).trans
    exact max_le ((totalDegree_mul ..).trans (by simp)) ((totalDegree_mul ..).trans (by simp))
  have hp (a b : Fin 3) : ((crossCoordinate i j a b)^2).totalDegree ≤ 4 :=
    (totalDegree_pow ..).trans (by have h := hd a b; omega)
  apply (totalDegree_add ..).trans
  exact max_le ((totalDegree_add ..).trans (max_le (hp ..) (hp ..))) (hp ..)

def UnitConstraints (G : SimpleGraph V) (x : V × Fin 3 → ℝ) : Prop :=
  (∀ i, eval x (dotEquation 3 i i 1) = 0) ∧
  ∀ i j, G.Adj i j → eval x (dot 3 i j) = 0

theorem weak_iff_quadratic (G : SimpleGraph V) :
    SparseEditReduction.HasOrthogonalVectors G ↔ ∃ x, UnitConstraints G x := by
  constructor
  · rintro ⟨v, unit, edges⟩
    let x : V × Fin 3 → ℝ := fun (i,k) => v i k
    exact ⟨x, fun i => (eval_equation ..).mpr (by simpa using unit i),
      fun i j h => (eval_dot x i j).trans (edges i j h)⟩
  · rintro ⟨x, unit, edges⟩
    refine ⟨fun i k => x (i,k), fun i => ?_, fun i j h => (eval_dot x i j).symm.trans (edges i j h)⟩
    simpa using (eval_equation ..).mp (unit i)

def EmbeddingConstraints (G : SimpleGraph V) (faithful : Bool) (x : V × Fin 3 → ℝ) : Prop :=
  UnitConstraints G x ∧ (∀ i j, i ≠ j → 0 < eval x (crossSquare i j)) ∧
    ∀ i j, i ≠ j → faithful = true → ¬ G.Adj i j → eval x (dot 3 i j) ≠ 0

theorem embedding_iff_polynomial (G : SimpleGraph V) (faithful : Bool) :
    (∃ v : V → Vec, IsEmbedding G v ∧
      ∀ i j, i ≠ j → faithful = true → ¬ G.Adj i j → v i ⬝ᵥ v j ≠ 0) ↔
    ∃ x, EmbeddingConstraints G faithful x := by
  constructor
  · rintro ⟨v, e, f⟩
    let u := normalize ∘ v
    have unit (i : V) : UnitVector (u i) := normalize_unit (e.nonzero i)
    have factor (i : V) : ProjectiveArithmetic.SameRay (u i) (v i) := by
      refine ⟨_, inv_ne_zero ?_, rfl⟩
      have pos : 0 ≤ v i ⬝ᵥ v i := Finset.sum_nonneg fun k _ => mul_self_nonneg _
      exact (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne pos
        (Ne.symm (dotProduct_self_eq_zero.not.mpr (e.nonzero i)))))
    let x : V × Fin 3 → ℝ := fun (i,k) => u i k
    refine ⟨x, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      exact (eval_equation ..).mpr (by simpa using unit i)
    · intro i j h
      rw [eval_dot]
      exact normalize_dot (e.orthogonal i j h)
    · intro i j different
      apply (eval_crossSquare x i j).mpr
      obtain ⟨a, ha, ui⟩ := factor i
      obtain ⟨b, hb, uj⟩ := factor j
      change u i ×₃ u j ≠ 0
      rw [ui, uj]
      simpa [LinearMap.map_smul, ha, hb] using e.distinct i j different
    · intro i j different yes nonedge h
      rw [eval_dot] at h
      exact f i j different yes nonedge ((factor j).dot_right.mp ((factor i).dot_left.mp h))
  · rintro ⟨x, ⟨u,edge⟩, distinct, f⟩
    let v : V → Vec := fun i k => x (i,k)
    refine ⟨v, ⟨?_, fun i j h => (eval_crossSquare x i j).mp (distinct i j h), ?_⟩, ?_⟩
    · intro i
      apply UnitVector.ne_zero
      simpa [UnitVector] using (eval_equation ..).mp (u i)
    · intro i j h
      exact (eval_dot x i j).symm.trans (edge i j h)
    · intro i j h yes nonedge
      simpa [eval_dot, v] using f i j h yes nonedge

end Graph
end HardnessFeasibility
