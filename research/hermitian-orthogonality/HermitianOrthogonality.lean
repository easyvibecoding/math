import OrthogonalEmbeddability
import Mathlib.Data.Complex.Module

namespace HermitianOrthogonality

open Matrix OrthogonalEmbeddability
open scoped Matrix

abbrev CVector := VecOver ℂ

private abbrev conjugation := Complex.conjAe.toRingEquiv

noncomputable def pairing (p q : CVector) : ℂ := mapCoords conjugation p ⬝ᵥ q

structure IsEmbedding {V : Type*} (G : SimpleGraph V) (v : V → CVector) : Prop where
  nonzero : ∀ a, v a ≠ 0
  distinct : RayInjective v
  orthogonal : ∀ a b, G.Adj a b → pairing (v a) (v b) = 0

private theorem conjugation_involutive : Function.Involutive conjugation := by
  intro z
  exact star_star z

private theorem cross_realization {P L : Type*} {I : P → L → Prop} (w : P ⊕ L → CVector)
    (hw : IsEmbedding (incidenceGraph I) w) :
    IsIncidenceRealization (fun p l => pairing (w (.inl p)) (w (.inr l)) = 0)
      (fun p => mapCoords conjugation (w (.inl p))) (fun l => w (.inr l)) := by
  refine ⟨?_, fun l => hw.nonzero (.inr l), ?_, ?_, fun _ _ => Iff.rfl⟩
  · intro p
    rw [ne_eq, mapCoords_eq_zero]
    exact hw.nonzero (.inl p)
  · intro p q different
    rw [cross_mapCoords, ne_eq, mapCoords_eq_zero]
    exact hw.distinct _ _ (by simpa using different)
  · intro l m different
    exact hw.distinct _ _ (by simpa using different)

/-- Every exact complex incidence pattern has a faithful Hermitian realization.
The shear only needs real parameters. -/
theorem incidence_gives_faithful_embedding {P L : Type*} [Fintype P] [Fintype L]
    {I : P → L → Prop} {p : P → CVector} {n : L → CVector}
    (realization : IsIncidenceRealization I p n) :
    ∃ w, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, pairing (w a) (w b) = 0 ↔ (incidenceGraph I).Adj a b := by
  let parameter : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  have fixed (t : ℝ) : conjugation (parameter t) = parameter t := Complex.conj_ofReal t
  obtain ⟨w, hn, hd, hw⟩ := incidence_gives_faithful_pairing
    conjugation conjugation_involutive parameter fixed realization
  exact ⟨w, ⟨hn, hd, fun a b edge => (hw a b).mpr edge⟩, hw⟩

theorem faithful_iff_incidence {P L : Type*} [Fintype P] [Fintype L] (I : P → L → Prop) :
    (∃ w, IsEmbedding (incidenceGraph I) w ∧
      ∀ a b, pairing (w a) (w b) = 0 ↔ (incidenceGraph I).Adj a b) ↔
      ∃ (p : P → CVector) (n : L → CVector), IsIncidenceRealization I p n := by
  constructor
  · rintro ⟨w, he, hf⟩
    exact ⟨_, _, { cross_realization w he with exact_incidence := fun p l => hf (.inl p) (.inr l) }⟩
  · rintro ⟨_, _, h⟩
    exact incidence_gives_faithful_embedding h

/-- For edge-only embeddings, conjugating one part preserves the prescribed
mixed edges. The dual shear then restores full direction injectivity. -/
theorem edge_only_iff_bilinear {P L : Type*} [Fintype P] [Fintype L] (I : P → L → Prop) :
    (∃ w, IsEmbedding (incidenceGraph I) w) ↔
      ∃ v : P ⊕ L → CVector, OrthogonalEmbeddability.IsEmbedding (incidenceGraph I) v := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv, _⟩ := OrthogonalEmbeddability.incidence_gives_faithful_embedding
      (cross_realization w hw)
    refine ⟨v, hv.nonzero, hv.distinct, ?_⟩
    rintro (p | l) (q | m) edge
    · exact False.elim edge
    · exact hv.orthogonal _ _ (hw.orthogonal (.inl p) (.inr m) edge)
    · exact hv.orthogonal _ _ (hw.orthogonal (.inl q) (.inr l) edge)
    · exact False.elim edge
  · rintro ⟨v, hv⟩
    have realized : IsIncidenceRealization (fun p l => v (.inl p) ⬝ᵥ v (.inr l) = 0)
        (v ∘ Sum.inl) (v ∘ Sum.inr) := by
      refine ⟨fun p => hv.nonzero (.inl p), fun l => hv.nonzero (.inr l), ?_, ?_, fun _ _ => Iff.rfl⟩
      · intro p q distinct
        exact hv.distinct _ _ (by simpa using distinct)
      · intro l m distinct
        exact hv.distinct _ _ (by simpa using distinct)
    obtain ⟨w, hw, _⟩ := incidence_gives_faithful_embedding realized
    refine ⟨w, hw.nonzero, hw.distinct, ?_⟩
    rintro (p | l) (q | m) edge
    · exact False.elim edge
    · exact hw.orthogonal _ _ (hv.orthogonal (.inl p) (.inr m) edge)
    · exact hw.orthogonal _ _ (hv.orthogonal (.inl q) (.inr l) edge)
    · exact False.elim edge

/-- A three-edge path guards a missing point–line incidence. -/
theorem forced_nonincidence {K : Type*} [Field K] {p q l m : VecOver K}
    (hpq : p ×₃ q ≠ 0) (hlm : l ×₃ m ≠ 0)
    (hql : q ⬝ᵥ l = 0) (hqm : q ⬝ᵥ m = 0) (hpm : p ⬝ᵥ m = 0) :
    p ⬝ᵥ l ≠ 0 :=
  fun hpl => hlm (common_normals_parallel hpq hpl hpm hql hqm)

/-- Difference encoding of arithmetic without exposing zero or one on a
variable carrier. This is the multiplication constraint's cancellation. -/
theorem masked_multiplication {K : Type*} [CommRing K] (a a' b b' c c' : K) :
    (a - a') * (b - b') = c - c' ↔ a * b + a' * b' + c' = a * b' + a' * b + c := by
  constructor <;> intro h <;> linear_combination h

@[local simp] private theorem vec_at_two {α : Type*} (a b c : α) :
    (![a, b, c] : Fin 3 → α) 2 = c := rfl

/-- The final Fano incidence would force the normalized diagonal point to zero
in characteristic zero. -/
theorem fano_normalized_obstruction {K : Type*} [Field K] [CharZero K] (d : VecOver K)
    (infinity : d 2 = 0)
    (forward : (![0, 0, 1] ×₃ ![1, 1, 1]) ⬝ᵥ d = 0)
    (backward : (![1, 0, 1] ×₃ ![0, 1, 1]) ⬝ᵥ d = 0) : d = 0 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    vec_at_two, infinity] at forward backward
  have h0 : d 0 = 0 := by
    have h : (2 : K) * d 0 = 0 := by linear_combination -forward - backward
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  have h1 : d 1 = 0 := by linear_combination forward + h0
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact infinity

/-- The normalized Möbius–Kantor incidences force a nonreal root. -/
theorem maclane_normalized_root {K : Type*} [CommRing K] (x y d : K)
    (opq : x * y = 1) (pid : (x - 1) * d = 1) (qdj : y = 1 + d) :
    x ^ 2 - x + 1 = 0 := by
  rw [qdj] at opq
  have hd : d = -x := by linear_combination opq - pid
  rw [hd] at pid
  linear_combination -pid

theorem maclane_no_real_root (x : ℝ) : x ^ 2 - x + 1 ≠ 0 := by
  intro h
  nlinarith [sq_nonneg (x - 1 / 2)]

end HermitianOrthogonality
