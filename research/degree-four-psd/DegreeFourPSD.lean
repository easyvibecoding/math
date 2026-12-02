import SparseEditReduction
import OrthogonalGuards

namespace DegreeFourPSD

open OrthogonalEmbeddability OrthogonalGuards SparseEditReduction Matrix
open scoped Matrix

/-- All diagonals are one and only edges have a prescribed off-diagonal. -/
def HasZeroEdgePSD {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ M : Matrix V V ℝ, M.PosSemidef ∧ M.rank ≤ 3 ∧
    (∀ i, M i i = 1) ∧ ∀ i j, G.Adj i j → M i j = 0

private theorem pad_vectors {V : Type*} {m n : ℕ} (hn : m ≤ n) (v : V → Fin m → ℝ) :
    ∃ u : V → Fin n → ℝ, ∀ i j, u i ⬝ᵥ u j = v i ⬝ᵥ v j := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le hn
  let pad (v : Fin m → ℝ) : Fin (m + extra) → ℝ := Fin.addCases v (fun _ => 0)
  exact ⟨fun i => pad (v i), fun i j => by simp [pad, dotProduct, Fin.sum_univ_add]⟩

theorem zero_edge_psd_iff_orthogonal {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : HasZeroEdgePSD G ↔ HasOrthogonalVectors G := by
  constructor
  · rintro ⟨M, hpsd, hrank, hdiag, hedge⟩
    obtain ⟨w, hw⟩ := psd_rank_vectors M hpsd
    obtain ⟨u, hu⟩ := pad_vectors hrank w
    exact ⟨u, fun i => (hu i i).trans ((hw i i).trans (hdiag i)),
      fun i j e => (hu i j).trans ((hw i j).trans (hedge i j e))⟩
  · rintro ⟨u, hunit, hedge⟩
    let B : Matrix (Fin 3) V ℝ := fun i j => u j i
    refine ⟨Bᵀ * B, ?_, ?_, hunit, hedge⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self B
    · rw [Matrix.rank_transpose_mul_self]
      exact (Matrix.rank_le_card_height B).trans_eq (Fintype.card_fin 3)

/-- Any two terminal vectors in a copy block lie on the same line. -/
theorem terminals_parallel {a b v w : Vec}
    (ha : UnitVector a) (hb : UnitVector b) (hab : a ⬝ᵥ b = 0)
    (hav : a ⬝ᵥ v = 0) (haw : a ⬝ᵥ w = 0) (hbv : b ⬝ᵥ v = 0) (hbw : b ⬝ᵥ w = 0) :
    v ×₃ w = 0 :=
  common_normals_parallel (unit_orthogonal_cross ha hb hab).ne_zero hav haw hbv hbw

/-- Identifying a terminal of each successive pair of blocks propagates the
direction from the first link to all other links. -/
theorem direction_along_chain {u : ℕ → Vec} {n : ℕ}
    (hunit : ∀ j, j ≤ n → UnitVector (u j))
    (hlinks : ∀ j, j < n → u j ×₃ u (j + 1) = 0) :
    ∀ j, j ≤ n → ∃ c : ℝ, c ≠ 0 ∧ u j = c • u 0 := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩
  | succ j ih =>
    intro hj
    obtain ⟨c, hc, hca⟩ := ih (by omega)
    obtain ⟨d, hda⟩ :=
      (cross_zero_iff_multiple (hunit j (by omega)).ne_zero).mp (hlinks j (by omega))
    have hd : d ≠ 0 := by
      intro hz
      exact (hunit (j + 1) hj).ne_zero (by simp [hda, hz])
    exact ⟨d * c, mul_ne_zero hd hc, by rw [hda, hca, MulAction.mul_smul]⟩

private theorem exists_nonparallel {a : Vec} (ha : a ≠ 0) : ∃ e : Vec, a ×₃ e ≠ 0 := by
  by_contra! h
  obtain ⟨x, hx⟩ := (cross_zero_iff_multiple ha).mp (h ![1,0,0])
  obtain ⟨y, hy⟩ := (cross_zero_iff_multiple ha).mp (h ![0,1,0])
  have hn : (![1,0,0] : Vec) ×₃ ![0,1,0] = 0 := by
    rw [hx, hy]
    simp [LinearMap.map_smul]
  have contradiction : (1 * 1 - 0 * 0 : ℝ) = 0 := congrFun hn 2
  norm_num at contradiction

/-- A unit vector and any other vector admit a common unit normal. -/
theorem common_perpendicular {a b : Vec} (ha : UnitVector a) :
    ∃ c : Vec, UnitVector c ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 := by
  by_cases h : a ×₃ b = 0
  · obtain ⟨t, ht⟩ := (cross_zero_iff_multiple ha.ne_zero).mp h
    obtain ⟨e, he⟩ := exists_nonparallel ha.ne_zero
    refine ⟨OrthogonalGuards.normalize (a ×₃ e), normalize_unit he, ?_, ?_⟩
    · simp [OrthogonalGuards.normalize, dotProduct_smul, dot_self_cross]
    · simp [ht, OrthogonalGuards.normalize, smul_dotProduct, dotProduct_smul, dot_self_cross]
  · refine ⟨OrthogonalGuards.normalize (a ×₃ b), normalize_unit h, ?_, ?_⟩
    · simp [OrthogonalGuards.normalize, dotProduct_smul, dot_self_cross]
    · simp [OrthogonalGuards.normalize, dotProduct_smul, dot_cross_self]

/-- Assign one unit vector to each of the three parts of the octahedral filler.
Its two attachment vertices can extend any prescribed unit boundary vectors. -/
theorem regularization_witness {u v : Vec} (hu : UnitVector u) (hv : UnitVector v) :
    ∃ a b c : Vec, UnitVector a ∧ UnitVector b ∧ UnitVector c ∧
      u ⬝ᵥ a = 0 ∧ v ⬝ᵥ b = 0 ∧ a ⬝ᵥ b = 0 ∧ a ⬝ᵥ c = 0 ∧ b ⬝ᵥ c = 0 := by
  obtain ⟨a, ha, hua, _⟩ := common_perpendicular (b := u) hu
  obtain ⟨b, hb, hvb, hab⟩ := common_perpendicular (b := a) hv
  refine ⟨a, b, a ×₃ b, ha, hb, unit_orthogonal_cross ha hb hab, hua, hvb, hab, ?_, ?_⟩
  · exact dot_self_cross a b
  · exact dot_cross_self a b

/-- The complement of the seven-cycle is a small infeasible test graph. -/
def sevenCycleComplement : SimpleGraph (Fin 7) where
  Adj i j := i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i
  symm := fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := fun _ h => h.1 rfl

instance : DecidableRel sevenCycleComplement.Adj := fun i j => by
  change Decidable (i ≠ j ∧ i + 1 ≠ j ∧ j + 1 ≠ i)
  infer_instance

theorem seven_cycle_complement_has_degree_four :
    ∀ i : Fin 7, (Finset.univ.filter (sevenCycleComplement.Adj i)).card = 4 := by decide

theorem seven_cycle_complement_no_orthogonal :
    ¬ HasOrthogonalVectors sevenCycleComplement := by
  rintro ⟨v, hunit, horth⟩
  have p01 := terminals_parallel (hunit 3) (hunit 5) (horth 3 5 (by decide))
    (horth 3 0 (by decide)) (horth 3 1 (by decide))
    (horth 5 0 (by decide)) (horth 5 1 (by decide))
  have p12 := terminals_parallel (hunit 4) (hunit 6) (horth 4 6 (by decide))
    (horth 4 1 (by decide)) (horth 4 2 (by decide))
    (horth 6 1 (by decide)) (horth 6 2 (by decide))
  obtain ⟨a, ha⟩ := (cross_zero_iff_multiple (UnitVector.ne_zero (hunit 0))).mp p01
  obtain ⟨b, hb⟩ := (cross_zero_iff_multiple (UnitVector.ne_zero (hunit 1))).mp p12
  have heq : v 2 = (b * a) • v 0 := by rw [hb, ha, MulAction.mul_smul]
  have hz : b * a = 0 := by
    simpa [heq, dotProduct_smul, hunit 0] using horth 0 2 (by decide)
  exact (UnitVector.ne_zero (hunit 2)) (by simp [heq, hz])

theorem seven_cycle_complement_no_psd : ¬ HasZeroEdgePSD sevenCycleComplement :=
  fun h => seven_cycle_complement_no_orthogonal
    ((zero_edge_psd_iff_orthogonal sevenCycleComplement).mp h)

end DegreeFourPSD
