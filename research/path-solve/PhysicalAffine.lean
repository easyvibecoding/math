import HardnessFeasibility

namespace PhysicalAffine

open SparseEditReduction Matrix
open scoped BigOperators Matrix

variable {I N P : Type*} [Fintype N] [DecidableEq N]

def conductancePencil (K : Matrix N N ℝ) (b : I → N → ℝ) (s : Finset I) (z : I → ℝ) :=
  K + ∑ i ∈ s, z i • editMatrices b i

noncomputable def voltage (K : Matrix N N ℝ) (h : N → ℝ) : ℝ := h ⬝ᵥ (K⁻¹ *ᵥ h)

/-- The target keeps a free constant offset and must agree at every allowed
nonnegative query with the physical grounded network. -/
def HasPhysicalRealization [Fintype P] [DecidableEq P] (K : Matrix N N ℝ)
    (b : I → N → ℝ) (h : N → ℝ) (allows : Finset I → Prop) : Prop :=
  ∃ (A : I → Matrix P P ℝ) (c : P → ℝ) (γ : ℝ), (∀ i, (A i)ᵀ = A i) ∧
    ∀ s, allows s → ∀ z, (∀ i ∈ s, 0 ≤ z i) →
      IsUnit (pencil A s z).det ∧ γ + voltage (pencil A s z) c = voltage (conductancePencil K b s z) h

omit [DecidableEq N] in
private theorem congruence_outer (T : Matrix N N ℝ) (b : N → ℝ) :
    Tᵀ * vecMulVec b b * T = vecMulVec (Tᵀ *ᵥ b) (Tᵀ *ᵥ b) := by
  have left : Tᵀ * vecMulVec b b = vecMulVec (Tᵀ *ᵥ b) b := by
    ext i j
    simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  rw [left]
  ext i j
  simp [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc, mul_comm]

theorem whiten_congruence (T K : Matrix N N ℝ) (equiv : Tᵀ * K * T = 1)
    (b : I → N → ℝ) (s : Finset I) (z : I → ℝ) :
    Tᵀ * conductancePencil K b s z * T =
      pencil (editMatrices (fun i => Tᵀ *ᵥ b i)) s z := by
  simp only [conductancePencil, pencil, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, editMatrices, equiv, congruence_outer]

private theorem det_of_congruence {T K : Matrix N N ℝ} (h : (Tᵀ * K * T).det ≠ 0) :
    T.det ≠ 0 ∧ K.det ≠ 0 := by
  rw [det_mul, det_mul, det_transpose, mul_ne_zero_iff, mul_ne_zero_iff] at h
  exact h.1

theorem voltage_congruence (T M : Matrix N N ℝ) (h : N → ℝ)
    (hT : IsUnit T.det) (hM : IsUnit M.det) :
    voltage (Tᵀ * M * T) (Tᵀ *ᵥ h) = voltage M h := by
  have ht' : IsUnit Tᵀ.det := by rw [det_transpose]; exact hT
  have inv : (Tᵀ * M * T)⁻¹ = T⁻¹ * M⁻¹ * (Tᵀ)⁻¹ := by
    apply Matrix.inv_eq_right_inv
    calc
      (Tᵀ * M * T) * (T⁻¹ * M⁻¹ * (Tᵀ)⁻¹) =
          Tᵀ * (M * ((T * T⁻¹) * M⁻¹)) * (Tᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by simp [Matrix.mul_nonsing_inv _ hT, Matrix.mul_nonsing_inv _ hM,
        Matrix.mul_nonsing_inv _ ht']
  have inner : (T⁻¹ * M⁻¹ * (Tᵀ)⁻¹) *ᵥ Tᵀ *ᵥ h = T⁻¹ *ᵥ M⁻¹ *ᵥ h := by
    rw [mulVec_mulVec, Matrix.mul_assoc, (Tᵀ).nonsing_inv_mul ht', Matrix.mul_one, ← mulVec_mulVec]
  rw [voltage, voltage, inv, inner, mulVec_transpose, dotProduct_mulVec, vecMul_vecMul,
    Matrix.mul_nonsing_inv _ hT, vecMul_one]

theorem physical_iff_whitened [Fintype P] [DecidableEq P] (K T : Matrix N N ℝ)
    (equiv : Tᵀ * K * T = 1) (b : I → N → ℝ) (h : N → ℝ) (allows : Finset I → Prop)
    (empty : allows ∅) :
    HasPhysicalRealization (P := P) K b h allows ↔
      HasRealization (fun i => Tᵀ *ᵥ b i) (Tᵀ *ᵥ h) allows P := by
  have hT : IsUnit T.det := (det_of_congruence (by rw [equiv, det_one]; exact one_ne_zero)).1.isUnit
  have each (s : Finset I) (z : I → ℝ) (hz : ∀ i ∈ s, 0 ≤ z i) :
      voltage (conductancePencil K b s z) h =
        voltage (pencil (editMatrices (fun i => Tᵀ *ᵥ b i)) s z) (Tᵀ *ᵥ h) := by
    have eq := whiten_congruence T K equiv b s z
    have reg := positive_pencil (fun i => Tᵀ *ᵥ b i) s z hz
    have regular : IsUnit (conductancePencil K b s z).det := by
      apply Ne.isUnit
      have hn : (Tᵀ * conductancePencil K b s z * T).det ≠ 0 := by
        rw [eq]
        exact reg.ne_zero
      exact (det_of_congruence hn).2
    rw [← eq, voltage_congruence _ _ _ hT regular]
  rw [realization_iff_affine_voltage _ _ _ empty]
  constructor <;> rintro ⟨A,c,g,symm,correct⟩ <;> refine ⟨A,c,g,symm,?_⟩
  · intro s hs z hz
    obtain ⟨reg, eq⟩ := correct s hs z hz
    exact ⟨reg, eq.trans (each s z hz)⟩
  · intro s hs z hz
    obtain ⟨reg, eq⟩ := correct s hs z hz
    exact ⟨reg, eq.trans (each s z hz).symm⟩

theorem whitening_exists (K : Matrix N N ℝ) (spd : K.PosDef) :
    ∃ T : Matrix N N ℝ, Tᵀ = T ∧ T * T = K⁻¹ ∧ Tᵀ * K * T = 1 := by
  let invPSD := (spd.inv).posSemidef
  let T := invPSD.sqrt
  have symm : Tᵀ = T := by simpa only [← conjTranspose_eq_transpose_of_trivial] using invPSD.posSemidef_sqrt.1
  have sq : T * T = K⁻¹ := invPSD.sqrt_mul_self
  have h : T * (T * K) = 1 := by
    rw [← Matrix.mul_assoc, sq, K.nonsing_inv_mul (isUnit_iff_isUnit_det _ |>.mp spd.isUnit)]
  exact ⟨T,symm,sq,by rw [symm]; exact Matrix.mul_eq_one_comm.mp h⟩

theorem whitened_moment {K T : Matrix N N ℝ} (symm : Tᵀ = T) (sq : T * T = K⁻¹) (u v : N → ℝ) :
    (Tᵀ *ᵥ u) ⬝ᵥ (Tᵀ *ᵥ v) = u ⬝ᵥ (K⁻¹ *ᵥ v) := by
  rw [mulVec_transpose T, symm, ← dotProduct_mulVec, mulVec_mulVec, sq]

noncomputable def ratMoment (K : Matrix N N ℚ) (u v : N → ℚ) : ℚ := u ⬝ᵥ (K⁻¹ *ᵥ v)

theorem ratMoment_cast (K : Matrix N N ℚ) (regular : IsUnit K.det) (u v : N → ℚ) :
    (ratMoment K u v : ℝ) =
      (fun i => (u i : ℝ)) ⬝ᵥ ((K.map (Rat.castHom ℝ))⁻¹ *ᵥ (fun i => (v i : ℝ))) := by
  let f := Rat.castHom ℝ
  have inv : (K.map f)⁻¹ = K⁻¹.map f := by
    apply Matrix.inv_eq_right_inv
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul,
      K.mul_nonsing_inv regular, map_one]
  change f (ratMoment K u v) = _
  rw [ratMoment, inv, RingHom.map_dotProduct]
  congr 1
  exact funext (RingHom.map_mulVec f K⁻¹ v)

/-- The quadratic encoding of the physical rational instance uses exactly
the input inverse moments, with no square roots in its coefficients. -/
theorem rational_physical_iff_quadratic [DecidableEq I] (K : Matrix N N ℚ)
    (b : I → N → ℚ) (h : N → ℚ) (allows : Finset I → Prop)
    (hereditary : ∀ ⦃t s⦄, t ⊆ s → allows s → allows t)
    (singletons : ∀ i, allows {i}) (empty : allows ∅)
    (spd : (K.map (Rat.castHom ℝ)).PosDef) (regular : IsUnit K.det)
    (visible : ∀ i, ratMoment K (b i) h ≠ 0) :
    (∃ d ≤ 4, HasPhysicalRealization (P := Fin d) (K.map (Rat.castHom ℝ))
      (fun i j => (b i j : ℝ)) (fun j => (h j : ℝ)) allows) ↔
      HardnessFeasibility.AffineConstraints allows (fun i => ratMoment K (b i) h)
        (fun i j => ratMoment K (b i) (b j)) := by
  obtain ⟨T, symm, sq, equiv⟩ := whitening_exists _ spd
  have red (d : ℕ) := physical_iff_whitened (P := Fin d) _ T equiv
    (fun i j => (b i j : ℝ)) (fun j => (h j : ℝ)) allows empty
  simp_rw [red]
  apply HardnessFeasibility.affine_iff_quadratic _ _ _ hereditary singletons _ _ _ visible
  · intro i j
    rw [whitened_moment symm sq]
    exact ratMoment_cast _ regular _ _
  · intro i
    rw [whitened_moment symm sq]
    exact ratMoment_cast _ regular _ _

end PhysicalAffine
