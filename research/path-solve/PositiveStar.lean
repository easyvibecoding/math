import PhysicalAffine
import SparseEditHardness

namespace PositiveStar

open PhysicalAffine SparseEditReduction Matrix
open scoped BigOperators Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def weight (i : StarIndex V) : ℝ := if i = center then 1 else 1/2
private def leafDiagonal (i j : StarIndex V) : ℝ := if i = j ∧ i ≠ center then 1 else 0

private def Template (G : SimpleGraph V) (a b : ℝ) : Prop :=
  ∃ (v : StarIndex V → Fin 4 → ℝ) (c : Fin 4 → ℝ),
    (∀ i, c ⬝ᵥ v i = a^2 * weight i) ∧
    ∀ i j, (i = j ∨ (pairGraph G).Adj i j) →
      v i ⬝ᵥ v j = a^2 * weight i * weight j + b^2 * leafDiagonal i j

omit [Fintype V] [DecidableEq V] in
private theorem anchor_pair (G : SimpleGraph V) (i j : Fin 4) :
    (Sum.inl i : StarIndex V) = Sum.inl j ∨ (pairGraph G).Adj (.inl i) (.inl j) := by
  by_cases h : i = j
  · exact Or.inl (congrArg Sum.inl h)
  · exact Or.inr (by simp [pairGraph,h])

omit [Fintype V] in
private theorem template_iff (G : SimpleGraph V) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Template G a b ↔ HasOrthogonalVectors G := by
  constructor
  · rintro ⟨v,c,ov,gr⟩
    let pin : Fin 4 → ℝ := a⁻¹ • v center
    let c₀ : Fin 4 → ℝ := a⁻¹ • c
    let ix (i : Fin 3) : StarIndex V := .inl i.succ
    have ix_ne (i : Fin 3) : ix i ≠ center := by
      exact fun h => Fin.succ_ne_zero _ (Sum.inl.inj h)
    have g00 : v center ⬝ᵥ v center = a^2 := by
      simpa [weight,leafDiagonal] using gr center center (Or.inl rfl)
    have g0 (i : Fin 3) : v center ⬝ᵥ v (ix i) = a^2 / 2 := by
      have h := gr center (ix i) (anchor_pair G 0 i.succ)
      simp [weight,leafDiagonal,ix_ne] at h
      linarith
    have ga (i j : Fin 3) : v (ix i) ⬝ᵥ v (ix j) = a^2 / 4 + b^2 * (if i = j then 1 else 0) := by
      have h := gr (ix i) (ix j) (anchor_pair G i.succ j.succ)
      simp [weight,leafDiagonal,ix_ne,show ix i = ix j ↔ i = j from by simp [ix]] at h
      split_ifs at h ⊢ <;> linarith
    have ov0 : c ⬝ᵥ v center = a^2 := by simpa [weight] using ov center
    have ova (i : Fin 3) : c ⬝ᵥ v (ix i) = a^2 / 2 := by simpa [weight,ix_ne] using ov (ix i)
    let d (i : Fin 3) : Fin 4 → ℝ := pin + b⁻¹ • (v (ix i) - (1/2 : ℝ) • v center)
    have gpin : pin ⬝ᵥ pin = 1 := by
      simp [pin, smul_dotProduct, dotProduct_smul, g00]
      field_simp
      ring
    have d_pin (i : Fin 3) : pin ⬝ᵥ d i = 1 := by
      rw [show d i = pin + b⁻¹ • (v (ix i) - (1/2 : ℝ) • v center) from rfl, dotProduct_add, gpin]
      simp only [pin, smul_dotProduct, dotProduct_smul, dotProduct_sub, smul_eq_mul, g00, g0]
      ring
    have d_gram (i j : Fin 3) : d i ⬝ᵥ d j = 1 + if i = j then 1 else 0 := by
      rw [show d i = pin + b⁻¹ • (v (ix i) - (1/2 : ℝ) • v center) from rfl, add_dotProduct,
        d_pin]
      simp only [d, pin, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, dotProduct_add,
        smul_eq_mul, g00, ga, g0, dotProduct_comm (v (ix i)) (v center), dotProduct_comm (v (ix j)) (v center)]
      split_ifs <;> (field_simp; ring)
    have cpin : c₀ ⬝ᵥ pin = 1 := by
      simp [c₀, pin, smul_dotProduct, dotProduct_smul, ov0]
      field_simp
      ring
    have cd (i : Fin 3) : c₀ ⬝ᵥ d i = 1 := by
      rw [show d i = pin + b⁻¹ • (v (ix i) - (1/2 : ℝ) • v center) from rfl, dotProduct_add, cpin]
      simp only [c₀, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct, ov0, ova, smul_eq_mul]
      ring
    obtain ⟨coords,fixed,first,preserves⟩ := SparseEdits.star_anchor_coordinates 3 pin c₀ d
      gpin d_pin d_gram ((dotProduct_comm ..).trans cpin) (fun i => (dotProduct_comm ..).trans (cd i))
    have cu : c₀ ⬝ᵥ c₀ = 1 := by rw [fixed,gpin]
    have cc : c ⬝ᵥ c = a^2 := by
      simp only [c₀, smul_dotProduct, dotProduct_smul, smul_eq_mul] at cu
      field_simp at cu
      linarith
    have wov (i : V) : c ⬝ᵥ v (.inr i) = a^2 / 2 := by simpa [weight,center] using ov (.inr i)
    let u (i : V) : Fin 4 → ℝ := c₀ + b⁻¹ • (v (.inr i) - (1/2 : ℝ) • c)
    have proj (i : V) : c₀ ⬝ᵥ u i = 1 := by
      rw [show u i = c₀ + b⁻¹ • (v (.inr i) - (1/2 : ℝ) • c) from rfl, dotProduct_add, cu]
      simp only [c₀, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_dotProduct, cc, wov, smul_eq_mul]
      ring
    have grams (i j : V) (h : i = j ∨ G.Adj i j) :
        u i ⬝ᵥ u j = 1 + if i = j then 1 else 0 := by
      have data := gr (.inr i) (.inr j) (by
        rcases h with rfl | e
        · exact Or.inl rfl
        · exact Or.inr e)
      have known : v (.inr i) ⬝ᵥ v (.inr j) = a^2 / 4 + b^2 * (if i = j then 1 else 0) := by
        simp [weight,leafDiagonal,center] at data
        split_ifs at data ⊢ <;> linarith
      rw [show u i = c₀ + b⁻¹ • (v (.inr i) - (1/2 : ℝ) • c) from rfl, add_dotProduct, proj]
      simp only [u, c₀, smul_dotProduct, dotProduct_smul, sub_dotProduct, dotProduct_sub, dotProduct_add,
        smul_eq_mul, cc, known, wov, dotProduct_comm (v (.inr i)) c, dotProduct_comm (v (.inr j)) c]
      split_ifs <;> (field_simp; ring)
    have coordFirst (x : Fin 4 → ℝ) : coords x 0 = c₀ ⬝ᵥ x := by
      rw [first,fixed]
    apply (SparseEdits.normalized_star_equiv 3 G.Adj).mp
    refine ⟨fun i => coords (u i), ?_, ?_, ?_⟩
    · intro i
      exact (coordFirst (u i)).trans (proj i)
    · intro i
      change coords (u i) ⬝ᵥ coords (u i) = _
      rw [preserves, grams _ _ (Or.inl rfl)]
      norm_num
    · intro i j e
      change coords (u i) ⬝ᵥ coords (u j) = _
      rw [preserves, grams _ _ (Or.inr e)]
      simp [e.ne]
  · intro orth
    obtain ⟨u, first, unit, edge⟩ := (SparseEdits.normalized_star_equiv 3 G.Adj).mpr orth
    let e (i : Fin 4) : Fin 4 → ℝ := Pi.single i 1
    let residual : StarIndex V → Fin 4 → ℝ
      | .inl i => if i = 0 then 0 else e i
      | .inr i => u i - e 0
    let c := a • e 0
    let v (i : StarIndex V) := (a * weight i) • e 0 + b • residual i
    have egram (i j : Fin 4) : e i ⬝ᵥ e j = if i = j then 1 else 0 := by
      simp [e, dotProduct_single, Pi.single_apply, eq_comm]
    have eunit : e 0 ⬝ᵥ e 0 = 1 := by simp [egram]
    have uov (i : V) : e 0 ⬝ᵥ u i = 1 := by simpa [e, single_dotProduct] using first i
    have perpendicular (i : StarIndex V) : e 0 ⬝ᵥ residual i = 0 := by
      rcases i with i | i
      · by_cases eq : i = 0 <;> simp [residual,egram,eq,eq_comm]
      · simp [residual,dotProduct_sub,uov,eunit]
    have resgram (i j : StarIndex V) (h : i = j ∨ (pairGraph G).Adj i j) :
        residual i ⬝ᵥ residual j = leafDiagonal i j := by
      rcases i with i | i <;> rcases j with j | j
      · by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
          simp [residual,leafDiagonal,center,hi,hj,egram,eq_comm]
      · simp [pairGraph] at h
      · simp [pairGraph] at h
      · have original : u i ⬝ᵥ u j = 1 + (if i = j then 1 else 0) := by
          rcases h with eq | ed
          · cases eq
            simpa [one_add_one_eq_two] using unit i
          · have ed' : G.Adj i j := ed
            simpa [ed'.ne] using edge i j ed'
        simp [residual,leafDiagonal,center,sub_dotProduct,dotProduct_sub,
          original,uov,dotProduct_comm (u i) (e 0),eunit]
    refine ⟨v,c,?_,?_⟩
    · intro i
      simp [v,c,dotProduct_add,smul_dotProduct,dotProduct_smul,perpendicular,eunit]
      ring
    · intro i j h
      simp [v,dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
        perpendicular,dotProduct_comm (residual i) (e 0),eunit,resgram _ _ h]
      ring


private def leafSet : Finset (StarIndex V) := Finset.univ.erase center

private def e (i : StarIndex V) : StarIndex V → ℝ := Pi.single i 1

/-- Unit shunts and reference conductance one on every branch. The center
shunt is an edit in the response model and is absent from the branch sum. -/
def baseline : Matrix (StarIndex V) (StarIndex V) ℝ :=
  pencil (editMatrices starEdits) leafSet (fun _ => 1)

private noncomputable def alpha : ℝ := 2 / ((leafSet (V := V)).card + 2)

private theorem alpha_pos : 0 < alpha (V := V) := by unfold alpha; positivity

private noncomputable def portSolution (i : StarIndex V) : ℝ := alpha (V := V) * weight i

private theorem starEdits_dot (i : StarIndex V) (x : StarIndex V → ℝ) :
    starEdits i ⬝ᵥ x = if i = center then x center else x center - x i := by
  by_cases h : i = center
  · subst i
    simp [starEdits_center, single_dotProduct]
  · simp [starEdits_leaf h, sub_dotProduct, single_dotProduct, h]

private theorem baseline_apply (x : StarIndex V → ℝ) :
    baseline *ᵥ x = x + ∑ i ∈ leafSet, (x center - x i) • (e center - e i) := by
  rw [baseline, pencil_mulVec]
  simp only [PatchTemplates.shifted, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h : i ≠ center := (Finset.mem_erase.mp hi).1
  rw [starEdits_dot, if_neg h, starEdits_leaf h]
  rfl

private theorem center_row (x : StarIndex V → ℝ) :
    (baseline *ᵥ x) center = x center + ∑ i ∈ leafSet, (x center - x i) := by
  rw [baseline_apply]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [e, Pi.single_eq_of_ne ((Finset.mem_erase.mp hi).1.symm)]

private theorem leaf_row (x : StarIndex V → ℝ) {j : StarIndex V} (hj : j ≠ center) :
    (baseline *ᵥ x) j = 2 * x j - x center := by
  rw [baseline_apply]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, e,
    Pi.single_eq_of_ne hj, zero_sub]
  have eq : (∑ i ∈ leafSet, (x center - x i) * (-((Pi.single i (1 : ℝ) : StarIndex V → ℝ) j))) = -(x center - x j) := by
    simp [Pi.single_apply, leafSet, hj, mul_ite, eq_comm]
  rw [eq]
  ring

private theorem leaf_basis {j : StarIndex V} (hj : j ≠ center) :
    baseline *ᵥ e j = (2 : ℝ) • e j - e center := by
  funext k
  by_cases hk : k = center
  · subst k
    rw [center_row]
    simp only [e, Pi.single_eq_of_ne (Ne.symm hj), zero_sub, Finset.sum_neg_distrib,
      zero_add, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_zero]
    rw [show (∑ i ∈ leafSet (V := V), Pi.single j (1 : ℝ) i) = 1 by
      simp [Pi.single_apply, eq_comm, leafSet, hj]]
  · rw [leaf_row _ hk]
    simp [e, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne (Ne.symm hj)]

private theorem baseline_port : baseline *ᵥ portSolution = starPort (V := V) := by
  funext k
  by_cases hk : k = center
  · subst k
    rw [center_row]
    simp only [portSolution, weight, if_pos rfl, if_true, mul_one, starPort, Pi.single_eq_same]
    have hs : (∑ i ∈ leafSet (V := V), (alpha (V := V) - alpha (V := V) * (if i = center then 1 else 1/2))) =
        ((leafSet (V := V)).card : ℝ) * (alpha (V := V) / 2) := by
      calc
        _ = ∑ i ∈ leafSet (V := V), alpha (V := V) / 2 := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [if_neg (Finset.mem_erase.mp hi).1]
          ring
        _ = _ := by simp
    rw [hs]
    simp only [alpha]
    have hp : ((leafSet (V := V)).card : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hp]
    ring
  · rw [leaf_row _ hk]
    simp [starPort, Pi.single_eq_of_ne hk, portSolution, weight, hk]
    ring

private theorem baseline_regular : IsUnit (baseline (V := V)).det :=
  positive_pencil (starEdits (V := V)) leafSet (fun _ => 1) (fun _ _ => zero_le_one)

private theorem inverse_apply {w y : StarIndex V → ℝ} (solves : baseline *ᵥ y = w) :
    (baseline (V := V))⁻¹ *ᵥ w = y := by
  rw [← solves, mulVec_mulVec, baseline.nonsing_inv_mul baseline_regular, one_mulVec]

private theorem inverse_port : (baseline (V := V))⁻¹ *ᵥ starPort = portSolution :=
  inverse_apply baseline_port

private theorem inverse_edit {j : StarIndex V} (hj : j ≠ center) :
    (baseline (V := V))⁻¹ *ᵥ starEdits j =
      (1/2 : ℝ) • portSolution - (1/2 : ℝ) • e j := by
  apply inverse_apply
  rw [mulVec_sub, mulVec_smul, mulVec_smul, baseline_port, leaf_basis hj, starEdits_leaf hj]
  funext k
  simp [e, starPort, Pi.smul_apply, Pi.sub_apply]
  ring

theorem port_moment (i : StarIndex V) :
    starEdits i ⬝ᵥ ((baseline (V := V))⁻¹ *ᵥ starPort) = alpha (V := V) * weight i := by
  rw [inverse_port, starEdits_dot]
  by_cases hi : i = center
  · simp [hi,portSolution,weight]
  · simp [hi,portSolution,weight]
    ring

theorem branch_moment (i j : StarIndex V) :
    starEdits i ⬝ᵥ ((baseline (V := V))⁻¹ *ᵥ starEdits j) =
      alpha (V := V) * weight i * weight j + (1/2 : ℝ) * leafDiagonal i j := by
  by_cases hj : j = center
  · subst j
    rw [starEdits_center]
    change starEdits i ⬝ᵥ ((baseline (V := V))⁻¹ *ᵥ starPort) = _
    simp [port_moment,weight,leafDiagonal]
  · rw [inverse_edit hj, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← inverse_port, port_moment, starEdits_dot]
    by_cases hi : i = center
    · subst i
      simp [weight,leafDiagonal,hj,e, Pi.single_eq_of_ne (Ne.symm hj)]
      ring
    · by_cases equal : i = j
      · subst i
        simp [weight,leafDiagonal,hj,e, Pi.single_eq_of_ne (Ne.symm hj)]
        ring
      · have different : ¬(i = j ∧ i ≠ center) := fun h => equal h.1
        simp only [weight, if_neg hi, if_neg hj, leafDiagonal, if_neg different, mul_zero, add_zero,
          e, Pi.single_eq_of_ne (Ne.symm hj), Pi.single_eq_of_ne equal, sub_zero, if_neg hi]
        ring

private theorem baseline_posDef : (baseline (V := V)).PosDef := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [baseline,pencil,editMatrices,Matrix.transpose_apply,Matrix.sum_apply,vecMulVec_apply,mul_comm,
      Matrix.one_apply, eq_comm]
  · intro x hx
    have xx : 0 < x ⬝ᵥ x :=
      lt_of_le_of_ne (Finset.sum_nonneg (fun k _ => mul_self_nonneg (x k)))
        (Ne.symm (dotProduct_self_eq_zero.not.mpr hx))
    rw [star_trivial, baseline_apply, dotProduct_add]
    apply add_pos_of_pos_of_nonneg xx
    have pull (s : Finset (StarIndex V)) (f : StarIndex V → StarIndex V → ℝ) :
        x ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, x ⬝ᵥ f i := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.sum_insert,hi,dotProduct_add,ih]
    rw [pull]
    apply Finset.sum_nonneg
    intro i hi
    rw [dotProduct_smul, smul_eq_mul, dotProduct_sub]
    simpa [e, dotProduct_single] using mul_self_nonneg (x center - x i)

theorem positive_star_iff (G : SimpleGraph V) :
    (∃ d ≤ 4, HasPhysicalRealization (P := Fin d) baseline starEdits starPort (starAllows G)) ↔
      HasOrthogonalVectors G := by
  obtain ⟨T, symm, sq, congruence⟩ := whitening_exists (baseline (V := V)) baseline_posDef
  let w (i : StarIndex V) := Tᵀ *ᵥ starEdits i
  let h := Tᵀ *ᵥ starPort (V := V)
  have overlap (i : StarIndex V) : w i ⬝ᵥ h = alpha (V := V) * weight i := by
    change (Tᵀ *ᵥ starEdits i) ⬝ᵥ (Tᵀ *ᵥ starPort) = _
    rw [whitened_moment symm sq,port_moment]
  have gram (i j : StarIndex V) :
      w i ⬝ᵥ w j = alpha (V := V) * weight i * weight j + (1/2 : ℝ) * leafDiagonal i j := by
    simp only [w,whitened_moment symm sq,branch_moment]
  have vis (i : StarIndex V) : w i ⬝ᵥ h ≠ 0 := by
    rw [overlap]
    apply mul_ne_zero alpha_pos.ne'
    unfold weight
    split <;> norm_num
  have query (d : ℕ) := (physical_iff_whitened (P := Fin d) _ T congruence _ _ _ (star_empty G)).trans
    (realization_iff_gram w h (starAllows G) (fun _ _ => star_hereditary G) (star_singletons G) vis)
  simp_rw [query]
  have eq : (∃ d ≤ 4, HasGramVectors w h (starAllows G) (Fin d)) ↔
      HasGramVectors w h (starAllows G) (Fin 4) :=
    ⟨fun ⟨_,le,witness⟩ => pad_gram w h _ le witness, fun witness => ⟨4, le_rfl,witness⟩⟩
  rw [eq, ← template_iff G (Real.sqrt_pos.2 (alpha_pos (V := V))).ne'
    (Real.sqrt_pos.2 (show (0:ℝ) < 1/2 by norm_num)).ne']
  have ap := Real.sq_sqrt (alpha_pos (V := V)).le
  have bp := Real.sq_sqrt (show (0:ℝ) ≤ 1/2 by norm_num)
  constructor
  · rintro ⟨v,c,ov,gr⟩
    refine ⟨v,c,?_,?_⟩
    · intro i
      rw [ap, ← overlap]
      exact ov i
    · intro i j eij
      rw [ap,bp,← gram]
      rcases eij with rfl | eij
      · exact gr {i} (star_singletons G i) i (by simp) i (by simp)
      · exact gr {i,j} (star_pair G eij) i (by simp) j (by simp)
  · rintro ⟨v,c,ov,gr⟩
    refine ⟨v,c,?_,?_⟩
    · intro i
      rw [overlap,← ap]
      exact ov i
    · intro s hs i hi j hj
      rw [gram,← ap,← bp]
      apply gr
      by_cases eq : i = j
      · exact Or.inl eq
      · exact Or.inr (hs.2 hi hj eq)

/-- Integer incidence columns carried as rationals in the physical input. -/
def rationalEdits (i : StarIndex V) : StarIndex V → ℚ :=
  if i = center then Pi.single center 1 else Pi.single center 1 - Pi.single i 1

def rationalReference : Matrix (StarIndex V) (StarIndex V) ℚ :=
  1 + ∑ i ∈ leafSet, vecMulVec (rationalEdits i) (rationalEdits i)

omit [Fintype V] in
theorem rationalEdits_cast (i j : StarIndex V) : (rationalEdits i j : ℝ) = starEdits i j := by
  by_cases h : i = center
  · subst i
    rw [starEdits_center]
    simp [rationalEdits, Pi.single_apply]
    split <;> norm_num
  · rw [starEdits_leaf h]
    simp only [rationalEdits, if_neg h, Pi.sub_apply, Rat.cast_sub, Pi.single_apply]
    split <;> split <;> norm_num

theorem rationalReference_cast : (rationalReference (V := V)).map (Rat.castHom ℝ) = baseline := by
  ext i j
  simp only [rationalReference, baseline, pencil, Matrix.map_apply, Matrix.add_apply,
    Matrix.sum_apply, Matrix.one_apply, editMatrices, vecMulVec_apply, one_smul]
  by_cases h : i = j <;> simp [rationalEdits_cast, h]

/-- A physical star decision instance with a positive unit branch baseline. -/
def PositiveStarDecision (G : SimpleGraph V) : Prop :=
  ∃ d ≤ 4, HasPhysicalRealization (P := Fin d) baseline starEdits starPort (starAllows G)

theorem positiveStarDecision_iff (G : SimpleGraph V) : PositiveStarDecision G ↔ HasOrthogonalVectors G :=
  positive_star_iff G

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
theorem etrInv_iff_positive_star {n m : ℕ}
    (clauses : Fin m → SparseEditHardness.Clause (Fin n)) :
    SparseEditHardness.Feasible clauses ↔ PositiveStarDecision (SparseEditHardness.orthogonalityGraph clauses) :=
  (SparseEditHardness.etrInv_iff_orthogonality clauses).trans
    (positiveStarDecision_iff (SparseEditHardness.orthogonalityGraph clauses)).symm


end PositiveStar

#print axioms PositiveStar.etrInv_iff_positive_star
