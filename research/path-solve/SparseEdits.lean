import PatchTemplates
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace SparseEdits

open scoped Matrix BigOperators

variable {ι n p d : Type*} [Fintype n] [Fintype p]

private theorem dot_sum (v : n → ℝ) (s : Finset ι) (f : ι → n → ℝ) :
    dotProduct v (∑ i ∈ s, f i) = ∑ i ∈ s, dotProduct v (f i) := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem dot_shifted (w : ι → n → ℝ) (a : ι → ℝ) (s : Finset ι) (v x : n → ℝ) :
    dotProduct v (PatchTemplates.shifted w a s x) =
      dotProduct v x + ∑ i ∈ s, (a i * dotProduct (w i) x) * dotProduct v (w i) := by
  simp only [PatchTemplates.shifted, dotProduct_add, dot_sum, dotProduct_smul, smul_eq_mul]

/-- Matching the source overlaps and the Gram entries on a support preserves
the selected voltage correction for every nonnegative edit on that support. -/
theorem gram_preserves_response
    (w : ι → n → ℝ) (v : ι → p → ℝ) (h x : n → ℝ) (c y : p → ℝ)
    (s : Finset ι) (a : ι → ℝ) (positive : ∀ i ∈ s, 0 ≤ a i)
    (source : ∀ i ∈ s, dotProduct (w i) h = dotProduct (v i) c)
    (gram : ∀ i ∈ s, ∀ j ∈ s, dotProduct (w i) (w j) = dotProduct (v i) (v j))
    (full : PatchTemplates.shifted w a s x = h)
    (small : PatchTemplates.shifted v a s y = c) :
    dotProduct h (x - h) = dotProduct c (y - c) := by
  let response : n → ℝ := h - ∑ i ∈ s, (a i * dotProduct (v i) y) • w i
  have response_drop (j : ι) (hj : j ∈ s) :
      dotProduct (w j) response = dotProduct (v j) y := by
    have hs := congrArg (dotProduct (v j)) small
    rw [dot_shifted] at hs
    simp only [response, dotProduct_sub, dot_sum, dotProduct_smul, smul_eq_mul]
    rw [source j hj]
    have eq_sum :
        (∑ i ∈ s, (a i * dotProduct (v i) y) * dotProduct (w j) (w i)) =
        ∑ i ∈ s, (a i * dotProduct (v i) y) * dotProduct (v j) (v i) := by
      exact Finset.sum_congr rfl fun i hi => by rw [gram j hj i hi]
    rw [eq_sum, ← hs, add_sub_cancel_right]
  have eq_shift : PatchTemplates.shifted w a s response = h := by
    unfold PatchTemplates.shifted
    have rewrite_sum :
        (∑ i ∈ s, (a i * dotProduct (w i) response) • w i) =
        ∑ i ∈ s, (a i * dotProduct (v i) y) • w i := by
      exact Finset.sum_congr rfl fun i hi => by rw [response_drop i hi]
    rw [rewrite_sum]
    dsimp only [response]
    rw [sub_add_cancel]
  have same := PatchTemplates.shifted_injective w a s positive (full.trans eq_shift.symm)
  have shifted_x : response - h = -(∑ i ∈ s, (a i * dotProduct (v i) y) • w i) := by
    dsimp only [response]
    abel
  have shifted_y : y - c = -(∑ i ∈ s, (a i * dotProduct (v i) y) • v i) := by
    rw [← small, PatchTemplates.shifted]
    abel
  rw [same, shifted_x, shifted_y]
  simp only [dotProduct_neg, dot_sum, dotProduct_smul, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [dotProduct_comm h (w i), source i hi, dotProduct_comm (v i) c]

/-- The first and second coefficients of a symmetric pencil extract a Gram
completion on the observed diagonals and pairs. -/
theorem gram_from_symmetric_moments
    (A : ι → Matrix p p ℝ) (c : p → ℝ) (a : ι → ℝ)
    (G : ι → ι → ℝ) (known : ι → ι → Prop)
    (visible : ∀ i, a i ≠ 0) (symmetric : ∀ i, (A i)ᵀ = A i)
    (first : ∀ i, dotProduct c ((A i).mulVec c) = a i ^ 2)
    (second : ∀ i j, known i j →
      dotProduct c ((A i).mulVec ((A j).mulVec c)) +
      dotProduct c ((A j).mulVec ((A i).mulVec c)) = 2 * a i * a j * G i j) :
    ∃ v : ι → p → ℝ, (∀ i, dotProduct c (v i) = a i) ∧
      (∀ i j, known i j → dotProduct (v i) (v j) = G i j) := by
  let v (i : ι) := (a i)⁻¹ • (A i).mulVec c
  refine ⟨v, ?_, ?_⟩
  · intro i
    simp only [v, dotProduct_smul, smul_eq_mul, first]
    field_simp [visible i]
    ring
  · intro i j hij
    have move (i j : ι) :
        dotProduct c ((A i).mulVec ((A j).mulVec c)) =
        dotProduct ((A i).mulVec c) ((A j).mulVec c) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, symmetric i]
    have hij' := second i j hij
    rw [move, move, dotProduct_comm ((A j).mulVec c) ((A i).mulVec c)] at hij'
    have dot : dotProduct ((A i).mulVec c) ((A j).mulVec c) = a i * a j * G i j := by
      linarith
    simp only [v, smul_dotProduct, dotProduct_smul, smul_eq_mul, dot]
    field_simp [visible i, visible j]
    ring

/-- A Euclidean quadratic form factored as a bilinear form through d real
coordinates on each side has rank at most d. -/
theorem gram_rank_of_bilinear [Fintype ι] [Fintype d]
    (W : Matrix n ι ℝ) (U V : Matrix d ι ℝ)
    (quadratic : ∀ x, dotProduct (W.mulVec x) (W.mulVec x) =
                      dotProduct (U.mulVec x) (V.mulVec x)) :
    W.rank ≤ Fintype.card d := by
  have hker : LinearMap.ker U.mulVecLin ≤ LinearMap.ker W.mulVecLin := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx ⊢
    apply dotProduct_self_eq_zero.mp
    rw [quadratic, hx, zero_dotProduct]
  have ranks := Submodule.finrank_mono hker
  have hu := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
  have hw := LinearMap.finrank_range_add_finrank_ker W.mulVecLin
  have bound : W.rank ≤ U.rank := by
    unfold Matrix.rank
    omega
  exact bound.trans (Matrix.rank_le_card_height U)

private theorem eval_pullback {m : Type*} [Fintype ι] [Fintype m]
    (X Y : Matrix m ι ℝ) (x : ι → ℝ) :
    dotProduct x ((Xᵀ * Y).mulVec x) = dotProduct (X.mulVec x) (Y.mulVec x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

/-- Full pair data at a collocated port bounds the order even for a
nonsymmetric affine pencil. Nonzero singleton overlaps remove no rank. -/
theorem paired_moments_order [Fintype ι] [DecidableEq ι] [Fintype d]
    (W : Matrix n ι ℝ) (a : ι → ℝ) (visible : ∀ i, a i ≠ 0)
    (U V : Matrix d ι ℝ)
    (pairs :
      let T := W * Matrix.diagonal a
      Tᵀ * T + Tᵀ * T = Uᵀ * V + Vᵀ * U) :
    W.rank ≤ Fintype.card d := by
  let T := W * Matrix.diagonal a
  have quadratic (x : ι → ℝ) :
      dotProduct (T.mulVec x) (T.mulVec x) = dotProduct (U.mulVec x) (V.mulVec x) := by
    change Tᵀ * T + Tᵀ * T = Uᵀ * V + Vᵀ * U at pairs
    have eq := congrArg (fun B : Matrix ι ι ℝ => dotProduct x (B.mulVec x)) pairs
    simp only [Matrix.add_mulVec, dotProduct_add, eval_pullback] at eq
    rw [dotProduct_comm (V.mulVec x) (U.mulVec x)] at eq
    linarith
  have hdiag : Matrix.diagonal a * Matrix.diagonal (fun i => (a i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun i => mul_inv_cancel₀ (visible i))
  calc
    W.rank = (T * Matrix.diagonal (fun i => (a i)⁻¹)).rank := by
      dsimp only [T]
      rw [Matrix.mul_assoc, hdiag, Matrix.mul_one]
    _ ≤ T.rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card d := gram_rank_of_bilinear T U V quadratic

/-- After fixing the unit port to the first coordinate, star overlaps and
edge data are exactly unit orthogonality constraints in one less dimension. -/
theorem normalized_star_equiv (k : ℕ) (edge : ι → ι → Prop) :
    (∃ v : ι → Fin (k + 1) → ℝ, (∀ i, v i 0 = 1) ∧
      (∀ i, dotProduct (v i) (v i) = 2) ∧
      (∀ i j, edge i j → dotProduct (v i) (v j) = 1)) ↔
    (∃ v : ι → Fin k → ℝ, (∀ i, dotProduct (v i) (v i) = 1) ∧
      (∀ i j, edge i j → dotProduct (v i) (v j) = 0)) := by
  constructor
  · rintro ⟨v, port, unit, pairs⟩
    refine ⟨fun i j => v i j.succ, ?_, ?_⟩
    · intro i
      have h := unit i
      simp only [dotProduct, Fin.sum_univ_succ, port, one_mul] at h ⊢
      linarith
    · intro i j hij
      have h := pairs i j hij
      simp only [dotProduct, Fin.sum_univ_succ, port, one_mul] at h ⊢
      linarith
  · rintro ⟨v, unit, pairs⟩
    refine ⟨fun i => Fin.cons 1 (v i), by simp, ?_, ?_⟩
    · intro i
      have h := unit i
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h ⊢
      linarith
    · intro i j hij
      have h := pairs i j hij
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] at h ⊢
      linarith

/-- The center shunt and k dummy leaves fix the port, even if its norm was
initially unspecified. Their residual vectors give the other k coordinates. -/
theorem star_anchor_coordinates (k : ℕ) (pin port : Fin (k + 1) → ℝ)
    (dummy : Fin k → Fin (k + 1) → ℝ)
    (pin_unit : dotProduct pin pin = 1)
    (pin_dummy : ∀ i, dotProduct pin (dummy i) = 1)
    (dummy_gram : ∀ i j, dotProduct (dummy i) (dummy j) = 1 + if i = j then 1 else 0)
    (port_pin : dotProduct pin port = 1)
    (port_dummy : ∀ i, dotProduct (dummy i) port = 1) :
    ∃ coords : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ),
      port = pin ∧ (∀ v, coords v 0 = dotProduct pin v) ∧
      ∀ v u, dotProduct (coords v) (coords u) = dotProduct v u := by
  let column : Fin (k + 1) → Fin (k + 1) → ℝ :=
    Fin.cons pin (fun i => dummy i - pin)
  let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i j => column j i
  have columns_orthonormal : Bᵀ * B = 1 := by
    ext i j
    change dotProduct (column i) (column j) = (1 : Matrix _ _ ℝ) i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp [column, pin_unit]
      · simp [column, dotProduct_sub, pin_dummy, pin_unit, Matrix.one_apply, Ne.symm (Fin.succ_ne_zero b)]
    · refine Fin.cases ?_ (fun b => ?_) j
      · simp [column, sub_dotProduct, dotProduct_comm (dummy a) pin, pin_dummy, pin_unit]
      · simp [column, dotProduct_sub, sub_dotProduct, dotProduct_comm (dummy a) pin,
          pin_unit, pin_dummy, dummy_gram, Matrix.one_apply]
  have rows_orthonormal : B * Bᵀ = 1 := Matrix.mul_eq_one_comm.mp columns_orthonormal
  have coord (v : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
      Bᵀ.mulVec v i = dotProduct (column i) v := rfl
  have all_coords : Bᵀ.mulVec port = Bᵀ.mulVec pin := by
    funext i
    rw [coord, coord]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [column, port_pin, pin_unit]
    · simp [column, sub_dotProduct, port_dummy, port_pin, dotProduct_comm (dummy j) pin,
        pin_dummy, pin_unit]
  refine ⟨Bᵀ.mulVec, ?_, ?_, ?_⟩
  · have eq := congrArg (B.mulVec) all_coords
    simpa only [Matrix.mulVec_mulVec, rows_orthonormal, Matrix.one_mulVec] using eq
  · intro v
    simpa only [column, Fin.cons_zero] using coord v 0
  · intro v u
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, rows_orthonormal, Matrix.one_mulVec]

/-- Every nonnegative edit set has a unique solution in the whitened system. -/
theorem shifted_surjective (w : ι → n → ℝ) (a : ι → ℝ) (s : Finset ι)
    (ha : ∀ i ∈ s, 0 ≤ a i) : Function.Surjective (PatchTemplates.shifted w a s) := by
  let f : (n → ℝ) →ₗ[ℝ] (n → ℝ) :=
    { toFun := PatchTemplates.shifted w a s
      map_add' := fun x y => by
        simp only [PatchTemplates.shifted, dotProduct_add, mul_add, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r x => by
        simp only [RingHom.id_apply, PatchTemplates.shifted, dotProduct_smul, smul_eq_mul,
          smul_add, Finset.smul_sum, smul_smul]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        congr 1
        ring }
  exact LinearMap.surjective_of_injective
    (show Function.Injective f from PatchTemplates.shifted_injective w a s ha)

/-- A chordless path of fewer than k steps starting at a directly visible edit.
Its other vertices are orthogonal to the input. -/
structure BudgetPath (w : ι → n → ℝ) (h : n → ℝ) (k : ℕ) (edit : ι) where
  length : ℕ
  within : length < k
  vertex : ℕ → ι
  last : vertex length = edit
  distinct : Set.InjOn vertex {i | i ≤ length}
  visible : dotProduct (w (vertex 0)) h ≠ 0
  quiet : ∀ j, 0 < j → j ≤ length → dotProduct (w (vertex j)) h = 0
  adjacent : ∀ j < length, dotProduct (w (vertex (j + 1))) (w (vertex j)) ≠ 0
  chordless : ∀ j ≤ length, ∀ i, i + 1 < j → dotProduct (w (vertex j)) (w (vertex i)) = 0

def responseVectors (w : ι → n → ℝ) (h : n → ℝ) (k : ℕ) : Set (n → ℝ) :=
  {r | ∃ (s : Finset ι) (a : ι → ℝ) (x : n → ℝ), s.card ≤ k ∧
    (∀ i ∈ s, 0 ≤ a i) ∧ PatchTemplates.shifted w a s x = h ∧ r = x - h}

def responseSpace (w : ι → n → ℝ) (h : n → ℝ) (k : ℕ) : Submodule ℝ (n → ℝ) :=
  Submodule.span ℝ (responseVectors w h k)

/-- Unit increments on the prefixes of the path suffice to witness an edit
direction in the span of budgeted exact responses. -/
theorem budget_path_lower [DecidableEq ι] (w : ι → n → ℝ) (h : n → ℝ)
    (k : ℕ) (edit : ι) (path : BudgetPath w h k edit) :
    w edit ∈ responseSpace w h k := by
  let edits (j : ℕ) := (Finset.range j).image path.vertex
  have solves (j : ℕ) : ∃ x, PatchTemplates.shifted w (fun _ => 1) (edits j) x = h :=
    shifted_surjective _ _ _ (fun _ _ => zero_le_one) _
  choose x hx using solves
  have prefix_solve (j : ℕ) (hj : j ≤ path.length + 1) :
      PatchTemplates.shifted (fun i => w (path.vertex i)) (fun _ => 1) (Finset.range j) (x j) = h := by
    have injective : ∀ i ∈ Finset.range j, ∀ l ∈ Finset.range j,
        path.vertex i = path.vertex l → i = l := by
      intro i hi l hl same
      have hi' := Finset.mem_range.mp hi
      have hl' := Finset.mem_range.mp hl
      exact path.distinct (by show i ≤ path.length; omega) (by show l ≤ path.length; omega) same
    simpa only [PatchTemplates.shifted, edits, Finset.sum_image injective] using hx j
  have contained (j : ℕ) (hj : j ≤ path.length + 1) : x j - h ∈ responseSpace w h k := by
    have size : (edits j).card ≤ k := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_range]
      have := path.within
      omega
    exact Submodule.subset_span ⟨edits j, fun _ => 1, x j, size, fun _ _ => zero_le_one, hx j, rfl⟩
  rw [← path.last]
  exact PatchTemplates.chordless_path_certificate (fun i => w (path.vertex i)) (fun _ => 1)
    h path.length (fun _ _ => zero_lt_one) path.visible path.quiet path.adjacent
    path.chordless x prefix_solve (responseSpace w h k) contained _ le_rfl

/-- The graph separation certificates and chordless paths give both sides of
the span identity. The separator is the union of the reached components of
the active support in the graph proof. -/
theorem budget_response_space_eq [DecidableEq ι] (w : ι → n → ℝ) (h : n → ℝ) (k : ℕ)
    (separator : ∀ (s : Finset ι), s.card ≤ k →
      ∃ kept ⊆ s, (∀ i ∈ kept, Nonempty (BudgetPath w h k i)) ∧
        (∀ i ∈ s \ kept, dotProduct (w i) h = 0) ∧
        (∀ i ∈ s \ kept, ∀ j ∈ kept, dotProduct (w i) (w j) = 0)) :
    responseSpace w h k =
      Submodule.span ℝ {v | ∃ i, Nonempty (BudgetPath w h k i) ∧ v = w i} := by
  let U := Submodule.span ℝ {v | ∃ i, Nonempty (BudgetPath w h k i) ∧ v = w i}
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro r ⟨s, a, x, size, ha, full, rfl⟩
    obtain ⟨kept, subset, paths, quiet, separate⟩ := separator s size
    obtain ⟨y, small⟩ := shifted_surjective w a kept (fun i hi => ha i (subset hi)) h
    have keptMem : ∀ j ∈ kept, w j ∈ U := fun j hj =>
      Submodule.subset_span ⟨j, paths j hj, rfl⟩
    exact (PatchTemplates.omit_invisible w a s kept subset ha h x y quiet separate full small U keptMem).2
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, ⟨path⟩, rfl⟩
    exact budget_path_lower w h k i path

/-- The edit graph contains a link for every nonzero off-diagonal
entry of the Gram matrix. -/
def interactionGraph (w : ι → n → ℝ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ dotProduct (w i) (w j) ≠ 0
  symm := fun i j ⟨distinct, overlap⟩ =>
    ⟨distinct.symm, by rwa [dotProduct_comm]⟩
  loopless := fun _ h => h.1 rfl

private theorem length_take {G : SimpleGraph ι} {r i : ι} (p : G.Walk r i) (j : ℕ) :
    (p.take j).length = min j p.length := by
  induction p generalizing j with
  | nil => simp [SimpleGraph.Walk.take]
  | cons adjacent p ih =>
    cases j with
    | zero => simp [SimpleGraph.Walk.take]
    | succ j => simp [SimpleGraph.Walk.take, ih, Nat.succ_min_succ]

private theorem length_drop {G : SimpleGraph ι} {r i : ι} (p : G.Walk r i) (j : ℕ) :
    (p.drop j).length = p.length - j := by
  induction p generalizing j with
  | nil => simp [SimpleGraph.Walk.drop]
  | cons adjacent p ih =>
    cases j with
    | zero => simp [SimpleGraph.Walk.drop]
    | succ j => simp [SimpleGraph.Walk.drop, ih, Nat.succ_sub_succ_eq_sub]

/-- A shortest walk from any directly excited edit has no chords and
starts at its only directly excited vertex. -/
private theorem path_of_walk (w : ι → n → ℝ) (h : n → ℝ) {r i : ι}
    (root : dotProduct (w r) h ≠ 0) (walk : (interactionGraph w).Walk r i) :
    Nonempty (BudgetPath w h (walk.length + 1) i) := by
  classical
  let admits (l : ℕ) := ∃ j, dotProduct (w j) h ≠ 0 ∧
    ∃ p : (interactionGraph w).Walk j i, p.length = l
  have exists_walk : ∃ l, admits l := ⟨walk.length, r, root, walk, rfl⟩
  obtain ⟨s, active, p, len⟩ := Nat.find_spec exists_walk
  have shortest {s' : ι} (source : dotProduct (w s') h ≠ 0)
      (q : (interactionGraph w).Walk s' i) : p.length ≤ q.length :=
    len.trans_le (Nat.find_min' exists_walk ⟨s', source, q, rfl⟩)
  have path : p.IsPath := by
    rw [← p.bypass_eq_self_of_length_le (shortest active p.bypass)]
    exact p.bypass_isPath
  refine ⟨⟨p.length, by have := shortest root walk; omega, p.getVert, p.getVert_length,
    path.getVert_injOn, by simpa using active, ?_, ?_, ?_⟩⟩
  · intro j pos _
    by_contra exciting
    have bound := shortest exciting (p.drop j)
    rw [length_drop] at bound
    have jle : j ≤ p.length := by assumption
    omega
  · intro j hj
    exact ((interactionGraph w).symm (p.adj_getVert_succ hj)).2
  · intro b hb a gap
    by_contra overlap
    have distinct : p.getVert a ≠ p.getVert b := by
      intro equal
      have := path.getVert_injOn (by show a ≤ p.length; omega) hb equal
      omega
    have edge : (interactionGraph w).Adj (p.getVert a) (p.getVert b) := by
      exact ⟨distinct, fun hz => overlap ((dotProduct_comm _ _).trans hz)⟩
    have bound := shortest active ((p.take a).append ((p.drop b).cons edge))
    rw [SimpleGraph.Walk.length_append, length_take, SimpleGraph.Walk.length_cons, length_drop] at bound
    rw [min_eq_left (by omega)] at bound
    omega

private theorem path_in_support [DecidableEq ι] (w : ι → n → ℝ) (h : n → ℝ)
    {s : Finset ι} {r i : s} (root : dotProduct (w r) h ≠ 0)
    (reached : (interactionGraph (fun j : s => w j)).Reachable r i) {k : ℕ} (cap : s.card ≤ k) :
    Nonempty (BudgetPath w h k i) := by
  classical
  obtain ⟨q, path⟩ := reached.exists_isPath
  obtain ⟨p⟩ := path_of_walk (fun j : s => w j) h root q
  have qlen : q.length < s.card := by simpa using path.length_lt
  refine ⟨⟨p.length, by have := p.within; omega, fun j => p.vertex j, ?_, ?_,
    p.visible, p.quiet, p.adjacent, p.chordless⟩⟩
  · exact congrArg Subtype.val p.last
  · intro a ha b hb equal
    exact p.distinct ha hb (Subtype.ext equal)

private theorem path_iff_distance (w : ι → n → ℝ) (h : n → ℝ) (k : ℕ) (i : ι) :
    Nonempty (BudgetPath w h k i) ↔ ∃ r, dotProduct (w r) h ≠ 0 ∧
      (interactionGraph w).edist r i < (k : ℕ∞) := by
  constructor
  · rintro ⟨p⟩
    have initial_walk (j : ℕ) (len : j ≤ p.length) :
        ∃ walk : (interactionGraph w).Walk (p.vertex 0) (p.vertex j), walk.length = j := by
      induction j with
      | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
      | succ j ih =>
        obtain ⟨walk, size⟩ := ih (by omega)
        have adj : (interactionGraph w).Adj (p.vertex j) (p.vertex (j + 1)) := by
          refine ⟨?_, ?_⟩
          · intro equal
            have := p.distinct (by show j ≤ p.length; omega) len equal
            omega
          · exact fun hz => p.adjacent _ (by omega) ((dotProduct_comm _ _).trans hz)
        exact ⟨walk.concat adj, by rw [SimpleGraph.Walk.length_concat, size]⟩
    obtain ⟨walk, len⟩ := initial_walk p.length le_rfl
    refine ⟨p.vertex 0, p.visible, ?_⟩
    have short : (walk.length : ℕ∞) < (k : ℕ∞) := by
      rw [len]
      exact_mod_cast p.within
    simpa only [p.last] using walk.edist_le.trans_lt short
  · rintro ⟨r, root, distance⟩
    have reached := SimpleGraph.reachable_of_edist_ne_top
      (ne_of_lt (distance.trans_le le_top))
    obtain ⟨q, len⟩ := reached.exists_walk_length_eq_edist
    rw [← len] at distance
    obtain ⟨p⟩ := path_of_walk w h root q
    have cap : q.length < k := by exact_mod_cast distance
    exact ⟨{ p with within := by have := p.within; omega }⟩

/-- The exact response span consists of the edit columns less than k
Gram-graph steps from the directly excited edits. Distances across
disconnected components are infinite. -/
theorem budget_response_space_of_distance [DecidableEq ι]
    (w : ι → n → ℝ) (h : n → ℝ) (k : ℕ) :
    responseSpace w h k =
      Submodule.span ℝ {v | ∃ i r, dotProduct (w r) h ≠ 0 ∧
        (interactionGraph w).edist r i < (k : ℕ∞) ∧ v = w i} := by
  classical
  rw [budget_response_space_eq w h k]
  · congr 1
    ext v
    constructor
    · rintro ⟨i, path, rfl⟩
      obtain ⟨r, root, dist⟩ := (path_iff_distance w h k i).mp path
      exact ⟨i, r, root, dist, rfl⟩
    · rintro ⟨i, r, root, dist, rfl⟩
      exact ⟨i, (path_iff_distance w h k i).mpr ⟨r, root, dist⟩, rfl⟩
  · intro s cap
    let G := interactionGraph (fun j : s => w j)
    let reached (i : ι) := ∃ hi : i ∈ s,
      ∃ r : s, dotProduct (w r) h ≠ 0 ∧ G.Reachable r ⟨i, hi⟩
    let kept := s.filter reached
    refine ⟨kept, Finset.filter_subset _ _, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨_, member, r, root, walk⟩ := Finset.mem_filter.mp hi
      exact path_in_support w h (i := ⟨i, member⟩) root walk cap
    · intro i hi
      obtain ⟨member, omitted⟩ := Finset.mem_sdiff.mp hi
      by_contra root
      exact omitted (Finset.mem_filter.mpr
        ⟨member, member, ⟨i, member⟩, root, SimpleGraph.Reachable.refl _⟩)
    · intro i hi j hj
      obtain ⟨member, omitted⟩ := Finset.mem_sdiff.mp hi
      obtain ⟨_, memberJ, r, root, walk⟩ := Finset.mem_filter.mp hj
      by_contra overlap
      have distinct : (⟨j, memberJ⟩ : s) ≠ ⟨i, member⟩ := by
        intro eq
        have same : j = i := congrArg Subtype.val eq
        exact omitted (same ▸ hj)
      have adjacent : G.Adj ⟨j, memberJ⟩ ⟨i, member⟩ :=
        ⟨distinct, fun hz => overlap ((dotProduct_comm _ _).trans hz)⟩
      exact omitted (Finset.mem_filter.mpr ⟨member, member, r, root,
        walk.trans adjacent.reachable⟩)

/-- A scalar output detects an edit budget exactly when an input root and
an output-sensitive edit are connected by a walk of fewer than k steps. -/
theorem budget_detectable_iff [DecidableEq ι]
    (w : ι → n → ℝ) (h q : n → ℝ) (k : ℕ) :
    (∃ x ∈ responseVectors w h k, dotProduct q x ≠ 0) ↔
      ∃ i r, dotProduct (w r) h ≠ 0 ∧
        (interactionGraph w).edist r i < (k : ℕ∞) ∧ dotProduct q (w i) ≠ 0 := by
  let observe : (n → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := dotProduct q
      map_add' := dotProduct_add q
      map_smul' := fun r x => by rw [RingHom.id_apply, dotProduct_smul] }
  let columns := {v | ∃ i r, dotProduct (w r) h ≠ 0 ∧
    (interactionGraph w).edist r i < (k : ℕ∞) ∧ v = w i}
  have same : Submodule.span ℝ (responseVectors w h k) = Submodule.span ℝ columns :=
    budget_response_space_of_distance w h k
  have vanishes (vectors : Set (n → ℝ)) :
      (∀ x ∈ vectors, dotProduct q x = 0) ↔
        Submodule.span ℝ vectors ≤ LinearMap.ker observe := by
    rw [Submodule.span_le]
    rfl
  constructor
  · rintro ⟨x, member, seen⟩
    by_contra blind
    push_neg at blind
    apply seen
    apply (vanishes (responseVectors w h k)).mpr _ x member
    rw [same]
    apply (vanishes columns).mp
    rintro _ ⟨i, r, root, dist, rfl⟩
    exact blind i r root dist
  · rintro ⟨i, r, root, dist, seen⟩
    by_contra blind
    push_neg at blind
    apply seen
    apply (vanishes columns).mpr _ (w i) ⟨i, r, root, dist, rfl⟩
    rw [← same]
    exact (vanishes (responseVectors w h k)).mp blind

end SparseEdits

#print axioms SparseEdits.gram_preserves_response
#print axioms SparseEdits.gram_from_symmetric_moments
#print axioms SparseEdits.paired_moments_order
#print axioms SparseEdits.normalized_star_equiv
#print axioms SparseEdits.star_anchor_coordinates
#print axioms SparseEdits.budget_response_space_eq
#print axioms SparseEdits.budget_response_space_of_distance
#print axioms SparseEdits.budget_detectable_iff
