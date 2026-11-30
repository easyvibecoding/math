import OrthogonalEmbeddability

namespace IncidenceCompilation

open OrthogonalEmbeddability Matrix
open scoped Matrix

variable {P L : Type*}

/-- The positive incidences of a three-edge path from a point to a line. -/
def HasPath (I : P → L → Prop) (p : P) (l : L) : Prop :=
  ∃ q m, I p m ∧ I q m ∧ I q l

def Unwitnessed (I : P → L → Prop) (p : P) (l : L) : Prop :=
  ¬ I p l ∧ ¬ HasPath I p l

/-- Each unwitnessed pair is assigned to one of its two ends. -/
structure Plan (I : P → L → Prop) where
  rows : P → Prop
  columns : L → Prop
  byRow : P × L → Prop
  byColumn : P × L → Prop
  row_selected : ∀ r, byRow r → rows r.1
  column_selected : ∀ r, byColumn r → columns r.2
  partition : ∀ p l, Unwitnessed I p l ↔ byRow (p, l) ∨ byColumn (p, l)
  exclusive : ∀ r, byRow r → ¬ byColumn r

variable {I : P → L → Prop}

abbrev RowCenter (plan : Plan I) := {p : P // plan.rows p}
abbrev ColumnCenter (plan : Plan I) := {l : L // plan.columns l}
abbrev RowLeaf (plan : Plan I) := {r : P × L // plan.byRow r}
abbrev ColumnLeaf (plan : Plan I) := {r : P × L // plan.byColumn r}

abbrev Point (plan : Plan I) := P ⊕ (ColumnCenter plan ⊕ RowLeaf plan)
abbrev Line (plan : Plan I) := L ⊕ (RowCenter plan ⊕ ColumnLeaf plan)

def incidence (plan : Plan I) : Point plan → Line plan → Prop
  | .inl p, .inl l => I p l
  | .inl p, .inr (.inl r) => p = r.val
  | .inl p, .inr (.inr r) => p = r.val.1
  | .inr (.inl c), .inl l => c.val = l
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inl c), .inr (.inr r) => c.val = r.val.2
  | .inr (.inr r), .inl l => r.val.2 = l
  | .inr (.inr r), .inr (.inl c) => r.val.1 = c.val
  | .inr (.inr _), .inr (.inr _) => False

theorem compiled_path (plan : Plan I) (p : P) (l : L) (missing : ¬ I p l) :
    HasPath (incidence plan) (.inl p) (.inl l) := by
  classical
  by_cases h : HasPath I p l
  · obtain ⟨q, m, pm, qm, ql⟩ := h
    exact ⟨.inl q, .inl m, pm, qm, ql⟩
  · rcases (plan.partition p l).mp ⟨missing, h⟩ with row | col
    · refine ⟨.inr (.inr ⟨(p, l), row⟩),
        .inr (.inl ⟨p, plan.row_selected _ row⟩), ?_, ?_, ?_⟩ <;> rfl
    · refine ⟨.inr (.inl ⟨l, plan.column_selected _ col⟩),
        .inr (.inr ⟨(p, l), col⟩), ?_, ?_, ?_⟩ <;> rfl

variable {K : Type*} [Field K]

/-- A forbidden incidence with a three-edge witness remains forbidden in
any direction-injective embedding. -/
theorem path_forces_nonincidence {J : P → L → Prop} {p : P} {l : L}
    {w : P ⊕ L → VecOver K} (h : IsEmbedding (incidenceGraph J) w)
    (missing : ¬ J p l) (path : HasPath J p l) :
    w (.inl p) ⬝ᵥ w (.inr l) ≠ 0 := by
  intro accidental
  obtain ⟨q, m, pm, qm, ql⟩ := path
  have pq : p ≠ q := fun eq => missing (eq ▸ ql)
  have lm : l ≠ m := fun eq => missing (eq ▸ pm)
  exact h.distinct (.inr l) (.inr m) (by simpa using lm)
    (common_normals_parallel (h.distinct (.inl p) (.inl q) (by simpa using pq))
      accidental (h.orthogonal (.inl p) (.inr m) pm)
      (h.orthogonal (.inl q) (.inr l) ql) (h.orthogonal (.inl q) (.inr m) qm))

/-- Restrict a compiled orthogonal embedding to the original point and line
labels. These coordinates satisfy the exact incidence relation. -/
theorem embedding_restricts (plan : Plan I) {w : Point plan ⊕ Line plan → VecOver K}
    (h : IsEmbedding (incidenceGraph (incidence plan)) w) :
    IsIncidenceRealization I (fun p => w (.inl (.inl p))) (fun l => w (.inr (.inl l))) := by
  refine ⟨fun p => h.nonzero _, fun l => h.nonzero _, ?_, ?_, ?_⟩
  · intro p q pq
    exact h.distinct _ _ (by simpa using pq)
  · intro l m lm
    exact h.distinct _ _ (by simpa using lm)
  · intro p l
    constructor
    · intro dot
      by_contra missing
      exact path_forces_nonincidence h
        (show ¬ incidence plan (.inl p) (.inl l) from missing)
        (compiled_path plan p l missing) dot
    · intro edge
      exact h.orthogonal (.inl (.inl p)) (.inr (.inl l)) edge

/-- A plan adds exactly one leaf per unwitnessed pair. -/
noncomputable def leafEquiv (plan : Plan I) : RowLeaf plan ⊕ ColumnLeaf plan ≃
    {r : P × L // Unwitnessed I r.1 r.2} := by
  classical
  refine
    { toFun := fun a => match a with
        | .inl r => ⟨r.val, (plan.partition _ _).mpr (Or.inl r.property)⟩
        | .inr r => ⟨r.val, (plan.partition _ _).mpr (Or.inr r.property)⟩
      invFun := fun r => if hr : plan.byRow r.val then .inl ⟨r.val, hr⟩
        else .inr ⟨r.val, ((plan.partition _ _).mp r.property).resolve_left hr⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro (row | col)
    · simp [row.property]
    · have h : ¬ plan.byRow col.val := fun hr => plan.exclusive _ hr col.property
      simp [h]
  · intro pair
    by_cases h : plan.byRow pair.val <;> simp [h]

/-- The total vertex count is the original count, one vertex per covered
endpoint, and one per unwitnessed pair. -/
theorem vertex_count [Finite P] [Finite L] (plan : Plan I) :
    Nat.card (Point plan ⊕ Line plan) =
      Nat.card P + Nat.card L + Nat.card (RowCenter plan) + Nat.card (ColumnCenter plan) +
        Nat.card {r : P × L // Unwitnessed I r.1 r.2} := by
  have h := Nat.card_congr (leafEquiv plan)
  rw [Nat.card_sum] at h
  rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_sum]
  omega

/-- A matching of unwitnessed pairs lower bounds the number of chosen endpoints. -/
theorem matching_le_centers [Finite P] [Finite L] {M : Type*} [Finite M]
    (plan : Plan I) (point : M ↪ P) (line : M ↪ L)
    (edge : ∀ i, Unwitnessed I (point i) (line i)) :
    Nat.card M ≤ Nat.card (RowCenter plan ⊕ ColumnCenter plan) := by
  classical
  let choose (i : M) : RowCenter plan ⊕ ColumnCenter plan :=
    if h : plan.byRow (point i, line i) then
      .inl ⟨point i, plan.row_selected _ h⟩
    else
      .inr ⟨line i, plan.column_selected _ (((plan.partition _ _).mp (edge i)).resolve_left h)⟩
  apply Nat.card_le_card_of_injective choose
  intro i j same
  dsimp [choose] at same
  split at same <;> split at same
  · exact point.injective (congrArg Subtype.val (Sum.inl.inj same))
  · exact (Sum.noConfusion same)
  · exact (Sum.noConfusion same)
  · exact line.injective (congrArg Subtype.val (Sum.inr.inj same))

/-- If every omission already has a witness, no auxiliary vertex is needed. -/
theorem guard_free_iff [Fintype P] [Fintype L] [Infinite K]
    (witnessed : ∀ p l, ¬ I p l → HasPath I p l) :
    (∃ w : P ⊕ L → VecOver K, IsEmbedding (incidenceGraph I) w) ↔
      ∃ (point : P → VecOver K) (normal : L → VecOver K),
        IsIncidenceRealization I point normal := by
  constructor
  · rintro ⟨w, h⟩
    refine ⟨w ∘ Sum.inl, w ∘ Sum.inr, fun p => h.nonzero _, fun l => h.nonzero _, ?_, ?_, ?_⟩
    · intro p q pq
      exact h.distinct _ _ (by simpa using pq)
    · intro l m lm
      exact h.distinct _ _ (by simpa using lm)
    · intro p l
      constructor
      · intro dot
        by_contra missing
        exact path_forces_nonincidence h missing (witnessed p l missing) dot
      · intro edge
        exact h.orthogonal (.inl p) (.inr l) edge
  · rintro ⟨point, normal, realization⟩
    obtain ⟨w, h, _⟩ := incidence_gives_faithful_embedding realization
    exact ⟨w, h⟩

end IncidenceCompilation
