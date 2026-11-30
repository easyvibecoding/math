import IncidenceCompilation

namespace SharedIncidenceGeometry

open OrthogonalEmbeddability Matrix
open scoped Matrix

variable {K : Type*} [Field K]

private theorem cross_ne_swap {u v : VecOver K} (hne : u ×₃ v ≠ 0) :
    v ×₃ u ≠ 0 := by
  rw [← cross_anticomm]
  exact neg_ne_zero.mpr hne

@[local simp] private theorem vec3_at_two {R : Type*} (x y z : R) :
    (![x, y, z] : Fin 3 → R) 2 = z := rfl

private theorem exists_nonparallel {p : VecOver K} (nonzero : p ≠ 0) :
    ∃ q : VecOver K, q ×₃ p ≠ 0 := by
  by_contra! all
  have a := congrFun (all ![0, 1, 0]) 2
  have b := congrFun (all ![1, 0, 0]) 2
  have c := congrFun (all ![1, 0, 0]) 1
  simp [cross_apply, cons_val] at a b c
  apply nonzero
  funext i
  fin_cases i <;> assumption

/-- Choose a line through a point, avoiding prescribed other points and
coincidence with prescribed lines. -/
theorem exists_line_avoiding [Infinite K] {B L : Type*} [Fintype B] [Fintype L]
    {p : VecOver K} (point_ne : p ≠ 0) (bad : B → VecOver K) (lines : L → VecOver K)
    (bad_ne : ∀ b, bad b ×₃ p ≠ 0) (lines_ne : ∀ l, lines l ≠ 0) :
    ∃ m : VecOver K, m ≠ 0 ∧ p ⬝ᵥ m = 0 ∧
      (∀ b, bad b ⬝ᵥ m ≠ 0) ∧ (∀ l, m ×₃ lines l ≠ 0) := by
  obtain ⟨q, q_ne⟩ := exists_nonparallel point_ne
  let tests : Unit ⊕ (B ⊕ L) → VecOver K
    | .inl _ => q ×₃ p
    | .inr (.inl b) => bad b ×₃ p
    | .inr (.inr l) => lines l
  have tests_ne : ∀ i, tests i ≠ 0 := by
    rintro (_ | (b | l))
    · exact q_ne
    · exact bad_ne b
    · exact lines_ne l
  obtain ⟨v, avoids⟩ := exists_vector_nonorthogonal tests tests_ne
  let m := p ×₃ v
  have q_avoids : q ⬝ᵥ m ≠ 0 := by
    change q ⬝ᵥ (p ×₃ v) ≠ 0
    rw [← triple_product_permutation v q p]
    exact avoids (.inl ())
  have hm : m ≠ 0 := fun z => q_avoids (by rw [z, dotProduct_zero])
  refine ⟨m, hm, dot_self_cross p v, ?_, ?_⟩
  · intro b
    change bad b ⬝ᵥ (p ×₃ v) ≠ 0
    rw [← triple_product_permutation v (bad b) p]
    exact avoids (.inr (.inl b))
  · intro l parallel
    obtain ⟨s, same⟩ := (cross_zero_iff_multiple hm).mp parallel
    exact avoids (.inr (.inr l)) (by
      change v ⬝ᵥ lines l = 0
      rw [same, dotProduct_smul]
      simp [m])

variable {P L : Type*}

abbrev SelectedLine (select : L → Prop) := {l : L // select l}

/-- Add a line through the anchor, and attach its intersection with each selected old line. -/
def rowIncidence (I : P → L → Prop) (a : P) (select : L → Prop) :
    P ⊕ SelectedLine select → L ⊕ Unit → Prop
  | .inl p, .inl l => I p l
  | .inl p, .inr _ => p = a
  | .inr r, .inl l => r.val = l
  | .inr _, .inr _ => True

theorem extend_row [Fintype P] [Fintype L] [Infinite K]
    {I : P → L → Prop} {point : P → VecOver K} {normal : L → VecOver K}
    (realization : IsIncidenceRealization I point normal) (a : P) (select : L → Prop)
    (missing : ∀ l, select l → ¬ I a l) :
    ∃ m : VecOver K, IsIncidenceRealization (rowIncidence I a select)
      (Sum.elim point fun l => m ×₃ normal l.val) (Sum.elim normal fun _ => m) := by
  classical
  let Intersections := {r : L × L // select r.1 ∧ r.1 ≠ r.2}
  let Bad := {p : P // p ≠ a} ⊕ Intersections
  let bad : Bad → VecOver K
    | .inl p => point p.val
    | .inr r => normal r.val.1 ×₃ normal r.val.2
  have missing_dot (l : L) (h : select l) : point a ⬝ᵥ normal l ≠ 0 :=
    fun hz => missing l h ((realization.exact_incidence a l).mp hz)
  have bad_ne (i : Bad) : bad i ×₃ point a ≠ 0 := by
    rcases i with p | r
    · exact realization.point_distinct p.val a p.property
    · let l := r.val.1
      let k := r.val.2
      have nk : normal l ×₃ normal k ≠ 0 := realization.normal_distinct l k r.property.2
      intro parallel
      obtain ⟨s, same⟩ := (cross_zero_iff_multiple nk).mp parallel
      exact missing_dot l r.property.1 (by
        rw [same, smul_dotProduct, dotProduct_comm (normal l ×₃ normal k), dot_self_cross]
        simp)
  letI : Fintype Bad := Fintype.ofFinite _
  obtain ⟨m, hm, ma, avoids, line_distinct⟩ :=
    exists_line_avoiding (realization.point_nonzero a) bad normal bad_ne realization.normal_nonzero
  let newPoint (l : SelectedLine select) := m ×₃ normal l.val
  have new_ne (l : SelectedLine select) : newPoint l ≠ 0 := line_distinct l.val
  have old_on_new (p : P) : point p ⬝ᵥ m = 0 ↔ p = a := by
    constructor
    · intro on
      by_contra different
      exact avoids (.inl ⟨p, different⟩) on
    · rintro rfl
      exact ma
  have new_off_old (l : SelectedLine select) (k : L) (lk : l.val ≠ k) :
      newPoint l ⬝ᵥ normal k ≠ 0 := by
    change (m ×₃ normal l.val) ⬝ᵥ normal k ≠ 0
    rw [dotProduct_comm (m ×₃ normal l.val),
      triple_product_permutation (normal k) m (normal l.val), dotProduct_comm m]
    exact avoids (.inr ⟨(l.val, k), l.property, lk⟩)
  have new_old_distinct (l : SelectedLine select) (p : P) : newPoint l ×₃ point p ≠ 0 := by
    intro parallel
    obtain ⟨s, same⟩ := (cross_zero_iff_multiple (new_ne l)).mp parallel
    have pm : point p ⬝ᵥ m = 0 := by
      simp [same, newPoint, smul_dotProduct, dotProduct_comm (m ×₃ normal l.val) m]
    have pl : point p ⬝ᵥ normal l.val = 0 := by
      simp [same, newPoint, smul_dotProduct, dotProduct_comm (m ×₃ normal l.val) (normal l.val)]
    exact missing_dot l.val l.property ((old_on_new p).mp pm ▸ pl)
  have new_distinct (l k : SelectedLine select) (lk : l ≠ k) : newPoint l ×₃ newPoint k ≠ 0 := by
    intro parallel
    obtain ⟨s, same⟩ := (cross_zero_iff_multiple (new_ne l)).mp parallel
    exact new_off_old k l.val (fun eq => lk (Subtype.ext eq.symm)) (by
      simp [same, newPoint, smul_dotProduct, dotProduct_comm (m ×₃ normal l.val) (normal l.val)])
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (p | l)
    · exact realization.point_nonzero p
    · exact new_ne l
  · rintro (l | i)
    · exact realization.normal_nonzero l
    · exact hm
  · rintro (p | l) (q | k) different
    · exact realization.point_distinct p q (fun equal => different (congrArg Sum.inl equal))
    · exact cross_ne_swap (new_old_distinct k p)
    · exact new_old_distinct l q
    · exact new_distinct l k (fun equal => different (congrArg Sum.inr equal))
  · rintro (l | u) (k | v) different
    · exact realization.normal_distinct l k (fun equal => different (congrArg Sum.inl equal))
    · exact cross_ne_swap (line_distinct l)
    · exact line_distinct k
    · exact (different (congrArg Sum.inr (Subsingleton.elim u v))).elim
  · rintro (p | l) (k | i)
    · exact realization.exact_incidence p k
    · exact old_on_new p
    · by_cases equal : l.val = k
      · refine iff_of_true ?_ equal
        change (m ×₃ normal l.val) ⬝ᵥ normal k = 0
        rw [← equal, dotProduct_comm, dot_cross_self]
      · exact iff_of_false (new_off_old l k equal) equal
    · refine iff_true_intro ?_
      change (m ×₃ normal l.val) ⬝ᵥ m = 0
      rw [dotProduct_comm, dot_self_cross]

/-- The column statement is the row construction applied to the dual incidence. -/
theorem extend_column [Fintype P] [Fintype L] [Infinite K]
    {I : P → L → Prop} {point : P → VecOver K} {normal : L → VecOver K}
    (realization : IsIncidenceRealization I point normal) (l : L) (select : P → Prop)
    (missing : ∀ p, select p → ¬ I p l) :
    ∃ q : VecOver K,
      IsIncidenceRealization (fun m p => rowIncidence (fun k j => I j k) l select p m)
        (Sum.elim point (fun _ => q)) (Sum.elim normal (fun p => q ×₃ point p.val)) := by
  have dual : IsIncidenceRealization (fun l p => I p l) normal point :=
    ⟨realization.normal_nonzero, realization.point_nonzero,
      realization.normal_distinct, realization.point_distinct, by
        intro l p
        simpa [dotProduct_comm] using realization.exact_incidence p l⟩
  obtain ⟨q, hq⟩ := extend_row dual l select missing
  exact ⟨q, hq.normal_nonzero, hq.point_nonzero, hq.normal_distinct, hq.point_distinct, by
    intro p l
    simpa [dotProduct_comm] using hq.exact_incidence l p⟩

universe u

/-- A finite incidence table that can be extended and relabelled. -/
structure Table where
  Point : Type u
  Line : Type u
  [pointFinite : Fintype Point]
  [lineFinite : Fintype Line]
  incident : Point → Line → Prop

attribute [instance] Table.pointFinite Table.lineFinite

def Table.Realizable (T : Table.{u}) (K : Type*) [Field K] : Prop :=
  ∃ (point : T.Point → VecOver K) (normal : T.Line → VecOver K),
    IsIncidenceRealization T.incident point normal

noncomputable def Table.addRow (T : Table.{u}) (p : T.Point) (select : T.Line → Prop) :
    Table.{u} where
  Point := T.Point ⊕ SelectedLine select
  Line := T.Line ⊕ Unit
  pointFinite := Fintype.ofFinite _
  incident := rowIncidence T.incident p select

noncomputable def Table.addColumn (T : Table.{u}) (l : T.Line) (select : T.Point → Prop) :
    Table.{u} where
  Point := T.Point ⊕ Unit
  Line := T.Line ⊕ SelectedLine select
  lineFinite := Fintype.ofFinite _
  incident := fun p m => rowIncidence (fun k j => T.incident j k) l select m p

inductive Step : Table.{u} → Table.{u} → Prop
  | row (T : Table.{u}) (p : T.Point) (select : T.Line → Prop)
      (missing : ∀ l, select l → ¬ T.incident p l) : Step T (T.addRow p select)
  | column (T : Table.{u}) (l : T.Line) (select : T.Point → Prop)
      (missing : ∀ p, select p → ¬ T.incident p l) : Step T (T.addColumn l select)
  | relabel (T U : Table.{u}) (p : U.Point ≃ T.Point) (l : U.Line ≃ T.Line)
      (same : ∀ i j, U.incident i j ↔ T.incident (p i) (l j)) : Step T U

theorem Step.preserves_realizability [Infinite K] {T U : Table.{u}}
    (step : Step T U) (h : T.Realizable K) : U.Realizable K := by
  obtain ⟨point, normal, exactIncidence⟩ := h
  cases step with
  | row p select missing =>
    obtain ⟨m, hm⟩ := extend_row exactIncidence p select missing
    exact ⟨_, _, hm⟩
  | column l select missing =>
    obtain ⟨q, hq⟩ := extend_column exactIncidence l select missing
    exact ⟨_, _, hq⟩
  | relabel U p l same =>
    exact ⟨point ∘ p, normal ∘ l, fun i => exactIncidence.point_nonzero (p i),
      fun j => exactIncidence.normal_nonzero (l j),
      fun i j hij => exactIncidence.point_distinct (p i) (p j) (fun eq => hij (p.injective eq)),
      fun i j hij => exactIncidence.normal_distinct (l i) (l j) (fun eq => hij (l.injective eq)),
      fun i j => (exactIncidence.exact_incidence (p i) (l j)).trans (same i j).symm⟩

/-- Realizability persists through any finite schedule of shared groups. -/
theorem schedule_preserves_realizability [Infinite K] {T U : Table.{u}}
    (schedule : Relation.ReflTransGen Step T U) (h : T.Realizable K) : U.Realizable K := by
  induction schedule with
  | refl => exact h
  | tail _ step ih => exact step.preserves_realizability ih

noncomputable def Table.compile (T : Table.{u}) (plan : IncidenceCompilation.Plan T.incident) :
    Table.{u} where
  Point := IncidenceCompilation.Point plan
  Line := IncidenceCompilation.Line plan
  pointFinite := Fintype.ofFinite _
  lineFinite := Fintype.ofFinite _
  incident := IncidenceCompilation.incidence plan

/-- Given an explicit schedule for the plan, its graph detects exact realizability. -/
theorem scheduled_embedding_iff [Infinite K] (T : Table.{u})
    (plan : IncidenceCompilation.Plan T.incident)
    (schedule : Relation.ReflTransGen Step T (T.compile plan)) :
    (∃ w : (T.compile plan).Point ⊕ (T.compile plan).Line → VecOver K,
      IsEmbedding (incidenceGraph (T.compile plan).incident) w) ↔ T.Realizable K := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨_, _, IncidenceCompilation.embedding_restricts plan h⟩
  · intro h
    obtain ⟨point, normal, realized⟩ := schedule_preserves_realizability schedule h
    obtain ⟨w, embedding, _⟩ := incidence_gives_faithful_embedding realized
    exact ⟨w, embedding⟩

end SharedIncidenceGeometry
