import BoundedOrthogonality

namespace SparseEditHardness

open BoundedOrthogonality SparseEditReduction

/-- Restricted real feasibility as in Abrahamsen, Adamaszek and Miltzow,
Definition 5. The ground set and the clause list are given explicitly. -/
inductive Clause (N : Type*)
  | one : N → Clause N
  | add : N → N → N → Clause N
  | inverse : N → N → Clause N
  deriving DecidableEq

def Clause.satisfied {N : Type*} (x : N → ℝ) : Clause N → Prop
  | .one a => x a = 1
  | .add a b c => x a + x b = x c
  | .inverse a b => x a * x b = 1

def Feasible {n m : ℕ} (clauses : Fin m → Clause (Fin n)) : Prop :=
  ∃ x : Fin n → ℝ, (∀ i, 1 / 2 ≤ x i ∧ x i ≤ 2) ∧ ∀ j, (clauses j).satisfied x

abbrev NumberIndex (n : ℕ) := Fin 2 ⊕ (Fin n × Fin 5)
abbrev AtomIndex (n m : ℕ) := Fin 2 ⊕ ((Fin n × Fin 4) ⊕ Fin m)

private abbrev half {n : ℕ} : NumberIndex n := .inl 0
private abbrev two {n : ℕ} : NumberIndex n := .inl 1
private abbrev variableSlot {n : ℕ} (i : Fin n) (k : Fin 5) : NumberIndex n := .inr (i, k)

private def boundAtom {n : ℕ} (i : Fin n) (k : Fin 4) : Atom (NumberIndex n) :=
  ![⟨.mul, some (variableSlot i 1), some (variableSlot i 1), some (variableSlot i 2)⟩,
    ⟨.add, some half, some (variableSlot i 2), some (variableSlot i 0)⟩,
    ⟨.mul, some (variableSlot i 3), some (variableSlot i 3), some (variableSlot i 4)⟩,
    ⟨.add, some (variableSlot i 0), some (variableSlot i 4), some two⟩] k

def atoms {n m : ℕ} (clauses : Fin m → Clause (Fin n)) : AtomIndex n m → Atom (NumberIndex n)
  | .inl k => ![⟨.add, some half, some half, none⟩, ⟨.add, none, none, some two⟩] k
  | .inr (.inl (i,k)) => boundAtom i k
  | .inr (.inr j) =>
    match clauses j with
    | .one a => ⟨.one, some (variableSlot a 0), none, none⟩
    | .add a b c => ⟨.add, some (variableSlot a 0), some (variableSlot b 0), some (variableSlot c 0)⟩
    | .inverse a b => ⟨.mul, some (variableSlot a 0), some (variableSlot b 0), none⟩

theorem atoms_sound {n m : ℕ} {clauses : Fin m → Clause (Fin n)} {x : NumberIndex n → ℝ}
    (h : ∀ a, Satisfies x (atoms clauses a)) : Feasible clauses := by
  have hh : x half + x half = 1 := h (.inl 0)
  have ht : 1 + 1 = x two := h (.inl 1)
  let val (i : Fin n) := x (variableSlot i 0)
  refine ⟨val, ?_, ?_⟩
  · intro i
    have lo_sq : x (variableSlot i 1) * x (variableSlot i 1) = x (variableSlot i 2) := h (.inr (.inl (i,0)))
    have lo_add : x half + x (variableSlot i 2) = val i := h (.inr (.inl (i,1)))
    have hi_sq : x (variableSlot i 3) * x (variableSlot i 3) = x (variableSlot i 4) := h (.inr (.inl (i,2)))
    have hi_add : val i + x (variableSlot i 4) = x two := h (.inr (.inl (i,3)))
    constructor <;> nlinarith [sq_nonneg (x (variableSlot i 1)), sq_nonneg (x (variableSlot i 3))]
  · intro j
    have z := h (.inr (.inr j))
    cases he : clauses j <;> simpa [atoms, Satisfies, he, ProjectiveArithmetic.Holds, Clause.satisfied, val, scalar] using z

theorem atoms_complete {n m : ℕ} {clauses : Fin m → Clause (Fin n)} (h : Feasible clauses) :
    ∃ x : NumberIndex n → ℝ, (∀ i, |x i| ≤ 2) ∧ ∀ a, Satisfies x (atoms clauses a) := by
  obtain ⟨v, bound, sat⟩ := h
  let lo i := Real.sqrt (v i - 1/2)
  let hi i := Real.sqrt (2 - v i)
  let x : NumberIndex n → ℝ
    | .inl k => ![1/2,2] k
    | .inr (i,k) => ![v i, lo i, v i - 1/2, hi i, 2 - v i] k
  have lo_nonneg (i) : 0 ≤ v i - 1/2 := sub_nonneg.mpr (bound i).1
  have hi_nonneg (i) : 0 ≤ 2 - v i := sub_nonneg.mpr (bound i).2
  have lo_sq (i) : (lo i)^2 = v i - 1/2 := Real.sq_sqrt (lo_nonneg i)
  have hi_sq (i) : (hi i)^2 = 2 - v i := Real.sq_sqrt (hi_nonneg i)
  refine ⟨x, ?_, ?_⟩
  · rintro (k | ⟨i,k⟩)
    · fin_cases k <;> norm_num [x, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    · have h0 := (bound i).1
      have h1 := (bound i).2
      fin_cases k
      · change |v i| ≤ 2
        rw [abs_of_nonneg (by linarith)]
        exact h1
      · change |lo i| ≤ 2
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [lo_sq i]
      · change |v i - 1/2| ≤ 2
        rw [abs_of_nonneg (lo_nonneg i)]
        linarith
      · change |hi i| ≤ 2
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        nlinarith [hi_sq i]
      · change |2 - v i| ≤ 2
        rw [abs_of_nonneg (hi_nonneg i)]
        linarith
  · rintro (k | (⟨i,k⟩ | j))
    · fin_cases k <;> norm_num [Satisfies, atoms, ProjectiveArithmetic.Holds, scalar, x]
    · fin_cases k
      · change lo i * lo i = v i - 1/2
        simpa [pow_two] using lo_sq i
      · change 1 / 2 + (v i - 1/2) = v i
        ring
      · change hi i * hi i = 2 - v i
        simpa [pow_two] using hi_sq i
      · change v i + (2 - v i) = 2
        ring
    · have s := sat j
      cases he : clauses j <;>
        simpa [atoms, Satisfies, he, ProjectiveArithmetic.Holds, Clause.satisfied, scalar, x] using s

def orthogonalityGraph {n m : ℕ} (clauses : Fin m → Clause (Fin n)) :=
  BoundedOrthogonality.graph (atoms clauses)

theorem etrInv_iff_orthogonality {n m : ℕ} (clauses : Fin m → Clause (Fin n)) :
    Feasible clauses ↔ HasOrthogonalVectors (orthogonalityGraph clauses) :=
  ⟨fun h => let ⟨_, b, s⟩ := atoms_complete h; BoundedOrthogonality.complete _ s b,
    fun h => let ⟨_, s⟩ := BoundedOrthogonality.sound _ h; atoms_sound s⟩

def OrderFourStarDecision {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ d ≤ 4, HasRealization starEdits starPort (starAllows G) (Fin d)

theorem orderFourStarDecision_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    OrderFourStarDecision G ↔ HasOrthogonalVectors G := fourth_order_star_iff G

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 2500000 in
/-- The compiled graph is passed directly to the collocated grounded star. -/
theorem etrInv_iff_fourth_order_star {n m : ℕ} (clauses : Fin m → Clause (Fin n)) :
    Feasible clauses ↔ OrderFourStarDecision (orthogonalityGraph clauses) :=
  (etrInv_iff_orthogonality clauses).trans (orderFourStarDecision_iff (orthogonalityGraph clauses)).symm

private theorem number_count (n : ℕ) : Fintype.card (NumberIndex n) = 2 + n * 5 := by
  simp [NumberIndex, Fintype.card_prod]

private theorem atom_count (n m : ℕ) : Fintype.card (AtomIndex n m) = 2 + (n * 4 + m) := by
  simp [AtomIndex, Fintype.card_prod]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
theorem compiled_size {n m : ℕ} (clauses : Fin m → Clause (Fin n)) :
    Fintype.card (Vertex (NumberIndex n) (AtomIndex n m)) = 741 + 633*n + 7*m ∧
    (edgeList (atoms clauses)).length ≤ 1243 + 1070*n + 15*m ∧
    Fintype.card (StarIndex (Vertex (NumberIndex n) (AtomIndex n m))) = 745 + 633*n + 7*m := by
  obtain ⟨a,b⟩ := BoundedOrthogonality.size (atoms clauses)
  rw [number_count, atom_count] at a b
  have graphCount := a.trans (show _ = 741 + 633*n + 7*m by ring)
  refine ⟨graphCount, b.trans_eq (by ring), ?_⟩
  calc
    _ = Fintype.card (Vertex (NumberIndex n) (AtomIndex n m)) + 4 :=
      (star_instance_size (orthogonalityGraph clauses)).1
    _ = _ := by rw [graphCount]; ring

/-- Six anchor pairs followed by the compiled edges between ordinary leaves. -/
def allowedPairList {V : Type*} (es : List (V × V)) :
    List (StarIndex V × StarIndex V) :=
  [(.inl 0,.inl 1), (.inl 0,.inl 2), (.inl 0,.inl 3),
    (.inl 1,.inl 2), (.inl 1,.inl 3), (.inl 2,.inl 3)] ++
    es.map (fun (u,v) => (.inr u,.inr v))

theorem pairList_correct {V : Type*} (es : List (V × V)) :
    BoundedOrthogonality.ofEdgeList (allowedPairList es) =
      pairGraph (BoundedOrthogonality.ofEdgeList es) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · fin_cases i <;> fin_cases j <;>
      simp [allowedPairList, pairGraph, BoundedOrthogonality.ofEdgeList, List.mem_map]
  · simp [allowedPairList, pairGraph, BoundedOrthogonality.ofEdgeList, List.mem_map]
  · simp [allowedPairList, pairGraph, BoundedOrthogonality.ofEdgeList, List.mem_map]
  · simp [allowedPairList, pairGraph, BoundedOrthogonality.ofEdgeList, List.mem_map]

theorem pairList_length {V : Type*} (es : List (V × V)) :
    (allowedPairList es).length = es.length + 6 := by
  simpa only [allowedPairList, List.length_append, List.length_map] using Nat.add_comm 6 es.length

theorem compiled_pair_bound {n m : ℕ} (clauses : Fin m → Clause (Fin n)) :
    (allowedPairList (edgeList (atoms clauses))).length ≤ 1249 + 1070*n + 15*m := by
  have h := (compiled_size clauses).2.1
  rw [pairList_length]
  omega


end SparseEditHardness

#print axioms SparseEditHardness.etrInv_iff_fourth_order_star
#print axioms SparseEditHardness.compiled_size
