import SudokuGirth.Geometry

/-! The free graph obtained by subdivision. Pinned edges are not free edges. -/

namespace SudokuGirth

open SimpleGraph

namespace Subdivision

variable {O W : Type*}

abbrev Vertex (O W : Type*) (n : Nat) := O ⊕ (W × Fin (n - 1))

def internal {n : Nat} : Vertex O W n → Prop
  | .inl _ => False
  | .inr _ => True

def position (first last : W → O) (n : Nat) (w : W) (i : Nat) : Vertex O W n :=
  if hi : 0 < i ∧ i < n then .inr (w, ⟨i - 1, by omega⟩)
  else if i = 0 then .inl (first w) else .inl (last w)

variable (first last : W → O) (n : Nat)

@[simp] theorem internal_position (w : W) (i : Nat) :
    internal (position first last n w i) ↔ 0 < i ∧ i < n := by
  by_cases hi : 0 < i ∧ i < n
  · simp [position, internal, hi]
  · by_cases iz : i = 0 <;> simp [position, internal, hi, iz]

theorem position_identifies_internal {w v : W} {i j : Nat} (hi : 0 < i ∧ i < n)
    (same : position first last n v j = position first last n w i) :
    v = w ∧ j = i := by
  have hj : 0 < j ∧ j < n := (internal_position first last n v j).mp
    (same.symm ▸ (internal_position first last n w i).mpr hi)
  have iBound : i - 1 < n - 1 := by omega
  have jBound : j - 1 < n - 1 := by omega
  have eq := Sum.inr.inj (by simpa [position, hi, hj] using same :
    Sum.inr (v, (⟨j-1, jBound⟩ : Fin (n-1))) = (Sum.inr (w, ⟨i-1, iBound⟩) : Vertex O W n))
  refine ⟨congrArg Prod.fst eq, ?_⟩
  have eqIndex := congrArg (fun p : W × Fin (n-1) => p.2.val) eq
  dsimp at eqIndex
  omega

theorem position_injective (w : W) (hn : 0 < n) (distinct : first w ≠ last w) :
    Set.InjOn (position first last n w) {i | i ≤ n} := by
  intro i hi j hj same
  change i ≤ n at hi
  change j ≤ n at hj
  by_cases inner : 0 < i ∧ i < n
  · exact ((position_identifies_internal first last n inner same.symm).2).symm
  by_cases inner' : 0 < j ∧ j < n
  · exact (position_identifies_internal first last n inner' same).2
  have atEnd : i = 0 ∨ i = n := by omega
  have atEnd' : j = 0 ∨ j = n := by omega
  rcases atEnd with rfl | rfl <;> rcases atEnd' with rfl | rfl
  · rfl
  · have h := Nat.ne_of_gt hn
    simp [position, h, distinct] at same
  · have h := Nat.ne_of_gt hn
    simp [position, h, distinct.symm] at same
  · rfl

def oldAdj (old : SimpleGraph O) : Vertex O W n → Vertex O W n → Prop
  | .inl a, .inl b => old.Adj a b
  | _, _ => False

def onSegment (u v : Vertex O W n) : Prop := ∃ w i, i < n ∧
  ((position first last n w i = u ∧ position first last n w (i+1) = v) ∨
    (position first last n w i = v ∧ position first last n w (i+1) = u))

def freeGraph (old : SimpleGraph O) : SimpleGraph (Vertex O W n) where
  Adj u v := u ≠ v ∧ (oldAdj n old u v ∨ onSegment first last n u v)
  symm := by
    intro u v
    rintro ⟨ne, h | ⟨w,i,hi,ends⟩⟩
    · refine ⟨ne.symm, Or.inl ?_⟩
      cases u <;> cases v <;> simp [oldAdj] at h ⊢
      exact old.symm h
    · exact ⟨ne.symm, Or.inr ⟨w,i,hi,ends.symm⟩⟩
  loopless := fun _ h => h.1 rfl

theorem old_old_adj {old : SimpleGraph O} {a b : O} (hn : 2 ≤ n)
    (adj : (freeGraph first last n old).Adj (.inl a) (.inl b)) : old.Adj a b := by
  rcases adj.2 with h | ⟨w,i,hi,h | h⟩
  · exact h
  all_goals
    have hfirst : ¬ internal (position first last n w i) := by rw [h.1]; exact not_false
    have hsecond : ¬ internal (position first last n w (i+1)) := by rw [h.2]; exact not_false
    rw [internal_position] at hfirst hsecond
    omega

theorem adjacent_inside {old : SimpleGraph O} {w : W} {i : Nat} (positive : 0 < i) (before : i < n)
    (v : Vertex O W n) (adj : (freeGraph first last n old).Adj (position first last n w i) v) :
    v = position first last n w (i-1) ∨ v = position first last n w (i+1) := by
  have hi : 0 < i ∧ i < n := ⟨positive,before⟩
  rcases adj.2 with prev | ⟨t,j,_,ends | ends⟩
  · simp [position, hi, oldAdj] at prev
  · obtain ⟨rfl,rfl⟩ := position_identifies_internal first last n hi ends.1
    exact Or.inr ends.2.symm
  · obtain ⟨rfl,eq⟩ := position_identifies_internal first last n hi ends.2
    exact Or.inl (by simpa [show j = i-1 by omega] using ends.1.symm)

theorem free_subdivision_girth [DecidableEq O] [DecidableEq W] (old : SimpleGraph O)
    (matchOld : ∀ v, AtMostOneNeighbor old v) (different : ∀ w, first w ≠ last w) (hn : 2 ≤ n) :
    LongCycles (freeGraph first last n old) n := by
  apply stretch_girth _ internal n
  · intro v a b hv ha hb va vb
    cases v with
    | inr i => exact (hv trivial).elim
    | inl v =>
      cases a with
      | inr i => exact (ha trivial).elim
      | inl a =>
        cases b with
        | inr i => exact (hb trivial).elim
        | inl b =>
          exact congrArg Sum.inl (matchOld v (old_old_adj first last n hn va) (old_old_adj first last n hn vb))
  · intro v hv
    cases v with
    | inl v => exact hv.elim
    | inr p =>
      rcases p with ⟨w,i⟩
      have bound := i.isLt
      have hi : 0 < i.val + 1 ∧ i.val + 1 < n := by omega
      refine ⟨position first last n w,n,i.val + 1,le_rfl,hi.1,hi.2,?_,?_,?_⟩
      · simp [position, hi]
      · exact position_injective first last n w (by omega) (different w)
      · exact fun j p q y hy => adjacent_inside first last n p q y hy

end Subdivision

end SudokuGirth
