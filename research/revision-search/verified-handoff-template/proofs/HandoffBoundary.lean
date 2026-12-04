import Lean

namespace SegmentedHandoffs

structure Evidence where
  revision : Nat
  paused : Bool
  approved : Bool
  issued : Bool

/-- An absent row represents insufficient evidence for proposing the mock action. -/
def propose : Option Evidence → Option Nat
  | none => none
  | some row =>
    if row.paused = false ∧ row.approved = true ∧ row.issued = false
    then some row.revision else none

theorem proposed_requires_evidence (row : Evidence) (rev : Nat)
    (result : propose (some row) = some rev) :
    row.paused = false ∧ row.approved = true ∧ row.issued = false ∧ row.revision = rev := by
  change (if row.paused = false ∧ row.approved = true ∧ row.issued = false
    then some row.revision else none) = some rev at result
  by_cases authorized : row.paused = false ∧ row.approved = true ∧ row.issued = false
  · rw [if_pos authorized] at result
    exact ⟨authorized.1, authorized.2.1, authorized.2.2, Option.some.inj result⟩
  · simp [authorized] at result

/-- A bounded copy either has the same row as the complete copy or has erased it. -/
def Refines {α : Type} (bounded complete : Option α) : Prop :=
  ∀ value, bounded = some value → complete = some value

theorem erasure_cannot_enable (bounded complete : Option Evidence) (rev : Nat)
    (reliable : Refines bounded complete) (result : propose bounded = some rev) :
    propose complete = some rev := by
  cases bounded with
  | none => simp [propose] at result
  | some value => rw [reliable value rfl]; exact result

/-- A complete checkpoint supplies a row. A local incremental event updates
    an existing row and cannot fill an erased one. -/
inductive Change (α : Type) where
  | checkpoint (row : Option α)
  | incremental (update : α → α)

def applyChange {α : Type} (row : Option α) : Change α → Option α
  | .checkpoint fresh => fresh
  | .incremental update => row.map update

theorem applyPreservesRefinement {α : Type} (bounded complete : Option α)
    (h : Refines bounded complete) (change : Change α) :
    Refines (applyChange bounded change) (applyChange complete change) := by
  cases change with
  | checkpoint row => intro value found; exact found
  | incremental update =>
    cases bounded with
    | none => simp [applyChange, Refines]
    | some value => rw [h value rfl]; intro observed found; exact found

def applyBatch {α : Type} (row : Option α) (events : List (Change α)) : Option α :=
  events.foldl applyChange row

theorem applyBatch_append {α : Type} (base : Option α) (first second : List (Change α)) :
    applyBatch base (first ++ second) = applyBatch (applyBatch base first) second := by
  simp [applyBatch, List.foldl_append]

theorem batchPreservesRefinement {α : Type} (events : List (Change α)) (bounded complete : Option α)
    (h : Refines bounded complete) : Refines (applyBatch bounded events) (applyBatch complete events) := by
  induction events generalizing bounded complete with
  | nil => exact h
  | cons event tail ih =>
    exact ih _ _ (applyPreservesRefinement bounded complete h event)

def applySegments {α : Type} (pack : Option α → Option α) (row : Option α)
    (groups : List (List (Change α))) : Option α :=
  groups.foldl (fun state group => pack (applyBatch state group)) row

theorem replay_refines_full_history {α : Type} (pack : Option α → Option α)
    (safePack : ∀ r, Refines (pack r) r) (groups : List (List (Change α)))
    (bounded complete : Option α) (h : Refines bounded complete) :
    Refines (applySegments pack bounded groups) (applyBatch complete groups.flatten) := by
  induction groups generalizing bounded complete with
  | nil => exact h
  | cons first tail ih =>
    change Refines (applySegments pack (pack (applyBatch bounded first)) tail)
      (applyBatch complete (first ++ tail.flatten))
    rw [applyBatch_append]
    apply ih
    intro value retained
    exact batchPreservesRefinement first bounded complete h value (safePack _ value retained)

def selectRows {Name α : Type} (keep : Name → Bool) (rows : Name → Option α) :
    Name → Option α := fun key => if keep key then rows key else none

theorem retained_scope_unchanged {Name : Type} (keep : Name → Bool)
    (rows : Name → Option Evidence) (key : Name) (kept : keep key = true) :
    propose (selectRows keep rows key) = propose (rows key) := by
  simp [selectRows, kept]

theorem dropping_a_scope_refines {Name α : Type} (keep : Name → Bool)
    (rows : Name → Option α) (key : Name) :
    Refines (selectRows keep rows key) (rows key) := by
  cases h : keep key <;> simp [selectRows, h, Refines]

#print axioms proposed_requires_evidence
#print axioms erasure_cannot_enable
#print axioms applyBatch_append
#print axioms batchPreservesRefinement
#print axioms replay_refines_full_history
#print axioms retained_scope_unchanged
#print axioms dropping_a_scope_refines

end SegmentedHandoffs
