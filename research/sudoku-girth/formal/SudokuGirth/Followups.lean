import Mathlib.Tactic

namespace SudokuGirth.Followups

def incidenceExcess (sizes : List Nat) : Nat :=
  (sizes.map fun size => size - 2).sum

def longOccurrences (sizes : List Nat) : Nat :=
  (sizes.filter fun size => decide (3 ≤ size)).sum

theorem incidence_tally (sizes : List Nat) (noSingleton : ∀ size ∈ sizes, 2 ≤ size) :
    sizes.sum = 2 * sizes.length + incidenceExcess sizes := by
  induction sizes with
  | nil => simp [incidenceExcess]
  | cons size rest ih =>
    have hsize : 2 ≤ size := noSingleton size (by simp)
    have hrest := ih (fun value member => noSingleton value (by simp [member]))
    simp [incidenceExcess] at hrest ⊢
    omega

theorem long_occurrence_bound (sizes : List Nat) (noSingleton : ∀ size ∈ sizes, 2 ≤ size) :
    longOccurrences sizes ≤ 3 * incidenceExcess sizes := by
  induction sizes with
  | nil => simp [longOccurrences, incidenceExcess]
  | cons size rest ih =>
    have hsize : 2 ≤ size := noSingleton size (by simp)
    have hrest := ih (fun value member => noSingleton value (by simp [member]))
    unfold longOccurrences incidenceExcess at hrest ⊢
    by_cases large : 3 ≤ size <;> simp [large] <;> omega

theorem sudoku_occurrence_budget (sizes : List Nat) (cells placements : Nat)
    (noSingleton : ∀ size ∈ sizes, 2 ≤ size)
    (groups : sizes.length = 4 * cells) (incidences : sizes.sum = 4 * placements) :
    longOccurrences sizes ≤ 12 * (placements - 2 * cells) := by
  have tally := incidence_tally sizes noSingleton
  have bound := long_occurrence_bound sizes noSingleton
  omega

def firstPort (active : Bool) : Fin 3 := if active then 2 else 0
def secondPort (active : Bool) : Fin 3 := if active then 2 else 1

def Endpoint (first second : Bool) (color : Fin 3) : Prop :=
  firstPort first ≠ secondPort second ∧ firstPort first ≠ color ∧ secondPort second ≠ color

instance (first second : Bool) (color : Fin 3) : Decidable (Endpoint first second color) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem matching_constraint (leftFirst leftSecond rightFirst rightSecond : Bool) :
    (∃ color, Endpoint leftFirst leftSecond color ∧ Endpoint rightFirst rightSecond color) ↔
    leftFirst = rightFirst ∧ leftSecond = rightSecond ∧
      ¬ (leftFirst = true ∧ leftSecond = true) := by
  cases leftFirst <;> cases leftSecond <;> cases rightFirst <;> cases rightSecond <;> decide

theorem matching_color_unique (first second : Bool) (color other : Fin 3) :
    Endpoint first second color → Endpoint first second other → color = other := by
  cases first <;> cases second <;> fin_cases color <;> fin_cases other <;> decide

end SudokuGirth.Followups
