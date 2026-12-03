import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

namespace StrictSegmentDegree

def pappus : List (List (Fin 9)) :=
  [[0, 1, 2], [3, 4, 5], [0, 3, 7], [0, 4, 8],
   [1, 3, 6], [1, 5, 8], [2, 4, 6], [2, 5, 7]]

theorem pappusIncidences (vertex : Fin 9) :
    (pappus.filter fun edge => edge.contains vertex).length =
      if vertex.val < 6 then 3 else 2 := by
  fin_cases vertex <;> decide

theorem crossingDegreeBound (g₁ g₂ e₁ e₂ : ℕ)
    (hg₁ : g₁ ≤ 1) (hg₂ : g₂ ≤ 1) (he₁ : e₁ ≤ 2) (he₂ : e₂ ≤ 2) :
    2 * (g₁ + g₂) + e₁ + e₂ ≤ 8 := by omega

theorem auxiliaryDegreeBound (own incoming outgoing : ℕ)
    (hown : own ≤ 1) (hincoming : incoming ≤ 1) (houtgoing : outgoing ≤ 2) :
    2 * (own + incoming + outgoing) ≤ 8 := by omega

section Propagation

variable {Point Line : Type*} (on : Point → Line → Prop)

def TriplyOn (a b c : Point) : Prop :=
  ∃ line, on a line ∧ on b line ∧ on c line

theorem auxiliaryPairsPropagate
    (unique : ∀ {p q line line'}, p ≠ q →
      on p line → on q line → on p line' → on q line' → line = line')
    (a b crossing : ℕ → Point) (n : ℕ) (base : Line)
    (hbase : on (a 0) base ∧ on (b 0) base)
    (distinct : ∀ i < n, a i ≠ b i)
    (attachment : ∀ i < n, TriplyOn on (a i) (b i) (crossing i))
    (linkA : ∀ i, i + 1 < n → TriplyOn on (a i) (b i) (a (i + 1)))
    (linkB : ∀ i, i + 1 < n → TriplyOn on (a i) (b i) (b (i + 1))) :
    ∀ i < n, on (crossing i) base := by
  have pairs : ∀ i < n, on (a i) base ∧ on (b i) base := by
    intro i
    induction i with
    | zero => exact fun _ => hbase
    | succ i ih =>
      intro hi
      have hi' : i < n := by omega
      obtain ⟨ha, hb⟩ := ih hi'
      obtain ⟨lineA, hA₁, hA₂, hA₃⟩ := linkA i hi
      obtain ⟨lineB, hB₁, hB₂, hB₃⟩ := linkB i hi
      rw [unique (distinct i hi') hA₁ hA₂ ha hb] at hA₃
      rw [unique (distinct i hi') hB₁ hB₂ ha hb] at hB₃
      exact ⟨hA₃, hB₃⟩
  intro i hi
  obtain ⟨ha, hb⟩ := pairs i hi
  obtain ⟨line, h₁, h₂, h₃⟩ := attachment i hi
  rwa [unique (distinct i hi) h₁ h₂ ha hb] at h₃

end Propagation

theorem parallelBaseCoordinates (X c g₇ g₈ g₉ : ℝ) (hc : c ≠ 0) (hsc : 1 - c ≠ 0) :
    let a₁ := X
    let a₂ := a₁ + (g₇ - g₈) / (1 - c)
    let a₃ := a₂ - (g₉ - g₈) / (1 - c)
    let b₁ := a₁ + (g₈ - a₁) / c
    let b₂ := b₁ + (g₉ - g₈) / c
    let b₃ := (g₈ - (1 - c) * a₃) / c
    let meet := fun a b : ℝ => (1 - c) * a + c * b
    meet a₁ b₁ = g₈ ∧ meet a₁ b₂ = g₉ ∧
    meet a₂ b₁ = g₇ ∧ meet a₂ b₃ = g₉ ∧
    meet a₃ b₂ = g₇ ∧ meet a₃ b₃ = g₈ := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals field_simp [hc, hsc] <;> ring

#print axioms pappusIncidences
#print axioms crossingDegreeBound
#print axioms auxiliaryDegreeBound
#print axioms auxiliaryPairsPropagate
#print axioms parallelBaseCoordinates

end StrictSegmentDegree
