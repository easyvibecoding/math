import Mathlib.Combinatorics.SimpleGraph.Connectivity.WalkCounting
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

/-! List formulations on simple graphs. The two directed values of `b` are the
forbidden pair on an unoriented edge. Equal values give adaptable colouring.
For single conflicts, reindex the colours of each list locally. Values outside
a list impose no constraint and can always be replaced in a nonempty list. -/

namespace SimultaneousGaps

variable {V : Type} {t : ℕ}

def Good (adapt : Bool) (H : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ (α : Type) (L : V → Finset α) (b : V → V → α),
    (∀ v, q ≤ (L v).card) →
    (adapt = true → ∀ u v, H.Adj u v → b u v = b v u) →
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧
      ∀ u v, H.Adj u v → ¬ (f u = b u v ∧ f v = b v u)

def Separated {α : Type} (H : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∀ u v, H.Adj u v → ∀ x ∈ L u, x ∈ L v → ∀ y ∈ L u, y ∈ L v → x = y

def Sep (H : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ (α : Type) (L : V → Finset α), (∀ v, q ≤ (L v).card) → Separated H L →
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ u v, H.Adj u v → f u ≠ f v

/-- Residual list problem after the roots have used the colours in D. -/
def Avoids (H : SimpleGraph V) (t : ℕ) : Prop :=
  ∀ (α : Type) (L : V → Finset α) (D : Finset α),
    (∀ v, t + 1 ≤ (L v).card) → D.card ≤ t → Separated H L →
    ∃ f : V → α, (∀ v, f v ∈ L v ∧ f v ∉ D) ∧ ∀ u v, H.Adj u v → f u ≠ f v

/-- Join F with the disjoint union of I copies of H. -/
def lifted (F : SimpleGraph (Fin t)) (H : SimpleGraph V) (I : Type) :
    SimpleGraph (Fin t ⊕ I × V) where
  Adj
    | .inl r, .inl s => F.Adj r s
    | .inr p, .inr q => p.1 = q.1 ∧ H.Adj p.2 q.2
    | _, _ => True
  symm := by
    rintro (r | p) (s | q) h
    · exact F.symm h
    · trivial
    · trivial
    · exact ⟨h.1.symm, H.symm h.2⟩
  loopless := by
    rintro (r | p) h
    · exact F.loopless r h
    · exact H.loopless _ h.2

end SimultaneousGaps
