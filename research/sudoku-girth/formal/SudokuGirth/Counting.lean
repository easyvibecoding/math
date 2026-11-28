import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

namespace SudokuGirth

open scoped BigOperators

theorem occurrences_exactly_two {n : Nat} (occ : Fin n → Nat)
    (minimum : ∀ i, 2 ≤ occ i) (total : ∑ i, occ i = 2 * n) (i : Fin n) : occ i = 2 := by
  apply le_antisymm ?_ (minimum i)
  by_contra! hi
  have hs : (∑ j : Fin n, 2) < ∑ j, occ j :=
    Finset.sum_lt_sum (fun j _ => minimum j) ⟨i, Finset.mem_univ _, hi⟩
  simp [total, Nat.mul_comm] at hs

variable {V : Type*} (G : SimpleGraph V)

def ProperBinary (x : V → Bool) : Prop := ∀ ⦃u v⦄, G.Adj u v → x u ≠ x v

def toggle (a c : Bool) : Bool := if c then !a else a
def diff (a b : Bool) : Bool := a != b

theorem same_flip_preserves : ∀ a b c : Bool, a ≠ b → toggle a c ≠ toggle b c := by decide
theorem edge_diff : ∀ a b c d : Bool, a ≠ b → c ≠ d → diff a c = diff b d := by decide
theorem toggle_diff : ∀ a b : Bool, toggle a (diff a b) = b := by decide
theorem diff_toggle : ∀ a b : Bool, diff a (toggle a b) = b := by decide

theorem component_diff_constant {a b : V → Bool} (ha : ProperBinary G a) (hb : ProperBinary G b)
    {u v : V} (h : G.Reachable u v) : diff (a u) (b u) = diff (a v) (b v) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons e _ ih => exact (edge_diff _ _ _ _ (ha e) (hb e)).trans ih

def componentChoices {a b : V → Bool} (ha : ProperBinary G a) (hb : ProperBinary G b) :
    G.ConnectedComponent → Bool :=
  SimpleGraph.ConnectedComponent.lift (fun v => diff (a v) (b v))
    (fun _ _ p _ => component_diff_constant G ha hb ⟨p⟩)

def binaryColoringsEquiv {a : V → Bool} (ha : ProperBinary G a) :
    {x : V → Bool // ProperBinary G x} ≃ (G.ConnectedComponent → Bool) where
  toFun x := componentChoices G ha x.property
  invFun b := ⟨fun v => toggle (a v) (b (G.connectedComponentMk v)), by
    intro u v adj
    change toggle (a u) (b (G.connectedComponentMk u)) ≠ toggle (a v) (b (G.connectedComponentMk v))
    rw [SimpleGraph.ConnectedComponent.sound adj.reachable]
    exact same_flip_preserves _ _ _ (ha adj)⟩
  left_inv x := Subtype.ext (funext fun v => toggle_diff (a v) (x.val v))
  right_inv b := by
    funext q
    induction q using SimpleGraph.ConnectedComponent.ind with
    | h v => exact diff_toggle (a v) (b (G.connectedComponentMk v))

theorem binary_count [Finite V] {a : V → Bool} (ha : ProperBinary G a) :
    Nat.card {x : V → Bool // ProperBinary G x} = 2 ^ Nat.card G.ConnectedComponent := by
  classical
  letI : Finite G.ConnectedComponent := Finite.of_surjective G.connectedComponentMk
    Quot.mk_surjective
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_congr (binaryColoringsEquiv G ha), Nat.card_eq_fintype_card,
    Fintype.card_fun, Nat.card_eq_fintype_card]
  rfl

theorem binary_count_infeasible (ha : ¬ ∃ a, ProperBinary G a) :
    Nat.card {x : V → Bool // ProperBinary G x} = 0 := by
  letI : IsEmpty {x : V → Bool // ProperBinary G x} := ⟨fun x => ha ⟨x.val, x.property⟩⟩
  exact Nat.card_of_isEmpty

/- Branch domains form disjoint fibers. This equivalence does not require any
   branch to have a solution. -/
def branchEquiv {X Y : Type*} (good : X → Prop) (branch : X → Y) :
    {x : X // good x} ≃ Σ y : Y, {x : X // good x ∧ branch x = y} where
  toFun x := ⟨branch x.val, ⟨x.val, x.property, rfl⟩⟩
  invFun x := ⟨x.2.val, x.2.property.1⟩
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨y, z, hz, rfl⟩
    rfl

end SudokuGirth
