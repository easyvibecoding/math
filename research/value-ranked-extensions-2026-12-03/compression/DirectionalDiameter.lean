import Mathlib.Data.Finset.Sum

namespace DirectionalDiameter

open Finset

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

private theorem region_sdiff (x y : Finset α) (r t : Finset β) :
    x.disjSum r \ y.disjSum t = (x \ y).disjSum (r \ t) := by
  ext vertex
  cases vertex <;> simp

private theorem deleted_sdiff (inside dx dy : Finset α) (hy : dy ⊆ inside)
    (hdisjoint : Disjoint dx dy) :
    (inside \ dx) \ (inside \ dy) = dy := by
  ext vertex
  simp only [Finset.mem_sdiff]
  constructor
  · intro h
    by_contra notDeleted
    exact h.2 ⟨h.1.1, notDeleted⟩
  · intro h
    refine ⟨⟨hy h, ?_⟩, ?_⟩
    · intro hd
      exact (Finset.disjoint_left.mp hdisjoint) hd h
    · intro hr
      exact hr.2 h

def word (inside deletions : Finset α) (core : Finset β) (additions : Finset γ) :
    Finset (α ⊕ (β ⊕ γ)) :=
  (inside \ deletions).disjSum (core.disjSum additions)

theorem directedDistance_of_disjoint_edits
    (inside dx dy : Finset α) (rx ry : Finset β) (ax ay : Finset γ)
    (hy : dy ⊆ inside) (hd : Disjoint dx dy) (ha : Disjoint ax ay) :
    ((word inside dx rx ax) \ (word inside dy ry ay)).card =
      dy.card + (rx \ ry).card + ax.card := by
  have additions : ax \ ay = ax := by
    ext vertex
    simp only [Finset.mem_sdiff]
    exact ⟨And.left, fun h => ⟨h, fun h' => (Finset.disjoint_left.mp ha) h h'⟩⟩
  unfold word
  rw [region_sdiff, region_sdiff, deleted_sdiff inside dx dy hy hd, additions]
  simp only [Finset.card_disjSum]
  omega

theorem sameFullType_of_separated_edits
    (inside dx dy : Finset α) (rx ry : Finset β) (ax ay : Finset γ) (s : ℕ)
    (hx : dx ⊆ inside) (hy : dy ⊆ inside)
    (hd : Disjoint dx dy) (ha : Disjoint ax ay)
    (fullX : dx.card + ax.card = s) (fullY : dy.card + ay.card = s)
    (forward : ((word inside dx rx ax) \ (word inside dy ry ay)).card ≤ s)
    (backward : ((word inside dy ry ay) \ (word inside dx rx ax)).card ≤ s) :
    dx.card = dy.card ∧ rx = ry := by
  rw [directedDistance_of_disjoint_edits inside dx dy rx ry ax ay hy hd ha] at forward
  rw [directedDistance_of_disjoint_edits inside dy dx ry rx ay ax hx hd.symm ha.symm] at backward
  have he₁ : (rx \ ry).card = 0 := by omega
  have he₂ : (ry \ rx).card = 0 := by omega
  refine ⟨by omega, Subset.antisymm ?_ ?_⟩
  · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he₁)
  · exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp he₂)

#print axioms sameFullType_of_separated_edits

end DirectionalDiameter
