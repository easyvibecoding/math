import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace K4nConflict
open Finset
abbrev Word := Fin 4 → Fin 3
abbrev Row := Word × Word

def Blocks (r : Row) (x : Word) : Prop :=
  ∀ c : Fin 3, ∃ i : Fin 4, x i = r.1 i ∧ c = r.2 i

def Colourable (n : ℕ) : Prop :=
  ∀ r : Fin n → Row, ∃ x : Word, ∃ y : Fin n → Fin 3,
    ∀ j i, ¬ (x i = (r j).1 i ∧ y j = (r j).2 i)

def line (a : Word) (i : Fin 4) : Finset Word :=
  univ.image (fun c : Fin 3 => Function.update a i c)

lemma line_size (a : Word) (i : Fin 4) : (line a i).card ≤ 3 :=
  card_image_le.trans (by simp)

lemma center (a : Word) (i : Fin 4) : a ∈ line a i := by
  exact mem_image.mpr ⟨a i, mem_univ _, by simp⟩

-- If we can avoid one index while witnessing every colour,
-- the remaining three indices must all match.
lemma on_line (r : Row) (x : Word) (i : Fin 4)
    (h : ∀ c : Fin 3, ∃ k, k ≠ i ∧ x k = r.1 k ∧ c = r.2 k) :
    x ∈ line r.1 i := by
  refine mem_image.mpr ⟨x i, mem_univ _, ?_⟩
  funext l
  by_cases hl : l = i
  · subst l; exact Function.update_self _ _ _
  rw [Function.update_of_ne hl]
  apply Classical.byContradiction
  intro bad
  let s := ((univ : Finset (Fin 4)).erase i).erase l
  have hs : s.card = 2 := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hl, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
    decide
  have sub : univ ⊆ s.image r.2 := by
    intro c _
    obtain ⟨k, hk, he, hc⟩ := h c
    have hkl : k ≠ l := by
      intro e
      subst k
      exact bad he.symm
    exact mem_image.mpr ⟨k, mem_erase.mpr ⟨hkl, mem_erase.mpr ⟨hk, mem_univ _⟩⟩, hc.symm⟩
  have h3 : 3 ≤ s.card := (card_le_card sub).trans card_image_le
  omega

lemma two_lines (r : Row) (x : Word) (h : Blocks r x)
    (i j : Fin 4) (ne : i ≠ j) (eq : r.2 i = r.2 j) :
    x ∈ line r.1 i ∪ line r.1 j := by
  by_cases hi : x i = r.1 i
  · apply mem_union_right
    apply on_line r x j
    intro c
    obtain ⟨k,hk,hc⟩ := h c
    by_cases e : k = j
    · exact ⟨i, ne, hi, hc.trans (by rw [e, eq])⟩
    exact ⟨k,e,hk,hc⟩
  · apply mem_union_left
    apply on_line r x i
    intro c
    obtain ⟨k,hk,hc⟩ := h c
    exact ⟨k, by intro e; subst k; contradiction, hk, hc⟩

open scoped Classical
noncomputable def blocked (r : Row) := univ.filter (Blocks r)

lemma five (r : Row) : (blocked r).card ≤ 5 := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt r.2 (by decide)
  have sub : blocked r ⊆ line r.1 i ∪ line r.1 j :=
    fun x hx => two_lines r x (mem_filter.mp hx).2 i j ne eq
  apply (card_le_card sub).trans
  have hi := line_size r.1 i
  have hj := line_size r.1 j
  have hp := card_pos.mpr (show (line r.1 i ∩ line r.1 j).Nonempty from
    ⟨r.1, mem_inter.mpr ⟨center _ _, center _ _⟩⟩)
  have ht := card_union_add_card_inter (line r.1 i) (line r.1 j)
  omega

theorem small (n : ℕ) (hn : n ≤ 16) : Colourable n := by
  classical
  intro r
  let s := univ.biUnion (fun j => blocked (r j))
  have bound : s.card < Fintype.card Word := by
    calc
      s.card ≤ ∑ j, (blocked (r j)).card := card_biUnion_le
      _ ≤ ∑ _j : Fin n, 5 := sum_le_sum fun j _ => five (r j)
      _ < Fintype.card Word := by simp [Word, Fintype.card_fun]; omega
  obtain ⟨x,hx⟩ : ∃ x, x ∉ s := by
    by_contra! hall
    exact (card_lt_iff_ne_univ s).mp bound (eq_univ_of_forall hall)
  have good (j : Fin n) : ¬ Blocks (r j) x := by
    intro h
    exact hx (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
  unfold Blocks at good
  push_neg at good
  choose y hy using good
  exact ⟨x,y,fun j i h => hy j i h.1 h.2⟩

def rows : Fin 17 → Row := ![
  (![1,0,0,0], ![0,1,0,2]),
  (![0,1,0,0], ![0,0,1,2]),
  (![0,1,1,0], ![0,1,2,0]),
  (![2,2,1,0], ![0,1,2,0]),
  (![0,1,2,0], ![1,0,2,0]),
  (![2,2,2,0], ![0,0,1,2]),
  (![2,1,0,1], ![0,1,0,2]),
  (![0,0,1,1], ![1,2,0,0]),
  (![1,0,1,1], ![1,0,0,2]),
  (![2,0,1,1], ![1,2,0,0]),
  (![0,2,2,1], ![0,1,0,2]),
  (![0,2,0,2], ![1,0,0,2]),
  (![1,2,0,2], ![1,0,2,0]),
  (![2,2,0,2], ![1,0,2,0]),
  (![1,1,1,2], ![0,0,1,2]),
  (![2,0,2,2], ![0,0,1,2]),
  (![1,1,2,2], ![1,0,2,0])]

set_option maxHeartbeats 8000000 in
theorem cover (x : Word) : ∃ j, Blocks (rows j) x := by
  have finite : ∀ a b c d : Fin 3, ∃ j : Fin 17, ∀ v : Fin 3, ∃ i : Fin 4,
      ![a,b,c,d] i = (rows j).1 i ∧ v = (rows j).2 i := by decide +kernel
  have e : ![x 0,x 1,x 2,x 3] = x := by
    funext i
    exact (show ∀ k : Fin 4, ![x 0,x 1,x 2,x 3] k = x k from by
      simp [Fin.forall_fin_succ]) i
  rw [← e]
  exact finite _ _ _ _

theorem threshold (n : ℕ) : Colourable n ↔ n ≤ 16 := by
  refine ⟨fun h => ?_, small n⟩
  by_contra hn
  let r : Fin n → Row := fun j => if hj : j.val < 17 then rows ⟨j.val,hj⟩ else rows 0
  obtain ⟨x,y,ok⟩ := h r
  obtain ⟨j,hj⟩ := cover x
  let k : Fin n := ⟨j.val, by omega⟩
  have e : r k = rows j := by simp [r,k,j.isLt]
  obtain ⟨i,hi⟩ := hj (y k)
  exact ok k i (by rw [e]; exact hi)

#print axioms threshold
end K4nConflict
