import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

namespace K8Conflict

structure Conflict where
  i : Fin 8
  j : Fin 8
  a : Fin 3
  b : Fin 3
  deriving DecidableEq

def table : List Conflict := [
  ⟨0,1,0,0⟩, ⟨0,2,0,0⟩, ⟨0,3,1,0⟩, ⟨0,4,0,0⟩, ⟨0,5,2,0⟩, ⟨0,6,1,0⟩, ⟨0,7,1,0⟩,
  ⟨1,2,1,1⟩, ⟨1,3,0,1⟩, ⟨1,4,2,2⟩, ⟨1,5,0,1⟩, ⟨1,6,0,1⟩, ⟨1,7,1,1⟩,
  ⟨2,3,2,0⟩, ⟨2,4,1,1⟩, ⟨2,5,0,1⟩, ⟨2,6,2,0⟩, ⟨2,7,2,0⟩,
  ⟨3,4,1,0⟩, ⟨3,5,0,2⟩, ⟨3,6,2,2⟩, ⟨3,7,1,2⟩,
  ⟨4,5,0,1⟩, ⟨4,6,0,1⟩, ⟨4,7,1,1⟩,
  ⟨5,6,2,0⟩, ⟨5,7,2,0⟩,
  ⟨6,7,1,2⟩]

def edgeIndex (e : Conflict) : Fin 8 × Fin 8 := (e.i, e.j)

theorem one_conflict_per_edge :
    table.map edgeIndex = ((List.finRange 8).flatMap fun i =>
      ((List.finRange 8).filter (fun j => i < j)).map fun j => (i,j)) := by decide

def words : Nat → List (List (Fin 3))
  | 0 => [[]]
  | n + 1 => (List.finRange 3).flatMap (fun c => (words n).map (c :: ·))

theorem complete_words (w : List (Fin 3)) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons c cs ih =>
    change c :: cs ∈ (List.finRange 3).flatMap (fun x => (words cs.length).map (x :: ·))
    exact List.mem_flatMap.mpr ⟨c, by simp, List.mem_map.mpr ⟨cs, ih, rfl⟩⟩

def hits (w : List (Fin 3)) (e : Conflict) : Bool :=
  (w[e.i.val]? == some e.a) && (w[e.j.val]? == some e.b)

def blocked (w : List (Fin 3)) : Bool := table.any (hits w)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exhaustive_check : (words 8).all blocked = true := by decide +kernel

theorem every_coloring_conflicts (c : Fin 8 → Fin 3) :
    ∃ e ∈ table, c e.i = e.a ∧ c e.j = e.b := by
  have mem := complete_words (List.ofFn c)
  rw [List.length_ofFn] at mem
  have isBlocked := List.all_eq_true.mp exhaustive_check (List.ofFn c) mem
  obtain ⟨e, he, hit⟩ := List.any_eq_true.mp isBlocked
  exact ⟨e, he, by simpa only [hits, Bool.and_eq_true, beq_iff_eq, List.getElem?_ofFn,
    (dif_pos e.i.isLt), (dif_pos e.j.isLt), Option.some.injEq] using hit⟩

def globalNames : Fin 8 → Fin 3 → Fin 6 :=
  ![![0,1,2], ![0,3,4], ![0,3,1], ![1,0,5],
    ![0,3,4], ![2,0,1], ![1,0,5], ![1,3,0]]

theorem names_injective : ∀ v : Fin 8, Function.Injective (globalNames v) := by
  decide

theorem conflicts_same_names (e : Conflict) (he : e ∈ table) :
    globalNames e.i e.a = globalNames e.j e.b := by
  have h : table.all (fun d => globalNames d.i d.a == globalNames d.j d.b) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp h e he)

theorem every_list_choice_conflicts (names : Fin 8 → Fin 6)
    (selects : ∀ v, ∃ a, globalNames v a = names v) :
    ∃ e ∈ table, names e.i = globalNames e.i e.a ∧ names e.j = globalNames e.i e.a := by
  choose colors hc using selects
  obtain ⟨e, he, hi, hj⟩ := every_coloring_conflicts colors
  exact ⟨e, he, by rw [← hc e.i, hi], by rw [← hc e.j, hj, conflicts_same_names e he]⟩

end K8Conflict

#print axioms K8Conflict.one_conflict_per_edge
#print axioms K8Conflict.every_coloring_conflicts
#print axioms K8Conflict.names_injective
#print axioms K8Conflict.every_list_choice_conflicts
