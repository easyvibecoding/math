import GapSeparation
import SimultaneousGaps
import Mathlib.Combinatorics.Pigeonhole

/-! Two finite matching arguments for separated lists on hypergraphs.
Edges are indexed, so the degree counts incidences even with repeated edges.
The residual colouring argument does not require uniformity. -/

namespace HyperGap

open Finset SimultaneousGaps
open scoped Classical

variable {V E α : Type} {t s b : ℕ}

/-- Each edge has at most one colour common to all its endpoint lists. -/
def Separated (edge : E → Finset V) (L : V → Finset α) : Prop :=
  ∀ e x y, (∀ v ∈ edge e, x ∈ L v) → (∀ v ∈ edge e, y ∈ L v) → x = y

/-- No edge is monochromatic. -/
def Proper (edge : E → Finset V) (f : V → α) : Prop :=
  ∀ e x, ¬ ∀ v ∈ edge e, f v = x

/-- Remove any set D of at most t colours. Each remaining monochromatic
threat has a missing endpoint for each colour of D. Add t - |D| dummy
labels to obtain at least t available slots per threat. -/
theorem avoid_of_degree [Fintype E] (edge : E → Finset V) (L : V → Finset α) (D : Finset α)
    (ht : 0 < t) (nonempty : ∀ e, (edge e).Nonempty)
    (degree : ∀ v, (univ.filter fun e => v ∈ edge e).card ≤ t)
    (size : ∀ v, t + 1 ≤ (L v).card) (small : D.card ≤ t) (sep : Separated edge L) :
    ∃ g : V → α, (∀ v, g v ∈ L v ∧ g v ∉ D) ∧ Proper edge g := by
  let R (v : V) := L v \ D
  let Threat := {e : E // ∃ x, ∀ v ∈ edge e, x ∈ R v}
  let col (e : Threat) := Classical.choose e.property
  have shared (e : Threat) : ∀ v ∈ edge e.val, col e ∈ R v :=
    Classical.choose_spec e.property
  let dummy := range (t - D.card)
  let labels := D.disjSum dummy
  let S (v : V) := ((D \ L v).disjSum dummy).image (Prod.mk v)
  have spare (v : V) : (S v).card < (R v).card := by
    apply lt_of_le_of_lt card_image_le
    unfold R dummy
    rw [card_disjSum, card_range]
    have left := card_sdiff_add_card_inter D (L v)
    have right := card_sdiff_add_card_inter (L v) D
    rw [inter_comm] at left
    have := size v
    omega
  let slots (e : Threat) := (edge e.val).biUnion S
  have large (e : Threat) : t ≤ (slots e).card := by
    have covered : labels ⊆ (slots e).image Prod.snd := by
      intro a ha
      have useSlot (v : V) (hv : v ∈ edge e.val) (hm : a ∈ (D \ L v).disjSum dummy) :
          a ∈ (slots e).image Prod.snd :=
        mem_image.mpr ⟨(v,a),mem_biUnion.mpr ⟨v,hv,mem_image.mpr ⟨a,hm,rfl⟩⟩,rfl⟩
      cases a with
      | inl x =>
        have xd := inl_mem_disjSum.mp ha
        have miss : ∃ v ∈ edge e.val, x ∉ L v := by
          by_contra! all
          have eq := sep e.val x (col e) all
            (fun v hv => (mem_sdiff.mp (shared e v hv)).1)
          obtain ⟨v,hv⟩ := nonempty e.val
          exact (mem_sdiff.mp (shared e v hv)).2 (eq ▸ xd)
        obtain ⟨v,hv,missed⟩ := miss
        exact useSlot v hv (inl_mem_disjSum.mpr (mem_sdiff.mpr ⟨xd,missed⟩))
      | inr n =>
        obtain ⟨v,hv⟩ := nonempty e.val
        exact useSlot v hv (inr_mem_disjSum.mpr (inr_mem_disjSum.mp ha))
    have full : labels.card = t := by
      unfold labels dummy
      rw [card_disjSum, card_range]
      omega
    exact full.ge.trans ((card_le_card covered).trans card_image_le)
  have load (T : Finset Threat) (a : V × (α ⊕ ℕ)) :
      (T.filter fun e => a ∈ slots e).card ≤ t := by
    apply le_trans _ (degree a.1)
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro e he
    obtain ⟨v,hv,ha⟩ := mem_biUnion.mp (mem_filter.mp he).2
    obtain ⟨_,_,eq⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_univ _,(congrArg Prod.fst eq : v = a.1) ▸ hv⟩
  obtain ⟨f,inj,mem⟩ := assign_slots ht slots large load
  let assigned (v : V) := univ.filter (fun e : Threat => f e ∈ S v)
  have room (v : V) : ((assigned v).image col).card < (R v).card := by
    have bound : (assigned v).card ≤ (S v).card :=
      card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn
    exact (card_image_le.trans bound).trans_lt (spare v)
  choose g hg using fun v => exists_mem_not_mem_of_card_lt_card (room v)
  refine ⟨g,fun v => mem_sdiff.mp (hg v).1,?_⟩
  intro i x mono
  let e : Threat := ⟨i,x,fun v hv => mono v hv ▸ (hg v).1⟩
  have eq : col e = x := sep i _ _
    (fun v hv => (mem_sdiff.mp (shared e v hv)).1)
    (fun v hv => mono v hv ▸ (mem_sdiff.mp (hg v).1).1)
  obtain ⟨v,hv,slot⟩ := mem_biUnion.mp (mem e)
  exact (hg v).2 (mem_image.mpr
    ⟨e,mem_filter.mpr ⟨mem_univ _,slot⟩,eq.trans (mono v hv).symm⟩)

section Roots

variable [Fintype V]

/-- Each colour has b interchangeable slots. If every colour occurs in
at most s*b lists, all roots can be matched to distinct slots. -/
theorem bounded_choice (L : V → Finset α) (hs : 0 < s) (hb : 0 < b)
    (size : ∀ v, s ≤ (L v).card)
    (freq : ∀ x, (univ.filter fun v => x ∈ L v).card ≤ s*b) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧
      ∀ x, (univ.filter fun v => f v = x).card ≤ b := by
  let slots (v : V) := L v ×ˢ range b
  have large (v : V) : s * b ≤ (slots v).card := by
    unfold slots
    rw [card_product, card_range]
    exact Nat.mul_le_mul_right _ (size v)
  have load (T : Finset V) (a : α × ℕ) :
      (T.filter fun v => a ∈ slots v).card ≤ s*b :=
    (card_le_card (fun v hv => mem_filter.mpr
      ⟨mem_univ v,(mem_product.mp (mem_filter.mp hv).2).1⟩)).trans (freq a.1)
  obtain ⟨f,inj,mem⟩ := assign_slots (Nat.mul_pos hs hb) slots large load
  refine ⟨fun v => (f v).1,fun v => (mem_product.mp (mem v)).1,?_⟩
  intro x
  rw [← card_range b]
  apply card_le_card_of_injOn (fun v => (f v).2)
  · exact fun v _ => (mem_product.mp (mem v)).2
  · intro u hu v hv eq
    exact inj (Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) eq)

/-- At most one colour is used more than b times. When a colour occurs
in more than s*b lists, choosing it everywhere possible leaves at most
s*b roots. All remaining colours then obey the frequency bound. -/
theorem root_group (L : V → Finset α) (hs : 0 < s) (hb : 0 < b)
    (size : ∀ v, s ≤ (L v).card) (total : Fintype.card V ≤ 2*s*b) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧
      ∀ x y, b < (univ.filter fun v => f v = x).card →
        b < (univ.filter fun v => f v = y).card → x = y := by
  by_cases freq : ∀ x, (univ.filter fun v => x ∈ L v).card ≤ s*b
  · obtain ⟨f,hf,bound⟩ := bounded_choice L hs hb size freq
    exact ⟨f,hf,fun x _ hx _ => (not_lt_of_ge (bound x) hx).elim⟩
  push_neg at freq
  obtain ⟨z,hz⟩ := freq
  let W := {v : V // z ∉ L v}
  have small : Fintype.card W ≤ s*b := by
    unfold W
    rw [Fintype.card_subtype_compl (fun v => z ∈ L v), Fintype.card_subtype]
    rw [Nat.mul_assoc] at total
    omega
  obtain ⟨g,hg,bound⟩ := bounded_choice (fun v : W => L v.val) hs hb
    (fun v => size v.val) (fun _ => (card_le_univ _).trans small)
  let f (v : V) := if h : z ∈ L v then z else g ⟨v,h⟩
  have list (v : V) : f v ∈ L v := by
    unfold f
    split
    · assumption
    · exact hg _
  have heavy (x : α) (hx : b < (univ.filter fun v => f v = x).card) : x = z := by
    by_contra ne
    have sub : (univ.filter fun v => f v = x) ⊆
        (univ.filter fun v => g v = x).image Subtype.val := by
      intro v hv
      have eq := (mem_filter.mp hv).2
      unfold f at eq
      split at eq
      · exact (ne eq.symm).elim
      · exact mem_image.mpr ⟨⟨v,by assumption⟩,mem_filter.mpr ⟨mem_univ _,eq⟩,rfl⟩
    exact (not_lt_of_ge ((card_le_card sub).trans (card_image_le.trans (bound x)))) hx
  exact ⟨f,list,fun x y hx hy => (heavy x hx).trans (heavy y hy).symm⟩

/-- Includes the graph case b = 0, with at most one root in the group. -/
theorem root_group_all (L : V → Finset α) (hs : 0 < s)
    (size : ∀ v, s ≤ (L v).card) (total : Fintype.card V ≤ max 1 (2*s*b)) :
    ∃ f : V → α, (∀ v, f v ∈ L v) ∧
      ∀ x y, b < (univ.filter fun v => f v = x).card →
        b < (univ.filter fun v => f v = y).card → x = y := by
  by_cases h : Fintype.card V ≤ 1
  · choose f hf using fun v => card_pos.mp (hs.trans_le (size v))
    refine ⟨f,hf,?_⟩
    intro x y hx hy
    obtain ⟨u,hu⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hx)
    obtain ⟨v,hv⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hy)
    have eq : u = v := card_le_one.mp ((card_univ.trans_le h) : (univ : Finset V).card ≤ 1)
      _ (mem_univ _) _ (mem_univ _)
    subst v
    exact (mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2
  have bound : Fintype.card V ≤ 2*s*b := (le_max_iff.mp total).resolve_left h
  have hb : 0 < b := Nat.pos_of_ne_zero fun eq => by
    rw [eq, Nat.mul_zero] at bound
    exact h (bound.trans (by decide))
  exact root_group L hs hb size bound

/-- The union of exceptional colours from t groups has size at most t. -/
theorem root_groups (L : Fin t → V → Finset α) (hs : 0 < s)
    (size : ∀ i v, s ≤ (L i v).card) (total : Fintype.card V ≤ max 1 (2*s*b)) :
    ∃ (g : Fin t → V → α) (D : Finset α), (∀ i v, g i v ∈ L i v) ∧ D.card ≤ t ∧
      ∀ i x, b < (univ.filter fun v => g i v = x).card → x ∈ D := by
  choose g hg unique using fun i => root_group_all (L i) hs (size i) total
  let heavy (i : Fin t) :=
    (univ.image (g i)).filter fun x => b < (univ.filter fun v => g i v = x).card
  have small (i : Fin t) : (heavy i).card ≤ 1 := by
    apply card_le_one.mpr
    exact fun x hx y hy => unique i x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
  refine ⟨g,univ.biUnion heavy,hg,?_,?_⟩
  · calc
      (univ.biUnion heavy).card ≤ ∑ i, (heavy i).card := card_biUnion_le
      _ ≤ ∑ _ : Fin t, 1 := sum_le_sum fun i _ => small i
      _ = t := by simp
  · intro i x hx
    obtain ⟨v,hv⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hx)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
      ⟨mem_image.mpr ⟨v,mem_univ _,(mem_filter.mp hv).2⟩,hx⟩⟩

end Roots

/-- Colour all root groups and all copies at once. In addition to each
copy's internal edges, every set of at least b+1 roots in one group
together with any one copy vertex is nonmonochromatic. Only the internal
edges need a separation hypothesis. The copy index set I is arbitrary. -/
theorem separated_upper {W I : Type} [Fintype E] [Fintype W]
    (edge : E → Finset V) (roots : Fin t → W → Finset α) (copies : I → V → Finset α)
    (ht : 0 < t) (nonempty : ∀ e, (edge e).Nonempty)
    (degree : ∀ v, (univ.filter fun e => v ∈ edge e).card ≤ t)
    (rsize : ∀ i w, t + 1 ≤ (roots i w).card)
    (csize : ∀ j v, t + 1 ≤ (copies j v).card)
    (total : Fintype.card W ≤ max 1 (2*(t+1)*b))
    (sep : ∀ j, Separated edge (copies j)) :
    ∃ (g : Fin t → W → α) (f : I → V → α),
      (∀ i w, g i w ∈ roots i w) ∧ (∀ j v, f j v ∈ copies j v) ∧
      (∀ j, Proper edge (f j)) ∧
      ∀ i j v (T : Finset W), b + 1 ≤ T.card → ¬ ∀ w ∈ T, g i w = f j v := by
  obtain ⟨g,D,hg,small,heavy⟩ := root_groups roots (Nat.succ_pos t) rsize total
  choose f hf ok using fun j =>
    avoid_of_degree edge (copies j) D ht nonempty degree (csize j) small (sep j)
  refine ⟨g,f,hg,fun j v => (hf j v).1,ok,?_⟩
  intro i j v T many mono
  exact (hf j v).2 (heavy i _ (many.trans (card_le_card
    (fun w hw => mem_filter.mpr ⟨mem_univ _,mono w hw⟩))))

/-- For arbitrary lists, the same root argument leaves k+1 choices
per copy vertex. The base hypothesis is ordinary list choosability. -/
theorem ordinary_upper {W I : Type} [Fintype W] {k : ℕ}
    (edge : E → Finset V) (roots : Fin t → W → Finset α) (copies : I → V → Finset α)
    (rsize : ∀ i w, t + k + 1 ≤ (roots i w).card)
    (csize : ∀ j v, t + k + 1 ≤ (copies j v).card)
    (total : Fintype.card W ≤ max 1 (2*(t+k+1)*b))
    (base : ∀ L : V → Finset α, (∀ v, k + 1 ≤ (L v).card) →
      ∃ f, (∀ v, f v ∈ L v) ∧ Proper edge f) :
    ∃ (g : Fin t → W → α) (f : I → V → α),
      (∀ i w, g i w ∈ roots i w) ∧ (∀ j v, f j v ∈ copies j v) ∧
      (∀ j, Proper edge (f j)) ∧
      ∀ i j v (T : Finset W), b + 1 ≤ T.card → ¬ ∀ w ∈ T, g i w = f j v := by
  obtain ⟨g,D,hg,small,heavy⟩ := root_groups roots (Nat.succ_pos _) rsize total
  have left (j : I) (v : V) : k + 1 ≤ (copies j v \ D).card := by
    have := csize j v
    exact le_trans (by omega) (le_card_sdiff D (copies j v))
  choose f hf ok using fun j => base (fun v => copies j v \ D) (left j)
  refine ⟨g,f,hg,fun j v => (mem_sdiff.mp (hf j v)).1,ok,?_⟩
  intro i j v T many mono
  exact (mem_sdiff.mp (hf j v)).2 (heavy i _ (many.trans (card_le_card
    (fun w hw => mem_filter.mpr ⟨mem_univ _,mono w hw⟩))))

/-- Avoid monochromatic edges in their respective prescribed colours. -/
def Adapted (edge : E → Finset V) (label : E → α) (f : V → α) : Prop :=
  ∀ e, ¬ ∀ v ∈ edge e, f v = label e

/-- A failed adaptable k-list instance amplifies to t+k colours. Roots
in group i use the same tagged palette. The copy indexed by z has the
old lists plus the t tagged colours (i,z i). The cross-edge labels are
constant on all edges from group i to that copy. -/
theorem adaptable_lower {W : Type} [Fintype W] {k : ℕ}
    (edge : E → Finset V) (L : V → Finset α) (label : E → α)
    (size : ∀ v, k ≤ (L v).card)
    (bad : ¬ ∃ f, (∀ v, f v ∈ L v) ∧ Adapted edge label f)
    (many : (t+k)*b < Fintype.card W) :
    (∀ i : Fin t, (rootList α (t+k) i).card = t+k) ∧
    (∀ (z : Fin t → Fin (t+k)) v, t+k ≤ ((L v).disjSum (pattern z)).card) ∧
    ¬ ∃ (g : Fin t → W → α ⊕ Fin t × Fin (t+k))
        (f : (Fin t → Fin (t+k)) → V → α ⊕ Fin t × Fin (t+k)),
      (∀ i w, g i w ∈ rootList α (t+k) i) ∧
      (∀ z v, f z v ∈ (L v).disjSum (pattern z)) ∧
      (∀ z, Adapted edge (fun e => Sum.inl (label e)) (f z)) ∧
      ∀ i z v (T : Finset W), T.card = b+1 →
        ¬ ((∀ w ∈ T, g i w = Sum.inr (i,z i)) ∧ f z v = Sum.inr (i,z i)) := by
  refine ⟨fun i => rootList_card i,?_,?_⟩
  · intro z v
    rw [card_disjSum,pattern_card,Nat.add_comm t]
    exact Nat.add_le_add_right (size v) t
  rintro ⟨g,f,hg,hf,internal,cross⟩
  have heavy (i : Fin t) : ∃ y ∈ rootList α (t+k) i,
      b < (univ.filter fun w => g i w = y).card :=
    exists_lt_card_fiber_of_mul_lt_card_of_maps_to (fun w _ => hg i w) (by simpa using many)
  choose y hy freq using heavy
  obtain ⟨z,hz⟩ := capture (z := id) Function.surjective_id y hy
  have old (v : V) : ∃ x ∈ L v, Sum.inl x = f z v := by
    rcases mem_disjSum.mp (hf z v) with h | ⟨p,hp,eq⟩
    · exact h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨T,sub,card⟩ := exists_subset_card_eq (show b + 1 ≤ _ from freq i)
    exact (cross i z v T card
      ⟨fun w hw => (mem_filter.mp (sub hw)).2.trans (hz i),eq.symm⟩).elim
  choose a ha ea using old
  apply bad
  refine ⟨a,ha,?_⟩
  intro e mono
  exact internal z e fun v hv => (ea v).symm.trans (congrArg Sum.inl (mono v hv))

/-- The group size used for the lower bound works in both upper bounds,
including b = 0. Take s = t+1 or s = t+k+1. -/
theorem root_size {k : ℕ} (hk : k ≤ t) (hs : t + 1 ≤ s) :
    (t+k)*b + 1 ≤ max 1 (2*s*b) := by
  by_cases hb : b = 0
  · simp [hb]
  apply le_max_of_le_right
  have bound := Nat.mul_le_mul_right b (show t + k + 1 ≤ 2*s by omega)
  rw [Nat.add_mul, Nat.one_mul] at bound
  omega

end HyperGap
