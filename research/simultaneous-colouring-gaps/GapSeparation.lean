import GapDefs
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Combinatorics.Enumerative.DoubleCounting

namespace SimultaneousGaps
open Finset

/-- Hall's condition by counting the incidences between requests and slots. -/
lemma assign_slots {E B : Type} [Finite E] [DecidableEq B] {t : ℕ}
    (ht : 0 < t) (slots : E → Finset B)
    (large : ∀ e, t ≤ (slots e).card)
    (load : ∀ (s : Finset E) (b : B), (s.filter fun e => b ∈ slots e).card ≤ t) :
    ∃ f, Function.Injective f ∧ ∀ e, f e ∈ slots e := by
  apply (all_card_le_biUnion_card_iff_existsInjective' slots).mp
  intro s
  apply Nat.le_of_mul_le_mul_right _ ht
  apply card_mul_le_card_mul (fun e b => b ∈ slots e)
  · intro e he
    apply (large e).trans
    exact card_le_card fun b hb => (mem_bipartiteAbove _).mpr
      ⟨mem_biUnion.mpr ⟨e, he, hb⟩, hb⟩
  · exact fun b _ => load s b

variable {V : Type} [Fintype V] {t : ℕ}

theorem avoid_of_degree (H : SimpleGraph V) [DecidableRel H.Adj] (ht : 0 < t)
    (hdegree : ∀ v, H.degree v ≤ t) : Avoids H t := by
  classical
  intro α L D hL hD sep
  letI : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let R (v : V) := L v \ D
  let T (v : V) := L v ∩ D
  have split (v : V) : (R v).card + (T v).card = (L v).card :=
    card_sdiff_add_card_inter _ _
  have pos (v : V) : 0 < (R v).card := by
    have h := card_le_card (show T v ⊆ D from inter_subset_right)
    have := split v
    have := hL v
    omega
  let E := {p : V × V // p.1 < p.2 ∧ H.Adj p.1 p.2 ∧ (R p.1 ∩ R p.2).Nonempty}
  let S (v : V) := (range ((R v).card - 1)).image fun i => (v,i)
  have size (v : V) : (S v).card = (R v).card - 1 := by
    simp [S, card_image_of_injective _ (show Function.Injective (fun i : ℕ => (v,i)) from
      fun _ _ h => (Prod.mk.inj h).2)]
  have fst {v : V} {b : V × ℕ} (h : b ∈ S v) : b.1 = v := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    rfl
  let slots (e : E) := S e.val.1 ∪ S e.val.2
  have large (e : E) : t ≤ (slots e).card := by
    rcases e with ⟨⟨u,v⟩,lt,adj,x,hx⟩
    change t ≤ (S u ∪ S v).card
    have dis : Disjoint (S u) (S v) :=
      disjoint_left.mpr fun _ h k => (ne_of_lt lt) ((fst h).symm.trans (fst k))
    rw [card_union_of_disjoint dis, size, size]
    have dis' : Disjoint (T u) (T v) := by
      apply disjoint_left.mpr
      intro y hu hv
      obtain ⟨h1,h2⟩ := mem_inter.mp hx
      obtain ⟨xu,xd⟩ := mem_sdiff.mp h1
      obtain ⟨yu,yd⟩ := mem_inter.mp hu
      have eq := sep u v adj x xu (mem_sdiff.mp h2).1 y yu (mem_inter.mp hv).1
      exact xd (eq.symm ▸ yd)
    have sum := card_le_card (show T u ∪ T v ⊆ D from
      union_subset inter_subset_right inter_subset_right)
    rw [card_union_of_disjoint dis'] at sum
    have su := split u
    have sv := split v
    have lu := hL u
    have lv := hL v
    omega
  have load (s : Finset E) (b : V × ℕ) :
      (s.filter fun e => b ∈ slots e).card ≤ t := by
    let other (e : E) := if b.1 = e.val.1 then e.val.2 else e.val.1
    have ends (e : E) (h : b ∈ slots e) :
        (b.1 = e.val.1 ∧ other e = e.val.2) ∨ (b.1 = e.val.2 ∧ other e = e.val.1) := by
      rcases mem_union.mp h with h|h
      · exact Or.inl ⟨fst h, if_pos (fst h)⟩
      · exact Or.inr ⟨fst h, if_neg fun hb => (ne_of_lt e.property.1) (hb.symm.trans (fst h))⟩
    apply le_trans _ (hdegree b.1)
    rw [← H.card_neighborFinset_eq_degree]
    apply card_le_card_of_injOn other
    · intro e he
      rw [H.mem_neighborFinset]
      rcases ends e (mem_filter.mp he).2 with ⟨h1,h2⟩ | ⟨h1,h2⟩
      · rw [h1,h2]; exact e.property.2.1
      · rw [h1,h2]; exact (e.property.2.1).symm
    · intro e he d hd eq
      rcases ends e (mem_filter.mp he).2 with ⟨a,c⟩ | ⟨a,c⟩ <;>
        rcases ends d (mem_filter.mp hd).2 with ⟨f,g⟩ | ⟨f,g⟩
      · exact Subtype.ext (Prod.ext (a.symm.trans f) (c.symm.trans (eq.trans g)))
      · have l := e.property.1
        rw [← a,← c,eq,f,g] at l
        exact False.elim (not_lt_of_ge d.property.1.le l)
      · have l := e.property.1
        rw [← a,← c,eq,f,g] at l
        exact False.elim (not_lt_of_ge d.property.1.le l)
      · exact Subtype.ext (Prod.ext (c.symm.trans (eq.trans g)) (a.symm.trans f))
  obtain ⟨f,inj,mem⟩ := assign_slots ht slots large load
  let col (e : E) := Classical.choose e.property.2.2
  let assigned (v : V) := univ.filter (fun e : E => f e ∈ S v)
  have ok (v : V) : ((assigned v).image col).card < (R v).card := by
    have a : (assigned v).card ≤ (S v).card :=
      card_le_card_of_injOn f (fun _ h => (mem_filter.mp h).2) inj.injOn
    rw [size] at a
    exact lt_of_le_of_lt (card_image_le.trans a) (Nat.sub_lt (pos v) (by decide))
  choose g hg using fun v => exists_mem_not_mem_of_card_lt_card (ok v)
  refine ⟨g, fun v => mem_sdiff.mp (hg v).1, ?_⟩
  have ordered (u v : V) (lt : u < v) (adj : H.Adj u v) (eq : g u = g v) : False := by
    have common : g u ∈ R u ∩ R v := mem_inter.mpr ⟨(hg u).1, eq.symm ▸ (hg v).1⟩
    let e : E := ⟨(u,v),lt,adj,g u,common⟩
    have hc : col e ∈ R u ∩ R v := Classical.choose_spec e.property.2.2
    have inL {a : α} (h : a ∈ R u ∩ R v) :=
      And.intro (mem_sdiff.mp (mem_inter.mp h).1).1 (mem_sdiff.mp (mem_inter.mp h).2).1
    have ce := sep u v adj _ (inL hc).1 (inL hc).2 _ (inL common).1 (inL common).2
    rcases mem_union.mp (mem e) with h | h
    · exact (hg u).2 (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,ce⟩)
    · exact (hg v).2 (mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,h⟩,ce.trans eq⟩)
  intro u v adj eq
  rcases lt_or_gt_of_ne adj.ne with l|l
  · exact ordered u v l adj eq
  · exact ordered v u l adj.symm eq.symm

#print axioms avoid_of_degree
end SimultaneousGaps
