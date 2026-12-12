import GapDefs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two complete bipartite bases for the simultaneous gap construction. -/

namespace SimultaneousGaps

open Finset
open scoped Classical

/-- The right side indexes all choices on the left side. -/
abbrev firstBase (p : ℕ) := completeBipartiteGraph (Fin p) (Fin p → Fin p)

/-- The balanced base used for the single-conflict lower bound. -/
abbrev secondBase (d : ℕ) := completeBipartiteGraph (Fin d) (Fin d)

private theorem bipartite_maxDegree {A B : Type} [Fintype A] [Fintype B] {k : ℕ}
    (ha : Fintype.card A ≤ k) (hb : Fintype.card B ≤ k) :
    (completeBipartiteGraph A B).maxDegree ≤ k := by
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  rintro (i | j) <;> rw [← SimpleGraph.card_neighborFinset_eq_degree]
  · have sub : (completeBipartiteGraph A B).neighborFinset (.inl i) ⊆
        univ.image (Sum.inr : B → A ⊕ B) := by
      rintro (x | y) h
      · simp at h
      · exact mem_image.mpr ⟨y, mem_univ y, rfl⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simpa using hb))
  · have sub : (completeBipartiteGraph A B).neighborFinset (.inr j) ⊆
        univ.image (Sum.inl : A → A ⊕ B) := by
      rintro (x | y) h
      · exact mem_image.mpr ⟨x, mem_univ x, rfl⟩
      · simp at h
    exact (card_le_card sub).trans (card_image_le.trans (by simpa using ha))

theorem firstBase_maxDegree {p : ℕ} (hp : 0 < p) : (firstBase p).maxDegree ≤ p ^ p :=
  bipartite_maxDegree (by simpa using Nat.le_self_pow hp.ne' p) (by simp [Fintype.card_fun])

theorem secondBase_maxDegree (d : ℕ) : (secondBase d).maxDegree ≤ d :=
  bipartite_maxDegree (by simp) (by simp)

/-- Greedy extension from the left side. Each right vertex discards at most p colours. -/
theorem firstBase_good (p : ℕ) : Good false (firstBase p) (p + 1) := by
  intro α L b hL _
  have left (i : Fin p) : ∃ x, x ∈ L (.inl i) :=
    card_pos.mp (Nat.lt_of_lt_of_le (Nat.succ_pos p) (hL _))
  have right (j : Fin p → Fin p) : ∃ y ∈ L (.inr j), ∀ i, y ≠ b (.inr j) (.inl i) := by
    have small : (univ.image (fun i => b (.inr j) (.inl i))).card ≤ p :=
      card_image_le.trans (by simp)
    obtain ⟨y, hy, h⟩ := exists_mem_not_mem_of_card_lt_card (small.trans_lt (hL (.inr j)))
    exact ⟨y, hy, fun i e => h (mem_image.mpr ⟨i, mem_univ _, e.symm⟩)⟩
  choose f hf using left
  choose g hg havoid using right
  refine ⟨Sum.elim f g, ?_, ?_⟩
  · rintro (i | j)
    · exact hf i
    · exact hg j
  · rintro (i | j) (u | v) h
    · simp [firstBase] at h
    · exact fun e => havoid v i e.2
    · exact fun e => havoid j u e.1
    · simp [firstBase] at h

/-- Give left vertex i its own p colours. Word w sees precisely (i,w i) over all i. -/
theorem firstBase_bad {p : ℕ} (hp : 0 < p) : ¬ Good true (firstBase p) p := by
  intro h
  let L : Fin p ⊕ (Fin p → Fin p) → Finset (Fin p × Fin p) :=
    Sum.elim (fun i => univ.image (fun c => (i, c))) (fun w => univ.image (fun i => (i, w i)))
  let z : Fin p := ⟨0, hp⟩
  let b : Fin p ⊕ (Fin p → Fin p) → Fin p ⊕ (Fin p → Fin p) → Fin p × Fin p
    | .inl i, .inr w | .inr w, .inl i => (i, w i)
    | _, _ => (z, z)
  have size (v) : p ≤ (L v).card := by
    rcases v with i | w
    · change p ≤ (univ.image (fun c : Fin p => (i, c))).card
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      simp
    · change p ≤ (univ.image (fun i => (i, w i))).card
      rw [card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      simp
  obtain ⟨f, hf, hc⟩ := h _ L b size (by rintro _ (i | w) (j | y) _ <;> rfl)
  let w : Fin p → Fin p := fun i => (f (.inl i)).2
  obtain ⟨i, _, hi⟩ := mem_image.mp
    (show f (.inr w) ∈ univ.image (fun k => (k, w k)) from hf (.inr w))
  obtain ⟨c, _, he⟩ := mem_image.mp
    (show f (.inl i) ∈ univ.image (fun k => (i, k)) from hf (.inl i))
  apply hc (.inl i) (.inr w) (by simp [firstBase])
  refine ⟨?_, hi.symm⟩
  change f (.inl i) = (i, (f (.inl i)).2)
  rw [← he]

/-- Restrict both shores of a complete bipartite graph, extending the list
problem by copying each vertex to any extra vertices on the same shore. -/
private theorem good_bipartite_restrict {A B C D : Type} [Nonempty A] [Nonempty B]
    {q : ℕ} {a : Bool} (e : A ↪ C) (g : B ↪ D)
    (h : Good a (completeBipartiteGraph C D) q) :
    Good a (completeBipartiteGraph A B) q := by
  intro α L b hL hb
  let r := Sum.map (Function.invFun e) (Function.invFun g)
  let ι := Sum.map e g
  have rev (v) : r (ι v) = v := by
    rcases v with x | y
    · exact congrArg Sum.inl (Function.leftInverse_invFun e.injective x)
    · exact congrArg Sum.inr (Function.leftInverse_invFun g.injective y)
  have sym : a = true → ∀ u v, (completeBipartiteGraph C D).Adj u v →
      b (r u) (r v) = b (r v) (r u) := by
    rintro ha (i | j) (x | y) hadj <;> apply hb ha <;> exact hadj
  obtain ⟨f, hf, hc⟩ := h α (fun v => L (r v)) (fun u v => b (r u) (r v))
    (fun _ => hL _) sym
  refine ⟨fun v => f (ι v), fun v => by simpa [rev] using hf (ι v), ?_⟩
  intro u v hadj
  have edge : (completeBipartiteGraph C D).Adj (ι u) (ι v) := by
    cases u <;> cases v <;> exact hadj
  simpa only [rev] using hc (ι u) (ι v) edge

theorem secondBase_not_adapt {p d : ℕ} (hp : 0 < p) (hpd : p ^ p ≤ d) :
    ¬ Good true (secondBase d) p := by
  letI : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  obtain ⟨e⟩ : Nonempty (Fin p ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa using (Nat.le_self_pow hp.ne' p).trans hpd)
  obtain ⟨g⟩ : Nonempty ((Fin p → Fin p) ↪ Fin d) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun] using hpd)
  exact fun h => firstBase_bad hp (good_bipartite_restrict e g h)

/-- Counting pairs of a colouring and a compatible table of forbidden pairs.
If every table admits some colouring, forgetting that colouring is surjective. -/
private theorem compatible_count {X E C : Type} [Fintype X] [Fintype E] [Fintype C]
    (read : X → E → C) (h : ∀ t : E → C, ∃ f : X, ∀ e, t e ≠ read f e) :
    Fintype.card C ^ Fintype.card E ≤
      Fintype.card X * (Fintype.card C - 1) ^ Fintype.card E := by
  let forget : (Σ f : X, (e : E) → {z : C // z ≠ read f e}) → (E → C) :=
    fun p e => (p.2 e).1
  have onto : Function.Surjective forget := by
    intro t
    obtain ⟨f, hf⟩ := h t
    exact ⟨⟨f, fun e => ⟨t e, hf e⟩⟩, rfl⟩
  have count (z : C) : Fintype.card {y : C // y ≠ z} = Fintype.card C - 1 := by
    rw [Fintype.card_subtype_compl (fun y => y = z), Fintype.card_subtype_eq]
  have bound := Fintype.card_le_of_surjective forget onto
  rw [Fintype.card_fun, Fintype.card_sigma] at bound
  simp only [Fintype.card_pi, count, prod_const, card_univ, sum_const, smul_eq_mul] at bound
  exact bound

/-- First-moment bound in integer arithmetic, without a probability-space API. -/
theorem secondBase_bad {d q : ℕ} (hq : 0 < q)
    (h : q ^ (2 * d) * (q * q - 1) ^ (d * d) < (q * q) ^ (d * d)) :
    ¬ Good false (secondBase d) q := by
  intro good
  let read : ((Fin d ⊕ Fin d) → Fin q) → Fin d × Fin d → Fin q × Fin q :=
    fun f e => (f (.inl e.1), f (.inr e.2))
  apply Nat.not_le_of_lt h
  have cover (t : Fin d × Fin d → Fin q × Fin q) : ∃ f, ∀ e, t e ≠ read f e := by
    let b : Fin d ⊕ Fin d → Fin d ⊕ Fin d → Fin q
      | .inl i, .inr j => (t (i, j)).1
      | .inr j, .inl i => (t (i, j)).2
      | _, _ => ⟨0, hq⟩
    obtain ⟨f, _, hc⟩ := good _ (fun _ => univ) b (by simp) (by simp)
    refine ⟨f, ?_⟩
    rintro ⟨i, j⟩ he
    exact hc (.inl i) (.inr j) (by simp [secondBase])
      ⟨congrArg Prod.fst he.symm, congrArg Prod.snd he.symm⟩
  simpa [Fintype.card_fun, two_mul] using compatible_count read cover

/-- A two-way split of the palette that gives every vertex a colour on its
prescribed side. At most one out of every 2^s splits fails at a given vertex. -/
private theorem palette_split {V α : Type} [Fintype V] {s : ℕ}
    (L : V → Finset α) (left : V → Bool)
    (hL : ∀ v, s ≤ (L v).card) (h : Fintype.card V < 2 ^ s) :
    ∃ P : Finset α, ∀ v, ∃ x ∈ L v, (x ∈ P ↔ left v = true) := by
  let U := univ.biUnion L
  let bad (v) := (U \ L v).powerset.image
    (fun Q => if left v then Q else Q ∪ L v)
  have small (v) : (bad v).card * 2 ^ s ≤ 2 ^ U.card := by
    have sub : L v ⊆ U := subset_biUnion_of_mem L (mem_univ v)
    calc
      _ ≤ (U \ L v).powerset.card * 2 ^ (L v).card :=
        Nat.mul_le_mul card_image_le (Nat.pow_le_pow_right (by decide) (hL v))
      _ = _ := by rw [card_powerset, ← Nat.pow_add, card_sdiff_add_card_eq_card sub]
  have bound : (univ.biUnion bad).card < U.powerset.card := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ s)
    calc
      _ ≤ (∑ v, (bad v).card) * 2 ^ s := Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ v, (bad v).card * 2 ^ s := sum_mul _ _ _
      _ ≤ ∑ _v : V, 2 ^ U.card := sum_le_sum (fun v _ => small v)
      _ = Fintype.card V * 2 ^ U.card := by rw [sum_const, card_univ, smul_eq_mul]
      _ < 2 ^ s * 2 ^ U.card := Nat.mul_lt_mul_of_pos_right h (Nat.pow_pos (by decide))
      _ = _ := by rw [card_powerset, Nat.mul_comm]
  obtain ⟨P, hP, good⟩ := exists_mem_not_mem_of_card_lt_card bound
  refine ⟨P, ?_⟩
  intro v
  by_contra missing
  apply good
  refine mem_biUnion.mpr ⟨v, mem_univ _, mem_image.mpr ⟨P \ L v,
    mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hP) (Subset.refl _)), ?_⟩⟩
  by_cases hv : left v = true
  · rw [if_pos hv]
    apply sdiff_eq_self_of_disjoint
    exact disjoint_left.mpr (fun x hx hx' => missing ⟨x, hx', iff_of_true hx hv⟩)
  · rw [if_neg hv]
    apply sdiff_union_of_subset
    intro x hx
    by_contra hxp
    exact missing ⟨x, hx, iff_of_false hxp hv⟩

/-- The palette split gives a proper colouring, which also avoids all
adaptable conflicts. -/
theorem secondBase_good {d s : ℕ} (h : 2 * d < 2 ^ s) : Good true (secondBase d) s := by
  intro α L b hL hb
  obtain ⟨P, ok⟩ := palette_split L Sum.isLeft hL (by simpa [two_mul] using h)
  choose f hf side using ok
  refine ⟨f, hf, ?_⟩
  intro u v edge bad
  have eq : f u = f v := bad.1.trans ((hb rfl u v edge).trans bad.2.symm)
  have same := (side u).symm.trans ((iff_of_eq (congrArg (fun x => x ∈ P) eq)).trans (side v))
  cases u <;> cases v <;> simp [secondBase] at edge same

end SimultaneousGaps
