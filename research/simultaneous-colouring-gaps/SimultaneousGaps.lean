import GapDefs

/-! Amplifying list obstructions on a single connected graph. -/

namespace SimultaneousGaps

open Finset Sum

variable {V I α : Type} {t q : ℕ} {adapt : Bool}
  {F : SimpleGraph (Fin t)} {H : SimpleGraph V}

/-- The original local-numbering formulation of single conflicts. -/
def LocalConflict (H : SimpleGraph V) (q : ℕ) : Prop :=
  ∀ b : V → V → Fin q, ∃ f : V → Fin q, ∀ u v, H.Adj u v →
    ¬ (f u = b u v ∧ f v = b v u)

/-- Reindex each list independently. A forbidden value outside the selected
sublist is harmless, so it may map to any local number. -/
theorem good_iff_local (hq : 0 < q) : Good false H q ↔ LocalConflict H q := by
  classical
  constructor
  · intro h b
    obtain ⟨f,_,ok⟩ := h (Fin q) (fun _ => univ) b (by simp) (by simp)
    exact ⟨f,ok⟩
  · intro h α L b size _
    letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    have em (v : V) : Nonempty (Fin q ↪ ↥(L v)) :=
      Function.Embedding.nonempty_of_card_le (by simpa using size v)
    let e (v) := Classical.choice (em v)
    let c (v : V) (i : Fin q) : α := (e v i).1
    have rev (v : V) : Function.LeftInverse (Function.invFun (c v)) (c v) :=
      Function.leftInverse_invFun (fun _ _ eq => (e v).injective (Subtype.ext eq))
    obtain ⟨f,ok⟩ := h (fun u v => Function.invFun (c u) (b u v))
    refine ⟨fun v => c v (f v), fun v => (e v (f v)).2, ?_⟩
    rintro u v adj ⟨hu,hv⟩
    apply ok u v adj
    rw [← hu, ← hv]
    exact ⟨(rev u _).symm, (rev v _).symm⟩

theorem adaptable_of_conflict (h : Good false H q) : Good true H q :=
  fun α L b size _ => h α L b size (by simp)

/-- On a separated edge, colour the edge by its only possible common
colour. A disjoint edge may receive a fixed fallback colour. -/
theorem sep_of_adaptable [Nonempty V] (hq : 0 < q) (h : Good true H q) : Sep H q := by
  classical
  intro α L size sep
  obtain ⟨a⟩ := ‹Nonempty V›
  obtain ⟨fallback,_⟩ := card_pos.mp (hq.trans_le (size a))
  let common (u v : V) := ∃ x ∈ L u, x ∈ L v
  let b (u v : V) := if hc : common u v then Classical.choose hc else fallback
  have hit (u v : V) (adj : H.Adj u v) (x : α) (hu : x ∈ L u) (hv : x ∈ L v) :
      x = b u v := by
    have hc : common u v := ⟨x,hu,hv⟩
    unfold b
    rw [dif_pos hc]
    exact sep u v adj x hu hv _ (Classical.choose_spec hc).1 (Classical.choose_spec hc).2
  have sym (u v : V) (adj : H.Adj u v) : b u v = b v u := by
    by_cases hc : common u v
    · obtain ⟨x,hu,hv⟩ := hc
      exact (hit u v adj x hu hv).symm.trans (hit v u adj.symm x hv hu)
    · have hd : ¬ common v u := fun ⟨x,hv,hu⟩ => hc ⟨x,hu,hv⟩
      simp [b,hc,hd]
  obtain ⟨f,hf,ok⟩ := h α L b size (fun _ => sym)
  refine ⟨f,hf,?_⟩
  intro u v adj eq
  have hu := hit u v adj (f u) (hf u) (eq.symm ▸ hf v)
  exact ok u v adj ⟨hu,eq.symm.trans (hu.trans (sym u v adj))⟩

theorem lifted_connected [Nonempty I] [Nonempty V] (ht : 0 < t) :
    (lifted F H I).Connected := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨v⟩ := ‹Nonempty V›
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨inl ⟨0, ht⟩, ?_⟩
  rintro (s | p)
  · exact (SimpleGraph.Adj.reachable (G := lifted F H I) (u := inl ⟨0,ht⟩) (v := inr (i, v))
      trivial).trans (SimpleGraph.Adj.reachable trivial)
  · exact SimpleGraph.Adj.reachable trivial

/-- Each previously chosen vertex rules out at most one value here.
The symmetric predicate allows either a forbidden pair or simple inequality. -/
private theorem greedy {R : Type} [Fintype R] (L : R → Finset α)
    (ok : R → R → α → α → Prop) (ban : R → R → α → α)
    (size : ∀ r, Fintype.card R ≤ (L r).card)
    (sym : ∀ r s x y, ok r s x y → ok s r y x)
    (suff : ∀ r s x y, x ≠ ban r s y → ok r s x y) :
    ∃ f : R → α, (∀ r, f r ∈ L r) ∧ ∀ r s, r ≠ s → ok r s (f r) (f s) := by
  classical
  have initial : ∀ r, ∃ x, x ∈ L r := fun r =>
    card_pos.mp ((Fintype.card_pos_iff.mpr ⟨r⟩).trans_le (size r))
  choose g hg using initial
  suffices ∀ T : Finset R, ∃ f : R → α, (∀ r, f r ∈ L r) ∧
      ∀ r ∈ T, ∀ s ∈ T, r ≠ s → ok r s (f r) (f s) by
    obtain ⟨f, hf, h⟩ := this univ
    exact ⟨f, hf, fun r s => h r (mem_univ _) s (mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨g, hg, by simp⟩
  | @insert r T hr ih =>
    obtain ⟨f, hf, h⟩ := ih
    have small : T.card < Fintype.card R :=
      (card_lt_iff_ne_univ _).mpr fun e => hr (e.symm ▸ mem_univ r)
    obtain ⟨x, hx, hnew⟩ := exists_mem_not_mem_of_card_lt_card
      (show (T.image (fun s => ban r s (f s))).card < (L r).card from
        card_image_le.trans_lt (small.trans_le (size r)))
    have fresh (s) (hs : s ∈ T) : ok r s x (f s) :=
      suff r s x (f s) fun e => hnew (mem_image.mpr ⟨s, hs, e.symm⟩)
    refine ⟨Function.update f r x, ?_, ?_⟩
    · intro s
      by_cases eq : s = r
      · subst s
        simpa using hx
      · simpa [Function.update_of_ne eq] using hf s
    · intro u hu v hv ne
      rcases mem_insert.mp hu with rfl | huT
      · have hv' := (mem_insert.mp hv).resolve_left ne.symm
        simpa [Function.update_of_ne ne.symm] using fresh v hv'
      have ur : u ≠ r := fun e => hr (e ▸ huT)
      rcases mem_insert.mp hv with rfl | hv
      · simpa [Function.update_of_ne ur] using sym _ _ _ _ (fresh u huT)
      have vr : v ≠ r := fun e => hr (e ▸ hv)
      simpa [Function.update_of_ne ur, Function.update_of_ne vr] using h u huT v hv ne

/-- The upper bound does not require a lower bound on the number of copies. -/
theorem good_lift (h : Good adapt H q) : Good adapt (lifted F H I) (t + q) := by
  classical
  intro α L b size hs
  obtain ⟨g, hg, ok⟩ := greedy (fun r => L (inl r))
    (fun r s x y => ¬ (x = b (inl r) (inl s) ∧ y = b (inl s) (inl r)))
    (fun r s _ => b (inl r) (inl s))
    (fun r => by simpa using (Nat.le_add_right t q).trans (size (inl r)))
    (fun _ _ _ _ p bad => p bad.symm) (fun _ _ _ _ ne bad => ne bad.1)
  let D (i : I) (v : V) := univ.image (fun r : Fin t => b (inr (i,v)) (inl r))
  let P (i : I) (v : V) := L (inr (i,v)) \ D i v
  have copies (i : I) := h α (P i) (fun u v => b (inr (i,u)) (inr (i,v)))
    (by
      intro v
      have small : (D i v).card ≤ t := card_image_le.trans (by simp)
      have orig := size (inr (i,v))
      exact le_trans (by omega) (le_card_sdiff (D i v) (L (inr (i,v)))))
    (fun ha u v huv => hs ha _ _ ⟨rfl, huv⟩)
  choose f hf legal using copies
  have cross (i : I) (v : V) (r : Fin t) : f i v ≠ b (inr (i,v)) (inl r) :=
    fun eq => (mem_sdiff.mp (hf i v)).2 (mem_image.mpr ⟨r, mem_univ _, eq.symm⟩)
  refine ⟨Sum.elim g (fun p => f p.1 p.2), ?_, ?_⟩
  · rintro (r | ⟨i,v⟩)
    · exact hg r
    · exact (mem_sdiff.mp (hf i v)).1
  · rintro (r | ⟨i,u⟩) (s | ⟨j,v⟩) adj bad
    · exact ok r s (SimpleGraph.Adj.ne (G := F) adj) bad
    · exact cross j v r bad.2
    · exact cross i u s bad.1
    · have e : i = j := adj.1
      subst j
      exact legal i u v adj.2 bad

/-- Avoiding the root colours suffices for the separation upper bound. -/
theorem sep_lift (h : Avoids H t) : Sep (lifted F H I) (t + 1) := by
  classical
  intro α L size sep
  obtain ⟨g, hg, ok⟩ := greedy (fun r => L (inl r))
    (fun _ _ x y => x ≠ y) (fun _ _ y => y)
    (fun r => by simpa using (Nat.le_add_right t 1).trans (size (inl r)))
    (fun _ _ _ _ ne => ne.symm) (fun _ _ _ _ ne => ne)
  have copies (i : I) := h α (fun v => L (inr (i,v))) (univ.image g)
    (fun v => size (inr (i,v))) (card_image_le.trans (by simp))
    (fun u v huv => sep _ _ ⟨rfl, huv⟩)
  choose f hf legal using copies
  have cross (i : I) (v : V) (r : Fin t) : f i v ≠ g r :=
    fun eq => (hf i v).2 (mem_image.mpr ⟨r, mem_univ _, eq.symm⟩)
  refine ⟨Sum.elim g (fun p => f p.1 p.2), ?_, ?_⟩
  · rintro (r | ⟨i,v⟩)
    · exact hg r
    · exact (hf i v).1
  · rintro (r | ⟨i,u⟩) (s | ⟨j,v⟩) adj
    · exact ok r s (SimpleGraph.Adj.ne (G := F) adj)
    · exact (cross j v r).symm
    · exact cross i u s
    · have e : i = j := adj.1
      subst j
      exact legal i u v adj.2

/-- Assign a copy to every possible vector of choices, allowing surplus copies. -/
theorem all_patterns [Fintype I] (hq : 0 < q) (count : q ^ t ≤ Fintype.card I) :
    ∃ z : I → Fin t → Fin q, Function.Surjective z := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t → Fin q) ≤ Fintype.card I by
      simpa [Fintype.card_fun] using count)
  letI : Nonempty (Fin t → Fin q) := ⟨fun _ => ⟨0, hq⟩⟩
  exact ⟨Function.invFun e, (Function.leftInverse_invFun e.injective).surjective⟩

def rootList (α : Type) (q : ℕ) (r : Fin t) : Finset (α ⊕ Fin t × Fin q) :=
  (∅ : Finset α).disjSum (univ.image (Prod.mk r))

def pattern (z : Fin t → Fin q) : Finset (Fin t × Fin q) :=
  univ.image (fun r => (r, z r))

@[simp] theorem rootList_card (r : Fin t) : (rootList α q r).card = q := by
  simp [rootList, card_image_of_injective _ (show Function.Injective (Prod.mk r : Fin q → _)
    from fun _ _ h => congrArg Prod.snd h)]

@[simp] theorem pattern_card (z : Fin t → Fin q) : (pattern z).card = t := by
  simp [pattern, card_image_of_injective _
    (show Function.Injective (fun r => (r, z r)) from fun _ _ h => congrArg Prod.fst h)]

private theorem root_mem (r : Fin t) (x : α ⊕ Fin t × Fin q)
    (hx : x ∈ rootList α q r) : ∃ c, x = inr (r,c) := by
  rcases mem_disjSum.mp hx with ⟨_,he,_⟩ | ⟨y,hy,ey⟩
  · simp at he
  obtain ⟨c,_,rfl⟩ := mem_image.mp hy
  exact ⟨c,ey.symm⟩

theorem capture {z : I → Fin t → Fin q} (hz : Function.Surjective z)
    (f : Fin t → α ⊕ Fin t × Fin q) (hf : ∀ r, f r ∈ rootList α q r) :
    ∃ i, ∀ r, f r = inr (r, z i r) := by
  choose c hc using fun r => root_mem r (f r) (hf r)
  obtain ⟨i,rfl⟩ := hz c
  exact ⟨i,hc⟩

/-- Any failed base instance survives in the copy selected by the roots.
The same diagonal conflicts on the join work for both notions. -/
theorem good_of_lift [Fintype I] (ht : 0 < t) (count : (t + q)^t ≤ Fintype.card I)
    (h : Good adapt (lifted F H I) (t + q)) : Good adapt H q := by
  classical
  intro α L b size hs
  have pos : 0 < t + q := by omega
  obtain ⟨z,hz⟩ := all_patterns pos count
  let B := α ⊕ Fin t × Fin (t + q)
  let P : Fin t ⊕ I × V → Finset B :=
    Sum.elim (rootList α (t+q)) (fun p => (L p.2).disjSum (pattern (z p.1)))
  let ban : (Fin t ⊕ I × V) → (Fin t ⊕ I × V) → B
    | inl _, inl _ => inr (⟨0,ht⟩, ⟨0,pos⟩)
    | inl r, inr p => inr (r,z p.1 r)
    | inr p, inl r => inr (r,z p.1 r)
    | inr p, inr s => inl (b p.2 s.2)
  have large : ∀ u, t + q ≤ (P u).card := by
    rintro (r | ⟨i,v⟩)
    · exact (rootList_card r).ge
    · change t + q ≤ ((L v).disjSum (pattern (z i))).card
      rw [card_disjSum, pattern_card, Nat.add_comm t]
      exact Nat.add_le_add_right (size v) t
  have sym : adapt = true → ∀ u v, (lifted F H I).Adj u v → ban u v = ban v u := by
    rintro ha (r | p) (s | w) adj
    · rfl
    · rfl
    · rfl
    · exact congrArg Sum.inl (hs ha p.2 w.2 adj.2)
  obtain ⟨f,hf,ok⟩ := h B P ban large sym
  obtain ⟨i,hi⟩ := capture hz (fun r => f (inl r)) (fun r => hf (inl r))
  have old (v : V) : ∃ x ∈ L v, inl x = f (inr (i,v)) := by
    rcases mem_disjSum.mp (hf (inr (i,v))) with h | ⟨y,hy,ey⟩
    · exact h
    · obtain ⟨r,_,rfl⟩ := mem_image.mp hy
      exact (ok (inl r) (inr (i,v)) trivial ⟨hi r, ey.symm⟩).elim
  choose g hg eg using old
  refine ⟨g,hg,?_⟩
  rintro u v huv ⟨eu,ev⟩
  exact ok (inr (i,u)) (inr (i,v)) ⟨rfl,huv⟩
    ⟨(eg u).symm.trans (congrArg Sum.inl eu), (eg v).symm.trans (congrArg Sum.inl ev)⟩

/-- Only one vertex per copy uses a root colour. Other vertices have
private colours indexed by the base vertex, reusable across copies. -/
theorem not_sep_lift [Nonempty V] [Fintype I] (ht : 0 < t)
    (count : t ^ t ≤ Fintype.card I) : ¬ Sep (lifted F H I) t := by
  classical
  intro h
  obtain ⟨z,hz⟩ := all_patterns ht count
  obtain ⟨a⟩ := ‹Nonempty V›
  let B := (V × Fin t) ⊕ (Fin t × Fin t)
  let copies (i : I) (v : V) : Finset B :=
    if v = a then (∅ : Finset (V × Fin t)).disjSum (pattern (z i))
    else (univ.image (Prod.mk v)).disjSum ∅
  let L : (Fin t ⊕ I × V) → Finset B :=
    Sum.elim (rootList (V × Fin t) t) (fun p => copies p.1 p.2)
  have size : ∀ u, t ≤ (L u).card := by
    rintro (r | ⟨i,v⟩)
    · exact (rootList_card r).ge
    · change t ≤ (copies i v).card
      unfold copies
      split
      · simp
      · simp [card_image_of_injective _
          (show Function.Injective (Prod.mk v : Fin t → _) from fun _ _ e => congrArg Prod.snd e)]
  have root (r : Fin t) (x : B) (hx : x ∈ L (inl r)) : ∃ c, x = inr (r,c) :=
    root_mem r x hx
  have classify (i : I) (v : V) (x : B) (hx : x ∈ L (inr (i,v))) :
      (v = a ∧ ∃ r, x = inr (r,z i r)) ∨ (v ≠ a ∧ ∃ c, x = inl (v,c)) := by
    change x ∈ copies i v at hx
    unfold copies at hx
    split at hx
    · rcases mem_disjSum.mp hx with ⟨_,he,_⟩ | ⟨y,hy,ey⟩
      · simp at he
      obtain ⟨r,_,rfl⟩ := mem_image.mp hy
      exact Or.inl ⟨by assumption,r,ey.symm⟩
    · rcases mem_disjSum.mp hx with ⟨y,hy,ey⟩ | ⟨_,he,_⟩
      · obtain ⟨c,_,rfl⟩ := mem_image.mp hy
        exact Or.inr ⟨by assumption,c,ey.symm⟩
      · simp at he
  have unique (r : Fin t) (i : I) (v : V) (x : B) (hx : x ∈ L (inl r))
      (hy : x ∈ L (inr (i,v))) : x = inr (r,z i r) := by
    obtain ⟨c,rfl⟩ := root r x hx
    rcases classify i v _ hy with ⟨_,s,e⟩ | ⟨_,d,e⟩
    · cases e
      rfl
    · contradiction
  have sep : Separated (lifted F H I) L := by
    rintro (r | ⟨i,u⟩) (s | ⟨j,v⟩) adj x hx hx' y hy hy'
    · obtain ⟨c,ex⟩ := root r x hx
      obtain ⟨d,ey⟩ := root s x hx'
      exact (SimpleGraph.Adj.ne (G := F) adj
        (congrArg Prod.fst (Sum.inr.inj (ex.symm.trans ey)))).elim
    · exact (unique r j v x hx hx').trans (unique r j v y hy hy').symm
    · exact (unique s i u x hx' hx).trans (unique s i u y hy' hy).symm
    · have ne : u ≠ v := SimpleGraph.Adj.ne (G := H) adj.2
      rcases classify i u x hx with ⟨hu,_,ex⟩ | ⟨_,_,ex⟩ <;>
        rcases classify j v x hx' with ⟨hv,_,ey⟩ | ⟨_,_,ey⟩
      · exact (ne (hu.trans hv.symm)).elim
      · cases ex.symm.trans ey
      · cases ex.symm.trans ey
      · exact (ne (congrArg Prod.fst (Sum.inl.inj (ex.symm.trans ey)))).elim
  obtain ⟨f,hf,ok⟩ := h B L size sep
  obtain ⟨i,hi⟩ := capture hz (fun r => f (inl r)) (fun r => hf (inl r))
  rcases classify i a _ (hf (inr (i,a))) with ⟨_,r,e⟩ | ⟨ne,_⟩
  · exact ok (inl r) (inr (i,a)) trivial ((hi r).trans e.symm)
  · exact ne rfl

/-- With enough copies, avoiding a prescribed set D is also necessary.
Assign a distinct root to each colour of D. In each copy, rename such a
colour to that root's predicted choice; all other colours keep their names. -/
theorem sep_lift_iff [Fintype I] (count : (t + 1)^t ≤ Fintype.card I) :
    Sep (lifted F H I) (t + 1) ↔ Avoids H t := by
  classical
  refine ⟨?_,sep_lift⟩
  intro h α L D size small sep
  obtain ⟨z,hz⟩ := all_patterns (Nat.succ_pos _) count
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥D ≤ Fintype.card (Fin t) by simpa using small)
  let B := α ⊕ Fin t × Fin (t+1)
  let rename (i : I) (x : α) : B :=
    if hx : x ∈ D then inr (e ⟨x,hx⟩, z i (e ⟨x,hx⟩)) else inl x
  have inj (i : I) : Function.Injective (rename i) := by
    intro x y eq
    unfold rename at eq
    split at eq <;> split at eq
    · exact congrArg Subtype.val (e.injective (congrArg Prod.fst (Sum.inr.inj eq)))
    · contradiction
    · contradiction
    · exact Sum.inl.inj eq
  let P : Fin t ⊕ I × V → Finset B := Sum.elim (rootList α (t+1))
    (fun p => (L p.2).image (rename p.1))
  have large : ∀ u, t + 1 ≤ (P u).card := by
    rintro (r | ⟨i,v⟩)
    · exact (rootList_card r).ge
    · change t + 1 ≤ ((L v).image (rename i)).card
      rw [card_image_of_injective _ (inj i)]
      exact size v
  have unique (r : Fin t) (i : I) (v : V) (x : B) (hx : x ∈ P (inl r))
      (hy : x ∈ P (inr (i,v))) : x = inr (r,z i r) := by
    obtain ⟨c,rfl⟩ := root_mem r x hx
    obtain ⟨a,_,eq⟩ := mem_image.mp hy
    change rename i a = inr (r,c) at eq
    unfold rename at eq
    split at eq
    · cases eq
      rfl
    · contradiction
  have splitLists : Separated (lifted F H I) P := by
    rintro (r | ⟨i,u⟩) (s | ⟨j,v⟩) adj x hx hx' y hy hy'
    · obtain ⟨c,ex⟩ := root_mem r x hx
      obtain ⟨d,ey⟩ := root_mem s x hx'
      exact (SimpleGraph.Adj.ne (G := F) adj
        (congrArg Prod.fst (Sum.inr.inj (ex.symm.trans ey)))).elim
    · exact (unique r j v x hx hx').trans (unique r j v y hy hy').symm
    · exact (unique s i u x hx' hx).trans (unique s i u y hy' hy).symm
    · have eq : i = j := adj.1
      subst j
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,eb⟩ := mem_image.mp hx'
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
      obtain ⟨d,hd,ed⟩ := mem_image.mp hy'
      have ea : b = a := inj i eb
      have ec : d = c := inj i ed
      subst b d
      exact congrArg (rename i) (sep u v adj.2 a ha hb c hc hd)
  obtain ⟨f,hf,ok⟩ := h B P large splitLists
  obtain ⟨i,hi⟩ := capture hz (fun r => f (inl r)) (fun r => hf (inl r))
  have src (v : V) : ∃ x ∈ L v, rename i x = f (inr (i,v)) := mem_image.mp (hf (inr (i,v)))
  choose g hg eg using src
  refine ⟨g, ?_, ?_⟩
  · intro v
    refine ⟨hg v, ?_⟩
    intro hv
    let r := e ⟨g v,hv⟩
    apply ok (inl r) (inr (i,v)) trivial
    rw [hi, ← eg]
    unfold rename
    rw [dif_pos hv]
  · intro u v adj eq
    apply ok (inr (i,u)) (inr (i,v)) ⟨rfl,adj⟩
    rw [← eg, ← eg, eq]

/-- The minimum list size with the universal guarantee. -/
def IsThreshold (P : ℕ → Prop) (n : ℕ) : Prop := P n ∧ ∀ m < n, ¬ P m

theorem good_mono : Monotone (Good adapt H) :=
  fun _ _ le h α L b size hs => h α L b (fun v => le.trans (size v)) hs

theorem sep_mono : Monotone (Sep H) :=
  fun _ _ le h α L size hs => h α L (fun v => le.trans (size v)) hs

theorem good_finite [Fintype V] : Good adapt H (Fintype.card V) := by
  intro α L b size _
  obtain ⟨f,hf,ok⟩ := greedy L
    (fun u v x y => ¬ (x = b u v ∧ y = b v u)) (fun u v _ => b u v)
    size (fun _ _ _ _ p bad => p bad.symm) (fun _ _ _ _ ne bad => ne bad.1)
  exact ⟨f,hf,fun u v adj => ok u v adj.ne⟩

theorem good_threshold [Fintype V] : ∃ n, IsThreshold (Good adapt H) n := by
  classical
  have h : ∃ n, Good adapt H n := ⟨_, good_finite⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ => Nat.find_min h⟩

theorem good_lift_exact [Fintype I] (ht : 0 < t) (hq : 0 < q)
    (count : (t + (q - 1))^t ≤ Fintype.card I) (h : IsThreshold (Good adapt H) q) :
    IsThreshold (Good adapt (lifted F H I)) (t + q) := by
  refine ⟨good_lift h.1, ?_⟩
  intro m hm small
  exact h.2 (q-1) (by omega) (good_of_lift ht count (good_mono (by omega) small))

theorem sep_lift_exact [Nonempty V] [Fintype I] (ht : 0 < t)
    (count : t^t ≤ Fintype.card I) (h : Avoids H t) :
    IsThreshold (Sep (lifted F H I)) (t + 1) := by
  refine ⟨sep_lift h, ?_⟩
  intro m hm small
  exact not_sep_lift ht count (sep_mono (by omega) small)

/-- Simultaneous exact shifts for arbitrary root graph F. The separation
conclusion is conditional on the residual-list property of H. -/
theorem exact_lift [Nonempty V] [Fintype I] {a c : ℕ} (ht : 0 < t)
    (ha : 0 < a) (hac : a ≤ c) (count : (t + (c - 1))^t ≤ Fintype.card I)
    (ad : IsThreshold (Good true H) a) (co : IsThreshold (Good false H) c)
    (res : Avoids H t) :
    (lifted F H I).Connected ∧
    IsThreshold (Sep (lifted F H I)) (t + 1) ∧
    IsThreshold (Good true (lifted F H I)) (t + a) ∧
    IsThreshold (Good false (lifted F H I)) (t + c) := by
  have small : t^t ≤ Fintype.card I :=
    (Nat.pow_le_pow_left (Nat.le_add_right t (c-1)) t).trans count
  have mid : (t + (a-1))^t ≤ Fintype.card I :=
    (Nat.pow_le_pow_left (by omega) t).trans count
  haveI : Nonempty I := Fintype.card_pos_iff.mp ((Nat.pow_pos ht).trans_le small)
  exact ⟨lifted_connected ht, sep_lift_exact ht small res, good_lift_exact ht ha mid ad,
    good_lift_exact ht (ha.trans_le hac) count co⟩

/-- It suffices to know three base estimates. A fails at p and works at s,
and C fails at q. The copy count only pays for failure at q. -/
theorem simultaneous_gaps [Nonempty V] [Fintype V] [Fintype I] {p s : ℕ}
    (ht : 0 < t) (hpq : p ≤ q) (count : (t + q)^t ≤ Fintype.card I)
    (loA : ¬ Good true H p) (hiA : Good true H s) (loC : ¬ Good false H q)
    (res : Avoids H t) :
    (lifted F H I).Connected ∧ IsThreshold (Sep (lifted F H I)) (t + 1) ∧
    ∃ a c, IsThreshold (Good true (lifted F H I)) a ∧
      IsThreshold (Good false (lifted F H I)) c ∧
      (t + 1) + p ≤ a ∧ a ≤ t + s ∧ a + (q + 1) ≤ c + s := by
  have small : t^t ≤ Fintype.card I :=
    (Nat.pow_le_pow_left (Nat.le_add_right t q) t).trans count
  have mid : (t + p)^t ≤ Fintype.card I :=
    (Nat.pow_le_pow_left (Nat.add_le_add_left hpq t) t).trans count
  haveI : Nonempty I := Fintype.card_pos_iff.mp ((Nat.pow_pos ht).trans_le small)
  obtain ⟨a,ad⟩ := good_threshold (adapt := true) (H := lifted F H I)
  obtain ⟨c,co⟩ := good_threshold (adapt := false) (H := lifted F H I)
  have amin : t + p < a := lt_of_not_ge fun le =>
    loA (good_of_lift ht mid (good_mono le ad.1))
  have amax : a ≤ t + s := le_of_not_gt fun lt => ad.2 _ lt (good_lift hiA)
  have cmin : t + q < c := lt_of_not_ge fun le =>
    loC (good_of_lift ht count (good_mono le co.1))
  exact ⟨lifted_connected ht, sep_lift_exact ht small res, a,c,ad,co,
    by omega, amax, by omega⟩

/-- Both differences exceed k on one and the same connected lift. -/
theorem gap_of_estimates [Nonempty V] [Fintype V] [Fintype I] {k s : ℕ}
    (ht : 0 < t) (hs : 0 < s) (count : (t + (s + k))^t ≤ Fintype.card I)
    (loA : ¬ Good true H (k + 1)) (hiA : Good true H s)
    (loC : ¬ Good false H (s + k)) (res : Avoids H t) :
    (lifted F H I).Connected ∧ IsThreshold (Sep (lifted F H I)) (t + 1) ∧
    ∃ a c, IsThreshold (Good true (lifted F H I)) a ∧
      IsThreshold (Good false (lifted F H I)) c ∧ (t + 1) + k < a ∧ a + k < c := by
  obtain ⟨conn,sep,a,c,ad,co,amin,_,diff⟩ :=
    simultaneous_gaps (F := F) ht (by omega) count loA hiA loC res
  exact ⟨conn,sep,a,c,ad,co,by omega,by omega⟩

end SimultaneousGaps
