import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Union

/-!
The vertices of the two independent sets of K(4,n) are indexed by Fin 4 and
Fin n. Each edge has one prescribed colour, shared by both of its endpoints.
-/

namespace RowCovers

def Choosable (n : ℕ) : Prop :=
  ∀ (α : Type) (L : Fin 4 → Finset α) (R : Fin n → Finset α),
    (∀ i, 3 ≤ (L i).card) → (∀ j, 3 ≤ (R j).card) →
    ∃ (f : Fin 4 → α) (g : Fin n → α),
      (∀ i, f i ∈ L i) ∧ (∀ j, g j ∈ R j) ∧ ∀ i j, f i ≠ g j

def Adaptable (n : ℕ) : Prop :=
  ∀ (α : Type) (L : Fin 4 → Finset α) (R : Fin n → Finset α)
    (edge : Fin n → Fin 4 → α),
    (∀ i, 3 ≤ (L i).card) → (∀ j, 3 ≤ (R j).card) →
    ∃ (f : Fin 4 → α) (g : Fin n → α),
      (∀ i, f i ∈ L i) ∧ (∀ j, g j ∈ R j) ∧
      ∀ i j, ¬ (f i = edge j i ∧ g j = edge j i)

theorem Choosable.adaptable {n : ℕ} (h : Choosable n) : Adaptable n := by
  intro α L R _ hL hR
  obtain ⟨f, g, hf, hg, ok⟩ := h α L R hL hR
  exact ⟨f, g, hf, hg, fun i j e => ok i j (e.1.trans e.2.symm)⟩

/-- Use 0,...,9 for a,...,j in order. -/
def left : Fin 4 → Finset ℕ := ![{0,1,2}, {0,3,4}, {1,5,6}, {7,8,9}]

abbrev Row := Finset ℕ × (Fin 4 → ℕ)

def first (x y z : ℕ) : Row := ({x,y,z}, ![if x = 0 then 0 else 1, x, y, z])

def last (x y : ℕ) : Row := ({2,x,y}, ![2,x,y,7])

def rows : Fin 19 → Row := ![
  first 0 1 7, first 0 1 8, first 0 1 9,
  first 0 5 7, first 0 5 8, first 0 5 9,
  first 0 6 7, first 0 6 8, first 0 6 9,
  first 3 1 7, first 3 1 8, first 3 1 9,
  first 4 1 7, first 4 1 8, first 4 1 9,
  last 3 5, last 3 6, last 4 5, last 4 6]

theorem list_sizes :
    (∀ i, (left i).card = 3) ∧ (∀ j, (rows j).1.card = 3) := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem cover (f : Fin 4 → ℕ) (hf : ∀ i, f i ∈ left i) :
    ∃ j, ∀ v ∈ (rows j).1, ∃ i, f i = (rows j).2 i ∧ v = (rows j).2 i := by
  have finite : ∀ w ∈ left 0, ∀ x ∈ left 1, ∀ y ∈ left 2, ∀ z ∈ left 3,
      ∃ j, ∀ v ∈ (rows j).1, ∃ i, ![w,x,y,z] i = (rows j).2 i ∧
        v = (rows j).2 i := by decide +kernel
  have e : ![f 0,f 1,f 2,f 3] = f := by
    funext i
    exact (show ∀ k : Fin 4, ![f 0,f 1,f 2,f 3] k = f k from by
      simp [Fin.forall_fin_succ]) i
  simpa only [e] using finite _ (hf 0) _ (hf 1) _ (hf 2) _ (hf 3)

theorem not_adaptable_19 : ¬ Adaptable 19 := by
  intro h
  obtain ⟨f,g,hf,hg,ok⟩ := h ℕ left (fun j => (rows j).1) (fun j => (rows j).2)
    (fun i => (list_sizes.1 i).ge) (fun j => (list_sizes.2 j).ge)
  obtain ⟨j,hj⟩ := cover f hf
  obtain ⟨i,hi⟩ := hj (g j) (hg j)
  exact ok i j hi

theorem not_choosable_19 : ¬ Choosable 19 := fun h => not_adaptable_19 h.adaptable

#print axioms not_adaptable_19
#print axioms not_choosable_19

open Finset
-- Lean 4.19 labels grind experimental. Its proof terms are kernel-checked.
set_option grind.warning false
variable {α : Type} [DecidableEq α]
variable {A B C D r : Finset α} {S : Finset (Finset α)}

-- The right lists are deduplicated. A left choice cannot extend precisely
-- when the set of its colours contains at least one right list.
def Blocks (S : Finset (Finset α)) (A B C D : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, ∀ d ∈ D, ∃ r ∈ S, r ⊆ {a,b,c,d}

-- A blocking list contained in a triple must be that triple.
private lemma forced (hs : ∀ r ∈ S, 3 ≤ r.card) {x y z : α}
    (h : ∃ r ∈ S, r ⊆ {x,y,z}) : ({x,y,z} : Finset α) ∈ S := by
  obtain ⟨r,hr,s⟩ := h
  rwa [← eq_of_subset_of_card_le s (card_le_three.trans (hs r hr))]

-- In four disjoint lists of size at most three, each right list blocks
-- at most three tuples. Three coordinates are fixed by its colours.
private lemma box (hr : 3 ≤ r.card)
    (ha : A.card ≤ 3) (hb : B.card ≤ 3) (hc : C.card ≤ 3) (hd : D.card ≤ 3)
    (ab : Disjoint A B) (ac : Disjoint A C) (ad : Disjoint A D)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    ((A ×ˢ B ×ˢ C ×ˢ D).filter (fun p => r ⊆ {p.1,p.2.1,p.2.2.1,p.2.2.2})).card ≤ 3 := by
  let T := (A ×ˢ B ×ˢ C ×ˢ D).filter (fun p => r ⊆ {p.1,p.2.1,p.2.2.1,p.2.2.2})
  change T.card ≤ 3
  by_cases h : T.Nonempty
  · obtain ⟨⟨a,b,c,d⟩,ht⟩ := h
    simp only [T,mem_filter,mem_product] at ht
    obtain ⟨⟨aA,bB,cC,dD⟩,sub⟩ := ht
    have eqs : (b ∈ r ∧ c ∈ r ∧ d ∈ r) ∨ (a ∈ r ∧ c ∈ r ∧ d ∈ r) ∨
        (a ∈ r ∧ b ∈ r ∧ d ∈ r) ∨ (a ∈ r ∧ b ∈ r ∧ c ∈ r) := by
      have two (x y w z : α) (s : r ⊆ {x,y,w,z}) : x ∈ r ∨ y ∈ r := by
        by_contra h
        have l : r ⊆ {w,z} := by
          intro v hv
          have hh := s hv
          simp only [mem_insert,mem_singleton] at hh ⊢
          grind
        have z' := (card_le_card l).trans card_le_two
        omega
      have p := two a b c d sub
      have q := two a c b d (by rw [insert_comm c b]; exact sub)
      have u := two a d b c (by rw [insert_comm d b, show ({d,c} : Finset α) = {c,d} by ext; simp [or_comm]]; exact sub)
      have v := two b c a d (by rw [insert_comm c a,insert_comm b a]; exact sub)
      have w := two b d a c (by rw [insert_comm d a,insert_comm b a,
        show ({d,c} : Finset α) = {c,d} by ext; simp [or_comm]]; exact sub)
      have z := two c d a b (by rw [insert_comm d a,insert_comm c a,
        show ({d,b} : Finset α) = {b,d} by ext; simp [or_comm],insert_comm c b]; exact sub)
      grind
    have fixed : ∀ p ∈ T, (a ∈ r → a = p.1) ∧ (b ∈ r → b = p.2.1) ∧
        (c ∈ r → c = p.2.2.1) ∧ (d ∈ r → d = p.2.2.2) := by
      rintro ⟨w,x,y,z⟩ hp
      simp only [T,mem_filter,mem_product] at hp
      obtain ⟨m,s⟩ := hp
      have ss (v : α) (hv : v ∈ r) := s hv
      simp only [mem_insert,mem_singleton] at ss
      simp only [disjoint_left] at ab ac ad bc bd cd
      clear eqs
      refine ⟨?_,?_,?_,?_⟩ <;> intro hx <;> have q := ss _ hx <;> grind
    rcases eqs with h | h | h | h
    · refine (card_le_card_of_injOn (fun p => p.1) (fun p hp =>
        (mem_product.mp (mem_filter.mp hp).1).1) ?_).trans ha
      rintro ⟨w,x,y,z⟩ h₁ ⟨w',x',y',z'⟩ h₂ e
      have f := fixed _ h₁
      have g := fixed _ h₂
      simp only [Prod.mk.injEq]
      grind
    · refine (card_le_card_of_injOn (fun p => p.2.1) (fun p hp =>
        (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).2).1) ?_).trans hb
      rintro ⟨w,x,y,z⟩ h₁ ⟨w',x',y',z'⟩ h₂ e
      have f := fixed _ h₁
      have g := fixed _ h₂
      simp only [Prod.mk.injEq]
      grind
    · refine (card_le_card_of_injOn (fun p => p.2.2.1) (fun p hp =>
        (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).2).2).1) ?_).trans hc
      rintro ⟨w,x,y,z⟩ h₁ ⟨w',x',y',z'⟩ h₂ e
      have f := fixed _ h₁
      have g := fixed _ h₂
      simp only [Prod.mk.injEq]
      grind
    · refine (card_le_card_of_injOn (fun p => p.2.2.2) (fun p hp =>
        (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp hp).1).2).2).2) ?_).trans hd
      rintro ⟨w,x,y,z⟩ h₁ ⟨w',x',y',z'⟩ h₂ e
      have f := fixed _ h₁
      have g := fixed _ h₂
      simp only [Prod.mk.injEq]
      grind
  · simp [not_nonempty_iff_eq_empty.mp h]

-- The four private counts a,b,c,d in the star satisfy a+6=b+c+d.
-- This bounded inequality is exactly what the two counting bounds need.
private lemma arith (a b c d : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hd : d ≤ 3) (h : a + 6 = b + c + d) :
    3 * (b * (c * d)) ≤ 24 + a * (b * (c * d)) := by
  have tab : ∀ w x y z : Fin 4, w.val + 6 = x.val + y.val + z.val →
      3 * (x.val * (y.val * z.val)) ≤ 24 + w.val * (x.val * (y.val * z.val)) := by
    decide +kernel
  exact tab ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ h

-- Take A as centre. Of the 27 leaf triples, those meeting A force
-- distinct right lists E. None of E can block a tuple of private colours.
private lemma star (hs : ∀ r ∈ S, 3 ≤ r.card) (h : Blocks S A B C D)
    (ha : A.card = 3) (hb : B.card = 3) (hc : C.card = 3) (hd : D.card = 3)
    (bc : Disjoint B C) (bd : Disjoint B D) (cd : Disjoint C D) :
    19 ≤ S.card := by
  let W := A \ (B ∪ C ∪ D)
  let X := B \ A
  let Y := C \ A
  let Z := D \ A
  let U := B ×ˢ C ×ˢ D
  let V := X ×ˢ Y ×ˢ Z
  let χ := fun p : α × α × α => ({p.1,p.2.1,p.2.2} : Finset α)
  let E := (U \ V).image χ
  have w : W.card ≤ 3 := (card_le_card sdiff_subset).trans ha.le
  have x : X.card ≤ 3 := (card_le_card sdiff_subset).trans hb.le
  have y : Y.card ≤ 3 := (card_le_card sdiff_subset).trans hc.le
  have z : Z.card ≤ 3 := (card_le_card sdiff_subset).trans hd.le
  have vu : V ⊆ U := by
    rintro ⟨b,c,d⟩ m
    simp only [V,U,X,Y,Z,mem_product,mem_sdiff] at m ⊢
    exact ⟨m.1.1,m.2.1.1,m.2.2.1⟩
  have hit : ∀ p ∈ U \ V, ∃ a ∈ A, a ∈ χ p := by
    rintro ⟨b,c,d⟩ m
    simp only [U,V,X,Y,Z,mem_sdiff,mem_product] at m
    by_contra! k
    exact m.2 ⟨⟨m.1.1,fun g => k b g (by simp [χ])⟩,
      ⟨m.1.2.1,fun g => k c g (by simp [χ])⟩, ⟨m.1.2.2,fun g => k d g (by simp [χ])⟩⟩
  have es : E ⊆ S := by
    intro r hr
    obtain ⟨⟨b,c,d⟩,hm,rfl⟩ := mem_image.mp hr
    obtain ⟨a,aa,ak⟩ := hit _ hm
    obtain ⟨mb,mc,md⟩ := (show b ∈ B ∧ c ∈ C ∧ d ∈ D from by
      simpa only [U,mem_product] using (mem_sdiff.mp hm).1)
    have t := h a aa b mb c mc d md
    rw [insert_eq_of_mem (show a ∈ ({b,c,d} : Finset α) from ak)] at t
    exact forced hs t
  have count : E.card + V.card = 27 := by
    have inj : Set.InjOn χ (↑(U \ V) : Set (α × α × α)) := by
      rintro ⟨b,c,d⟩ m ⟨b',c',d'⟩ n e
      have m' := (mem_sdiff.mp m).1
      have n' := (mem_sdiff.mp n).1
      simp only [U,mem_product] at m' n'
      have t (a : α) := Finset.ext_iff.mp e a
      simp only [χ,mem_insert,mem_singleton] at t
      have tb := t b
      have tc := t c
      have td := t d
      simp only [disjoint_left] at bc bd cd
      simp only [Prod.mk.injEq]
      clear t
      refine ⟨?_,?_,?_⟩ <;> grind
    unfold E
    rw [card_image_of_injOn inj,card_sdiff_add_card_eq_card vu]
    simp [U,hb,hc,hd]
  let T := W ×ˢ V
  let F := fun r : Finset α => T.filter (fun p => r ⊆ {p.1,p.2.1,p.2.2.1,p.2.2.2})
  have sub : T ⊆ (S \ E).biUnion F := by
    rintro ⟨a,b,c,d⟩ m
    have m' := m
    simp only [T,V,W,X,Y,Z,mem_product,mem_sdiff,mem_union] at m'
    obtain ⟨⟨aa,an⟩,⟨mb,bn⟩,⟨mc,cn⟩,⟨md,dn⟩⟩ := m'
    obtain ⟨r,hr,rs⟩ := h a aa b mb c mc d md
    refine mem_biUnion.mpr ⟨r,mem_sdiff.mpr ⟨hr,?_⟩,mem_filter.mpr ⟨m,rs⟩⟩
    intro er
    obtain ⟨⟨l,o,p⟩,mp,e⟩ := mem_image.mp er
    obtain ⟨k,ka,km⟩ := hit _ mp
    have l' := (mem_sdiff.mp mp).1
    have kk := rs (e ▸ km : k ∈ r)
    simp only [U,mem_product] at l'
    simp only [χ,mem_insert,mem_singleton] at km kk
    grind
  have cap : T.card ≤ (S \ E).card * 3 := by
    calc
      T.card ≤ ((S \ E).biUnion F).card := card_le_card sub
      _ ≤ ∑ r ∈ S \ E, (F r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ S \ E, 3 := by
        refine sum_le_sum fun r hr => box (hs r (mem_sdiff.mp hr).1) w x y z ?_ ?_ ?_ ?_ ?_ ?_
        · exact Disjoint.mono_left sdiff_subset disjoint_sdiff
        · exact Disjoint.mono_left sdiff_subset disjoint_sdiff
        · exact Disjoint.mono_left sdiff_subset disjoint_sdiff
        · exact bc.mono sdiff_subset sdiff_subset
        · exact bd.mono sdiff_subset sdiff_subset
        · exact cd.mono sdiff_subset sdiff_subset
      _ = _ := by simp
  have sizes : W.card + 6 = X.card + Y.card + Z.card := by
    have k := card_sdiff_add_card_inter A (B ∪ C ∪ D)
    have kb := card_sdiff_add_card_inter B A
    have kc := card_sdiff_add_card_inter C A
    have kd := card_sdiff_add_card_inter D A
    rw [inter_union_distrib_left,inter_union_distrib_left,
      card_union_of_disjoint ((disjoint_union_left.mpr ⟨bd,cd⟩).mono
        (union_subset_union inter_subset_right inter_subset_right) inter_subset_right),
      card_union_of_disjoint (bc.mono inter_subset_right inter_subset_right),
      inter_comm A B,inter_comm A C,inter_comm A D] at k
    unfold W X Y Z
    omega
  have bound := arith _ _ _ _ w x y z sizes
  have add := card_sdiff_add_card_eq_card es
  simp only [T,V,card_product] at cap count
  omega

private lemma pair_eq (a b c d : α) :
    ({a,b} : Finset α) = {c,d} ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have t := Finset.ext_iff.mp h
    have ha := t a
    have hb := t b
    have hc := t c
    have hd := t d
    simp only [mem_insert,mem_singleton] at ha hb hc hd
    grind
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · rfl
    · ext
      simp [or_comm]

private lemma extra (ha : A.card = 3) (x y : α) : ∃ a ∈ A, a ≠ x ∧ a ≠ y := by
  by_contra! k
  have h : A ⊆ {x,y} := by
    intro v hv
    simp only [mem_insert,mem_singleton]
    exact or_iff_not_imp_left.mpr (k v hv)
  have u := (card_le_card h).trans card_le_two
  omega

private lemma impossible (hs : ∀ r ∈ S, 3 ≤ r.card) (x y : α)
    (h : ∃ r ∈ S, r ⊆ {x,y}) : False := by
  obtain ⟨r,m,k⟩ := h
  have bad := (hs r m).trans ((card_le_card k).trans card_le_two)
  omega

-- For a triangle choose x in B and C, y in A and C, z in A and B.
-- Each colour is absent from the third list. Each list has another colour,
-- respectively a,b,c. The six pairs xy,xz,xa,yz,yb,zc give 18 forced rows
-- when extended by D. A row blocking the choice a,b,c,d is additional.
set_option maxHeartbeats 1200000 in
private lemma triangle (hs : ∀ r ∈ S, 3 ≤ r.card) (h : Blocks S A B C D)
    (ha : A.card = 3) (hb : B.card = 3) (hc : C.card = 3) (hd : D.card = 3)
    (ab : ¬ Disjoint A B) (ac : ¬ Disjoint A C) (bc : ¬ Disjoint B C)
    (ad : Disjoint A D) (bd : Disjoint B D) (cd : Disjoint C D) :
    19 ≤ S.card := by
  obtain ⟨x,xb,xc⟩ := not_disjoint_iff.mp bc
  obtain ⟨y,ya,yc⟩ := not_disjoint_iff.mp ac
  obtain ⟨z,za,zb⟩ := not_disjoint_iff.mp ab
  obtain ⟨d,dd⟩ := card_pos.mp (show 0 < D.card by omega)
  have no (t : α) (ta : t ∈ A) (tb : t ∈ B) (tc : t ∈ C) : False :=
    impossible hs t d (by simpa using h t ta t tb t tc d dd)
  have xa : x ∉ A := fun m => no x m xb xc
  have yb : y ∉ B := fun m => no y ya m yc
  have zc : z ∉ C := fun m => no z za zb m
  obtain ⟨a,aa,ay,az⟩ := extra ha y z
  obtain ⟨b,bb,bx,bz⟩ := extra hb x z
  obtain ⟨c,cc,cx,cy⟩ := extra hc x y
  have ax : a ≠ x := by grind
  have by' : b ≠ y := by grind
  have cz : c ≠ z := by grind
  have xy : x ≠ y := by grind
  have xz : x ≠ z := by grind
  have yz : y ≠ z := by grind
  let P : Finset (Finset α) := {{x,y},{x,z},{x,a},{y,z},{y,b},{z,c}}
  have cp : P.card = 6 := by
    simp [P,card_insert_of_not_mem,pair_eq,ax,ay,az,bx,by',bz,cx,cy,cz,xy,xz,yz,
      Ne.symm ax,Ne.symm ay,Ne.symm az,Ne.symm bx,Ne.symm by',Ne.symm bz,
      Ne.symm cx,Ne.symm cy,Ne.symm cz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  have sep : ∀ p ∈ P, ∀ v ∈ D, v ∉ p := by
    intro p mp v mv
    simp only [P,mem_insert,mem_singleton] at mp
    simp only [disjoint_left] at ad bd cd
    rcases mp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [mem_insert,mem_singleton] <;> grind
  let E := (P ×ˢ D).image (fun e => insert e.2 e.1)
  have count : E.card = 18 := by
    unfold E
    rw [card_image_of_injOn,card_product,cp,hd]
    rintro ⟨p,u⟩ m ⟨q,v⟩ n e
    obtain ⟨pm,um⟩ := mem_product.mp m
    obtain ⟨qm,vm⟩ := mem_product.mp n
    change insert u p = insert v q at e
    have ueq : u = v := (mem_insert.mp (e ▸ mem_insert_self u p :
      u ∈ insert v q)).resolve_right (sep q qm u um)
    subst v
    have ee := congrArg (fun s : Finset α => s.erase u) e
    simp only [erase_insert (sep p pm u um),erase_insert (sep q qm u um)] at ee
    rw [ee]
  have es : E ⊆ S := by
    intro r hr
    obtain ⟨⟨p,v⟩,m,rfl⟩ := mem_image.mp hr
    obtain ⟨mp,mv⟩ := mem_product.mp m
    change p ∈ P at mp
    simp only [P,mem_insert,mem_singleton] at mp
    have fx (u : α) (mu : u ∈ A) : ({v,x,u} : Finset α) ∈ S := by
      have t := h u mu x xb x xc v mv
      apply forced hs
      rwa [show ({u,x,x,v} : Finset α) = {v,x,u} by ext; simp; grind] at t
    have fy (u : α) (mu : u ∈ B) : ({v,y,u} : Finset α) ∈ S := by
      have t := h y ya u mu y yc v mv
      apply forced hs
      rwa [show ({y,u,y,v} : Finset α) = {v,y,u} by ext; simp; grind] at t
    rcases mp with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fx y ya
    · exact fx z za
    · exact fx a aa
    · exact fy z zb
    · exact fy b bb
    · have t := h z za z zb c cc v mv
      apply forced hs
      rwa [show ({z,z,c,v} : Finset α) = {v,z,c} by ext; simp; grind] at t
  obtain ⟨r,rs,sub⟩ := h a aa b bb c cc d dd
  have ne : r ∉ E := by
    intro er
    obtain ⟨⟨p,v⟩,m,e⟩ := mem_image.mp er
    have mp : p ∈ P := (mem_product.mp m).1
    have key : x ∈ r ∨ y ∈ r ∨ z ∈ r := by
      rw [← e]
      simp only [P,mem_insert,mem_singleton] at mp
      rcases mp with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    simp only [disjoint_left] at ad bd cd
    rcases key with k | k | k <;> have t := sub k <;>
      simp only [mem_insert,mem_singleton] at t <;> grind
  have hle := card_le_card (insert_subset rs es)
  rw [card_insert_of_not_mem ne,count] at hle
  exact hle

private lemma Blocks.ab (h : Blocks S A B C D) : Blocks S B A C D := by
  intro b mb a ma c mc d md
  rw [insert_comm b a]
  exact h a ma b mb c mc d md

private lemma Blocks.bc (h : Blocks S A B C D) : Blocks S A C B D := by
  intro a ma c mc b mb d md
  rw [insert_comm c b]
  exact h a ma b mb c mc d md

private lemma Blocks.cd (h : Blocks S A B C D) : Blocks S A B D C := by
  intro a ma b mb d md c mc
  rw [show ({d,c} : Finset α) = {c,d} by ext; simp [or_comm]]
  exact h a ma b mb c mc d md

-- If two disjoint pairs of positions shared colours, two colours would
-- suffice for all four positions.
private lemma matching (hs : ∀ r ∈ S, 3 ≤ r.card) (h : Blocks S A B C D) :
    Disjoint A B ∨ Disjoint C D := by
  by_contra! h'
  obtain ⟨x,xa,xb⟩ := not_disjoint_iff.mp h'.1
  obtain ⟨y,yc,yd⟩ := not_disjoint_iff.mp h'.2
  exact impossible hs x y (by simpa using h x xa x xb y yc y yd)

-- For each perfect matching at least one pair of lists is disjoint.
-- The eight combinations leave either three pairwise disjoint leaves or
-- an isolated list. In the latter case test the remaining three pairs.
private lemma lower (hs : ∀ r ∈ S, 3 ≤ r.card) (h : Blocks S A B C D)
    (ha : A.card = 3) (hb : B.card = 3) (hc : C.card = 3) (hd : D.card = 3) :
    19 ≤ S.card := by
  have p := matching hs h
  have q := matching hs h.bc
  have u := matching hs h.cd.bc
  have sA := star hs h ha hb hc hd
  have sB := star hs h.ab hb ha hc hd
  have sC := star hs h.bc.ab hc ha hb hd
  have sD := star hs h.cd.bc.ab hd ha hb hc
  have tA := triangle hs h.ab.bc.cd hb hc hd ha
  have tB := triangle hs h.bc.cd ha hc hd hb
  have tC := triangle hs h.cd ha hb hd hc
  have tD := triangle hs h ha hb hc hd
  rw [disjoint_comm (a := B) (b := A),disjoint_comm (a := C) (b := A),
    disjoint_comm (a := D) (b := A)] at tA
  rw [disjoint_comm (a := C) (b := B),disjoint_comm (a := D) (b := B)] at tB
  rw [disjoint_comm (a := D) (b := C)] at tC
  rcases p with ab | cd <;> rcases q with ac | bd <;> rcases u with ad | bc
  · by_cases bc : Disjoint B C
    · exact sD ab ac bc
    by_cases bd : Disjoint B D
    · exact sC ab ad bd
    by_cases cd : Disjoint C D
    · exact sB ac ad cd
    exact tA bc bd cd ab ac ad
  · exact sD ab ac bc
  · exact sC ab ad bd
  · by_cases ac : Disjoint A C
    · exact sD ab ac bc
    by_cases ad : Disjoint A D
    · exact sC ab ad bd
    by_cases cd : Disjoint C D
    · exact sA bc bd cd
    exact tB ac ad cd ab bc bd
  · exact sB ac ad cd
  · by_cases ab : Disjoint A B
    · exact sD ab ac bc
    by_cases ad : Disjoint A D
    · exact sB ac ad cd
    by_cases bd : Disjoint B D
    · exact sA bc bd cd
    exact tC ab ad bd ac bc cd
  · by_cases ab : Disjoint A B
    · exact sC ab ad bd
    by_cases ac : Disjoint A C
    · exact sB ac ad cd
    by_cases bc : Disjoint B C
    · exact sA bc bd cd
    exact tD ab ac bc ad bd cd
  · exact sA bc bd cd

/-- For every smaller right side even ordinary list colouring succeeds. -/
theorem choosable_small (n : ℕ) (hn : n ≤ 18) : Choosable n := by
  classical
  intro β L R hL hR
  obtain ⟨A,al,ha⟩ := exists_subset_card_eq (hL 0)
  obtain ⟨B,bl,hb⟩ := exists_subset_card_eq (hL 1)
  obtain ⟨C,cl,hc⟩ := exists_subset_card_eq (hL 2)
  obtain ⟨D,dl,hd⟩ := exists_subset_card_eq (hL 3)
  let S := univ.image R
  have hs : ∀ r ∈ S, 3 ≤ r.card := by
    intro r hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact hR j
  have good : ¬ Blocks S A B C D := by
    intro h
    have low := lower hs h ha hb hc hd
    have high : S.card ≤ n := card_image_le.trans (by simp)
    omega
  unfold Blocks at good
  push_neg at good
  obtain ⟨a,ma,b,mb,c,mc,d,md,ok⟩ := good
  have ext : ∀ j, ∃ v ∈ R j, v ∉ ({a,b,c,d} : Finset β) := by
    intro j
    by_contra! k
    exact ok (R j) (mem_image_of_mem R (mem_univ j)) (fun _ hv => k _ hv)
  choose g mg avoid using ext
  refine ⟨![a,b,c,d],g,?_,mg,?_⟩
  · simpa [Fin.forall_fin_succ] using
      (show a ∈ L 0 ∧ b ∈ L 1 ∧ c ∈ L 2 ∧ d ∈ L 3 from
        ⟨al ma,bl mb,cl mc,dl md⟩)
  · intro i j e
    apply avoid j
    rw [← e]
    exact (show ∀ k : Fin 4, ![a,b,c,d] k ∈ ({a,b,c,d} : Finset β) by
      simp [Fin.forall_fin_succ]) i

theorem choosable_18 : Choosable 18 := choosable_small 18 le_rfl
theorem adaptable_18 : Adaptable 18 := choosable_18.adaptable

theorem adaptable_threshold (n : ℕ) : Adaptable n ↔ n ≤ 18 := by
  refine ⟨fun h => ?_, fun hn => (choosable_small n hn).adaptable⟩
  by_contra! hn
  let ρ : Fin n → Fin 19 := fun j => if hj : j.val < 19 then ⟨j.val,hj⟩ else 0
  obtain ⟨f,g,hf,hg,ok⟩ := h ℕ left (fun j => (rows (ρ j)).1) (fun j => (rows (ρ j)).2)
    (fun i => (list_sizes.1 i).ge) (fun j => (list_sizes.2 (ρ j)).ge)
  obtain ⟨j,hj⟩ := cover f hf
  let k : Fin n := ⟨j.val,by omega⟩
  have e : ρ k = j := by simp [ρ,k,j.isLt]
  have mem : g k ∈ (rows j).1 := by rw [← e]; exact hg k
  obtain ⟨i,hi⟩ := hj (g k) mem
  exact ok i k (by rw [e]; exact hi)

theorem choosable_threshold (n : ℕ) : Choosable n ↔ n ≤ 18 :=
  ⟨fun h => (adaptable_threshold n).mp h.adaptable, choosable_small n⟩

#print axioms adaptable_threshold
#print axioms choosable_threshold

end RowCovers
