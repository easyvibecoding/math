import OrthogonalEmbeddability
import Mathlib.Data.Matroid.Rank.ENat
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MatroidOrthogonality

open OrthogonalEmbeddability Matrix
open scoped Matrix
open Set

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- A finite explicit list of bases for a valid simple rank-three matroid on
the full input ground set. Validity certifies the input semantics. The
constructed line list uses only the finite basis data. -/
structure BasisTable (P : Type*) [Fintype P] [DecidableEq P] where
  bases : Finset (Finset P)
  model : Matroid P
  full : model.E = Set.univ
  rank : model.eRank = 3
  encoding : ∀ b : Finset P, b ∈ bases ↔ model.IsBase (b : Set P)
  simple : ∀ p q : P, p ≠ q → model.Indep {p, q}

def pairFlat (bases : Finset (Finset P)) (p q : P) : Finset P :=
  Finset.univ.filter fun r => r = p ∨ r = q ∨ ({r,p,q} : Finset P) ∉ bases

def lines (bases : Finset (Finset P)) : Finset (Finset P) :=
  ((Finset.univ : Finset (P × P)).filter (fun a => a.1 ≠ a.2)).image
    (fun a => pairFlat bases a.1 a.2)

abbrev Line (bases : Finset (Finset P)) := {l // l ∈ lines bases}

def incident {bases : Finset (Finset P)} (p : P) (l : Line bases) : Prop := p ∈ l.val

instance {bases : Finset (Finset P)} (p : P) (l : Line bases) : Decidable (incident p l) :=
  inferInstanceAs (Decidable (p ∈ l.val))

def graph (bases : Finset (Finset P)) : SimpleGraph (P ⊕ Line bases) :=
  incidenceGraph (incident (bases := bases))

theorem triple_basis (T : BasisTable P) {p q r : P} (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) :
    ({r,p,q} : Finset P) ∈ T.bases ↔ T.model.Indep {r,p,q} := by
  rw [T.encoding]
  simp only [Finset.coe_insert, Finset.coe_singleton]
  constructor
  · exact Matroid.IsBase.indep
  · intro independent
    obtain ⟨B, hB, incl⟩ := independent.exists_isBase_superset
    have same : ({r,p,q} : Set P) = B := by
      have hBnum := hB.encard_eq_eRank.trans T.rank
      apply (Set.toFinite _).eq_of_subset_of_encard_le incl
      rw [hBnum, Set.encard_insert_of_not_mem (by simp [rp,rq]), Set.encard_pair pq]
      decide
    rwa [same]

theorem flat_eq_closure (T : BasisTable P) {p q : P} (pq : p ≠ q) :
    (pairFlat T.bases p q : Set P) = T.model.closure {p,q} := by
  ext r
  rw [(T.simple p q pq).mem_closure_iff']
  by_cases rp : r = p
  · simp [pairFlat, rp, T.full]
  by_cases rq : r = q
  · simp [pairFlat, rq, T.full]
  · simp [pairFlat, rp, rq, T.full, triple_basis T pq rp rq]

private theorem line_source {bases : Finset (Finset P)} (l : Line bases) :
    ∃ p q : P, p ≠ q ∧ pairFlat bases p q = l.val := by
  obtain ⟨⟨p,q⟩, h, eq⟩ := Finset.mem_image.mp l.property
  exact ⟨p,q,(Finset.mem_filter.mp h).2,eq⟩

private def join (bases : Finset (Finset P)) (p q : P) (pq : p ≠ q) : Line bases :=
  ⟨pairFlat bases p q, Finset.mem_image.mpr ⟨(p,q), by simp [pq], rfl⟩⟩

private theorem inner_pair_same_line (T : BasisTable P) {p q : P}
    (pq : p ≠ q) {l : Line T.bases} (pl : incident p l) (ql : incident q l) :
    l.val = pairFlat T.bases p q := by
  obtain ⟨u,v,uv,flat⟩ := line_source l
  have sub : ({p,q} : Set P) ⊆ T.model.closure {u,v} := by
    rw [← flat_eq_closure T uv, flat]
    exact Set.insert_subset_iff.mpr ⟨pl, Set.singleton_subset_iff.mpr ql⟩
  have uvBasis := (T.simple u v uv).isBasis_closure
  obtain ⟨J,hJ,pqJ⟩ := (T.simple p q pq).subset_isBasis_of_subset sub (Matroid.closure_subset_ground ..)
  have count : J.encard = ({p,q} : Set P).encard := by
    rw [hJ.encard_eq_eRk, ← uvBasis.encard_eq_eRk, Set.encard_pair uv, Set.encard_pair pq]
  have eq : ({p,q} : Set P) = J := (Set.toFinite _).eq_of_subset_of_encard_le pqJ count.le
  have closures : T.model.closure {p,q} = T.model.closure {u,v} := by
    rw [eq,hJ.closure_eq_closure,Matroid.closure_closure]
  apply Finset.coe_injective
  rw [← flat, flat_eq_closure T pq, flat_eq_closure T uv, closures]

theorem line_system (T : BasisTable P) : LineSystem (incident (bases := T.bases)) where
  joins p q pq := ⟨join T.bases p q pq, by simp [join, incident, pairFlat], by simp [join, incident, pairFlat]⟩
  has_two_points l := by
    obtain ⟨p,q,pq,h⟩ := line_source l
    exact ⟨p,q,pq,by simp [incident, ← h, pairFlat],by simp [incident, ← h, pairFlat]⟩
  unique_join p q l m pq pl ql pm qm := Subtype.ext
    ((inner_pair_same_line T pq pl ql).trans (inner_pair_same_line T pq pm qm).symm)

/-- Field representations of a simple rank-three basis list, using its
three-row determinants as the maximal minors. -/
def Represents {K : Type*} [Field K] (bases : Finset (Finset P)) (v : P → VecOver K) : Prop :=
  (∀ p, v p ≠ 0) ∧ RayInjective v ∧
  ∀ p q r, p ≠ q → r ≠ p → r ≠ q →
    (Matrix.det ![v r, v p, v q] ≠ 0 ↔ ({r,p,q} : Finset P) ∈ bases)

theorem represents_iff_triples {K : Type*} [Field K] (T : BasisTable P) (v : P → VecOver K) :
    Represents T.bases v ↔ RealizesTriples (incident (bases := T.bases)) v := by
  have each (p q r : P) (pq : p ≠ q) :
      (∃ l : Line T.bases, incident p l ∧ incident q l ∧ incident r l) ↔ r ∈ pairFlat T.bases p q := by
    constructor
    · rintro ⟨l,pl,ql,rl⟩
      rw [← inner_pair_same_line T pq pl ql]
      exact rl
    · intro h
      obtain ⟨l,pl,ql⟩ := (line_system T).joins p q pq
      refine ⟨l,pl,ql,?_⟩
      rw [incident, inner_pair_same_line T pq pl ql]
      exact h
  constructor
  · rintro ⟨nonzero,inj,rep⟩
    refine ⟨nonzero,inj,fun p q r pq => ?_⟩
    rw [each p q r pq, triple_product_eq_det]
    by_cases rp : r = p
    · subst r
      rw [← triple_product_eq_det, dot_self_cross]
      simp [pairFlat]
    by_cases rq : r = q
    · subst r
      rw [← triple_product_eq_det, dot_cross_self]
      simp [pairFlat]
    · simpa [pairFlat,rp,rq] using not_congr (rep p q r pq rp rq)
  · rintro ⟨nonzero,inj,rep⟩
    refine ⟨nonzero,inj,fun p q r pq rp rq => ?_⟩
    have h := rep p q r pq
    rw [each p q r pq, triple_product_eq_det] at h
    simpa [pairFlat,rp,rq] using not_congr h

theorem basis_iff_embeddable {K : Type*} [Field K] [Infinite K] (T : BasisTable P) :
    (∃ v : P → VecOver K, Represents T.bases v) ↔
      ∃ w : P ⊕ Line T.bases → VecOver K, IsEmbedding (graph T.bases) w := by
  exact (exists_congr (represents_iff_triples T)).trans
    (embeddability_iff_triple_realization _ (line_system T)).symm

theorem basis_iff_faithfully_embeddable {K : Type*} [Field K] [Infinite K] (T : BasisTable P) :
    (∃ v : P → VecOver K, Represents T.bases v) ↔
      ∃ w : P ⊕ Line T.bases → VecOver K, IsEmbedding (graph T.bases) w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ (graph T.bases).Adj a b) := by
  exact (exists_congr (represents_iff_triples T)).trans
    (faithful_embeddability_iff_triple_realization _ (line_system T)).symm

theorem connected (T : BasisTable P) : (graph T.bases).Connected := by
  let G := graph T.bases
  obtain ⟨b,hb⟩ := T.model.exists_isBase
  have count : b.encard = 3 := hb.encard_eq_eRank.trans T.rank
  have bn : b.Nonempty := by
    by_contra! h
    simp [h] at count
  obtain ⟨r,_⟩ := bn
  apply (SimpleGraph.connected_iff_exists_forall_reachable G).mpr
  have points (p : P) : G.Reachable (.inl r) (.inl p) := by
    by_cases h : r = p
    · subst p
      exact ⟨.nil⟩
    obtain ⟨l,rl,pl⟩ := (line_system T).joins r p h
    have e₁ : G.Adj (.inl r) (.inr l) := rl
    have e₂ : G.Adj (.inr l) (.inl p) := pl
    exact ⟨.cons e₁ (.cons e₂ .nil)⟩
  refine ⟨.inl r, ?_⟩
  rintro (p | l)
  · exact points p
  · obtain ⟨p,_,_,pl,_⟩ := (line_system T).has_two_points l
    exact (points p).trans (SimpleGraph.Adj.reachable (G := G) pl)

theorem bipartite (bases : Finset (Finset P)) :
    (graph bases).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  refine ⟨?_, ?_⟩
  · simp [Set.disjoint_left]
  · rintro (p | l) (q | m) edge
    · exact False.elim edge
    · exact Or.inl ⟨⟨p,rfl⟩,⟨m,rfl⟩⟩
    · exact Or.inr ⟨⟨l,rfl⟩,⟨q,rfl⟩⟩
    · exact False.elim edge

/-- A four-cycle must repeat a point or repeat a line. -/
theorem no_four_cycle (T : BasisTable P) (a b c d : P ⊕ Line T.bases)
    (ab : (graph T.bases).Adj a b) (bc : (graph T.bases).Adj b c)
    (cd : (graph T.bases).Adj c d) (da : (graph T.bases).Adj d a) : a = c ∨ b = d := by
  rcases a with p | l <;> rcases b with q | m <;> rcases c with r | j <;> rcases d with s | k
  all_goals first | (exfalso; exact ab) | (exfalso; exact bc) | (exfalso; exact cd) | skip
  · by_cases eq : p = r
    · exact Or.inl (congrArg Sum.inl eq)
    · exact Or.inr (congrArg Sum.inr ((line_system T).unique_join p r m k eq ab bc da cd))
  · by_cases eq : q = s
    · exact Or.inr (congrArg Sum.inl eq)
    · exact Or.inl (congrArg Sum.inr ((line_system T).unique_join q s l j eq ab da bc cd))

private theorem point_other_than (T : BasisTable P) (p : P) : ∃ q : P, q ≠ p := by
  obtain ⟨B, hB⟩ := T.model.exists_isBase
  have count : B.encard = 3 := hB.encard_eq_eRank.trans T.rank
  have notSub : ¬ B ⊆ ({p} : Set P) := by
    intro h
    have cards := Set.encard_le_encard h
    rw [count, Set.encard_singleton] at cards
    norm_num at cards
  obtain ⟨q, _, hq⟩ := Set.not_subset.mp notSub
  exact ⟨q, by simpa using hq⟩

private theorem point_outside_line (T : BasisTable P) (l : Line T.bases) :
    ∃ r, ¬ incident r l := by
  obtain ⟨p,q,pq,hl⟩ := line_source l
  obtain ⟨B, hB, sub⟩ := (T.simple p q pq).exists_isBase_superset
  have count : B.encard = 3 := hB.encard_eq_eRank.trans T.rank
  have notSub : ¬ B ⊆ ({p,q} : Set P) := by
    intro h
    have cards := Set.encard_le_encard h
    rw [count, Set.encard_pair pq] at cards
    norm_num at cards
  obtain ⟨r, hr, different⟩ := Set.not_subset.mp notSub
  have rp : r ≠ p := fun eq => different (by simp [eq])
  have rq : r ≠ q := fun eq => different (by simp [eq])
  have independent : T.model.Indep {r,p,q} :=
    hB.indep.subset (Set.insert_subset_iff.mpr ⟨hr,sub⟩)
  refine ⟨r, ?_⟩
  simp [incident, ← hl, pairFlat, rp, rq, (triple_basis T pq rp rq).mpr independent]

/-- Every vertex of the matroid incidence graph has two distinct neighbors. -/
theorem two_neighbors (T : BasisTable P) (a : P ⊕ Line T.bases) :
    ∃ b c, b ≠ c ∧ (graph T.bases).Adj a b ∧ (graph T.bases).Adj a c := by
  rcases a with p | l
  · obtain ⟨q, hq⟩ := point_other_than T p
    obtain ⟨l, pl, _⟩ := (line_system T).joins p q hq.symm
    obtain ⟨r, outside⟩ := point_outside_line T l
    have pr : p ≠ r := fun eq => outside (eq ▸ pl)
    obtain ⟨m, pm, rm⟩ := (line_system T).joins p r pr
    exact ⟨.inr l, .inr m, fun eq => outside ((Sum.inr.inj eq).symm ▸ rm), pl, pm⟩
  · obtain ⟨p,q,pq,pl,ql⟩ := (line_system T).has_two_points l
    exact ⟨.inl p, .inl q, fun eq => pq (Sum.inl.inj eq), pl, ql⟩

private theorem distinct_nonneighbor (T : BasisTable P) (a : P ⊕ Line T.bases) :
    ∃ b, a ≠ b ∧ ¬ (graph T.bases).Adj a b := by
  rcases a with p | l
  · obtain ⟨q, hq⟩ := point_other_than T p
    exact ⟨.inl q, fun eq => hq (Sum.inl.inj eq).symm, fun adj => adj⟩
  · obtain ⟨r, outside⟩ := point_outside_line T l
    obtain ⟨q, hq⟩ := point_other_than T r
    obtain ⟨m, rm, _⟩ := (line_system T).joins r q hq.symm
    exact ⟨.inr m, fun eq => outside ((Sum.inr.inj eq).symm ▸ rm), fun adj => adj⟩

/-- On these incidence graphs an assignment realizing exactly the adjacencies
automatically uses nonzero vectors on distinct projective directions. -/
theorem faithful_assignment_is_embedding (T : BasisTable P) (v : P ⊕ Line T.bases → Vec)
    (faithful : ∀ a b, a ≠ b → (v a ⬝ᵥ v b = 0 ↔ (graph T.bases).Adj a b)) :
    IsEmbedding (graph T.bases) v := by
  let G := graph T.bases
  have nonzero (a : P ⊕ Line T.bases) : v a ≠ 0 := by
    obtain ⟨b, ne, nonedge⟩ := distinct_nonneighbor T a
    intro zero
    exact nonedge ((faithful a b ne).mp (by rw [zero, zero_dotProduct]))
  refine ⟨nonzero, ?_, fun a b ab => (faithful a b (G.ne_of_adj ab)).mpr ab⟩
  intro a b ne parallel
  obtain ⟨c, eq⟩ := (cross_zero_iff_multiple (nonzero a)).mp parallel
  have cn : c ≠ 0 := fun zero => nonzero b (by simp [eq, zero])
  have notAdj : ¬ G.Adj a b := by
    intro edge
    have hb := (faithful a b ne).mpr edge
    have dot : v a ⬝ᵥ v a = 0 := by simpa [eq, dotProduct_smul, cn] using hb
    exact nonzero a (dotProduct_self_eq_zero.mp dot)
  have same (x : P ⊕ Line T.bases) : G.Adj a x ↔ G.Adj b x := by
    by_cases ax : a = x
    · subst x
      simp [G.adj_comm b a, notAdj]
    by_cases bx : b = x
    · subst x
      simp [notAdj]
    rw [← faithful a x ax, ← faithful b x bx]
    simp [eq, smul_dotProduct, cn]
  obtain ⟨x,y,xy,ax,ay⟩ := two_neighbors T a
  have bx := (same x).mp ax
  have by' := (same y).mp ay
  exact (no_four_cycle T a x b y ax bx.symm by' ay.symm).elim ne xy

theorem basis_iff_faithful_vectors (T : BasisTable P) :
    (∃ v : P → Vec, Represents T.bases v) ↔
      ∃ v : P ⊕ Line T.bases → Vec,
        ∀ a b, a ≠ b → (v a ⬝ᵥ v b = 0 ↔ (graph T.bases).Adj a b) := by
  rw [basis_iff_faithfully_embeddable]
  exact ⟨fun ⟨v,_,h⟩ => ⟨v,h⟩,
    fun ⟨v,h⟩ => ⟨v, faithful_assignment_is_embedding T v h, h⟩⟩

def incidences (bases : Finset (Finset P)) : Finset (P × Line bases) :=
  Finset.univ.filter (fun e => incident e.1 e.2)

theorem size (T : BasisTable P) :
    Fintype.card (P ⊕ Line T.bases) ≤ Fintype.card P + Fintype.card P ^ 2 ∧
    (incidences T.bases).card ≤ Fintype.card P ^ 2 := by
  have count : (lines T.bases).card ≤ Fintype.card P ^ 2 := by
    refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
    simp [Fintype.card_prod, pow_two]
  classical
  constructor
  · simpa [Fintype.card_sum, Fintype.card_coe] using Nat.add_le_add_left count (Fintype.card P)
  · have other (e : {e // e ∈ incidences T.bases}) : ∃ q : P, q ≠ e.val.1 ∧ incident q e.val.2 := by
      obtain ⟨a,b,ab,al,bl⟩ := (line_system T).has_two_points e.val.2
      by_cases h : a = e.val.1
      · exact ⟨b, by rwa [← h, ne_comm], bl⟩
      · exact ⟨a, h, al⟩
    choose bystander different reaches using other
    let f : {e // e ∈ incidences T.bases} → P × P := fun e => (e.val.1,bystander e)
    have injective : Function.Injective f := by
      intro a b same
      have points : a.val.1 = b.val.1 := by
        change (f a).1 = (f b).1
        rw [same]
      have peers : bystander a = bystander b := by
        change (f a).2 = (f b).2
        rw [same]
      have ar := (Finset.mem_filter.mp a.property).2
      have br := (Finset.mem_filter.mp b.property).2
      have line := (line_system T).unique_join a.val.1 (bystander a) a.val.2 b.val.2
        (different a).symm ar (reaches a) (points.symm ▸ br) (peers.symm ▸ reaches b)
      exact Subtype.ext (Prod.ext points line)
    simpa [Fintype.card_coe, Fintype.card_prod, pow_two] using Fintype.card_le_of_injective f injective

/-- Agreement on every finite subfamily of the ground set. An injective
indexing lets the matroid side use its subset and the vector side its
linear independence over the reals. -/
def RepresentsIndependence (T : BasisTable P) (v : P → Vec) : Prop :=
  ∀ (k : ℕ) (p : Fin k → P), Function.Injective p →
    (LinearIndependent ℝ (v ∘ p) ↔ T.model.Indep (Set.range p))

private theorem linearIndependent_three (a b c : Vec) :
    LinearIndependent ℝ (![a,b,c] : Fin 3 → Vec) ↔ Matrix.det ![a,b,c] ≠ 0 :=
  Matrix.linearIndependent_rows_iff_isUnit.trans
    ((Matrix.isUnit_iff_isUnit_det _).trans isUnit_iff_ne_zero)

private theorem some_other (T : BasisTable P) (p : P) : ∃ q : P, p ≠ q := by
  by_contra! same
  obtain ⟨B,hB⟩ := T.model.exists_isBase
  have b := hB.encard_eq_eRank.trans T.rank
  have sub : B ⊆ {p} := fun q _ => Set.mem_singleton_iff.mpr (same q).symm
  have hc := Set.encard_mono sub
  simp [b] at hc

@[local simp] theorem matroid_vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

theorem representation_iff_independence (T : BasisTable P) (v : P → Vec) :
    Represents T.bases v ↔ RepresentsIndependence T v := by
  constructor
  · rintro ⟨nonzero,inj,rep⟩ k p pi
    by_cases small : k ≤ 3
    · interval_cases k
      · simp [linearIndependent_empty_type, T.model.empty_indep]
      · have same : Set.range p = {p 0} := by simp [Set.range_unique, Fin.default_eq_zero]
        have ⟨q, neq⟩ := some_other T (p 0)
        have ind : T.model.Indep {p 0} :=
          (T.simple (p 0) q neq).subset (by simp)
        rw [linearIndependent_unique_iff, same]
        simpa [ind] using nonzero (p 0)
      · have q : p 0 ≠ p 1 := fun h => Fin.zero_ne_one (pi h)
        have vp : v ∘ p = ![v (p 0),v (p 1)] := by funext i; fin_cases i <;> rfl
        have rr : Set.range p = {p 0,p 1} := by
          have tuple : p = ![p 0,p 1] := by funext i; fin_cases i <;> rfl
          conv_lhs => rw [tuple]
          exact Matrix.range_cons_cons_empty _ _ _
        rw [vp,rr,← crossProduct_ne_zero_iff_linearIndependent]
        exact iff_of_true (inj _ _ q) (T.simple _ _ q)
      · have pp : p 1 ≠ p 2 := fun h => (by decide : (1 : Fin 3) ≠ 2) (pi h)
        have rp : p 0 ≠ p 1 := fun h => Fin.zero_ne_one (pi h)
        have rq : p 0 ≠ p 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (pi h)
        have vp : v ∘ p = ![v (p 0),v (p 1),v (p 2)] := by funext i; fin_cases i <;> rfl
        have rr : Set.range p = {p 0,p 1,p 2} := by
          have tuple : p = ![p 0,p 1,p 2] := by funext i; fin_cases i <;> rfl
          conv_lhs => rw [tuple]
          rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
        rw [vp,rr,linearIndependent_three,← triple_basis T pp rp rq]
        exact rep (p 1) (p 2) (p 0) pp rp rq
    · apply iff_of_false
      · intro linear
        have bound := linear.fintype_card_le_finrank
        exact small (by simpa using bound)
      · intro independent
        have bound := independent.encard_le_eRank
        have count : (Set.range p).encard = k := by
          rw [← Set.image_univ, pi.encard_image]
          rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        rw [T.rank, count] at bound
        exact small (by exact_mod_cast bound)
  · intro all
    refine ⟨?_, ?_, ?_⟩
    · intro p
      obtain ⟨q,pq⟩ := some_other T p
      have singleton : T.model.Indep {p} := (T.simple p q pq).subset (by simp)
      have h := all 1 (fun _ => p) (fun _ _ _ => Subsingleton.elim ..)
      simpa [linearIndependent_unique_iff, Set.range_const, singleton] using h
    · intro p q pq
      let f : Fin 2 → P := ![p,q]
      have inj : Function.Injective f := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [f, ne_comm]
      have rr : Set.range f = {p,q} := Matrix.range_cons_cons_empty _ _ _
      have eq : v ∘ f = ![v p,v q] := by funext i; fin_cases i <;> rfl
      rw [crossProduct_ne_zero_iff_linearIndependent, ← eq, all 2 f inj, rr]
      exact T.simple p q pq
    · intro p q r pq rp rq
      let f : Fin 3 → P := ![r,p,q]
      have inj : Function.Injective f := by
        intro i j h
        fin_cases i <;> fin_cases j <;> simp_all [f, ne_comm]
      have rr : Set.range f = {r,p,q} := by
        change Set.range (![r,p,q] : Fin 3 → P) = _
        rw [Matrix.range_cons, Matrix.range_cons_cons_empty, Set.singleton_union]
      have eq : v ∘ f = ![v r,v p,v q] := by funext i; fin_cases i <;> rfl
      rw [← linearIndependent_three, ← eq, all 3 f inj, rr, triple_basis T pq rp rq]

theorem independence_iff_embeddable (T : BasisTable P) :
    (∃ v, RepresentsIndependence T v) ↔ ∃ w : P ⊕ Line T.bases → Vec, IsEmbedding (graph T.bases) w :=
  (exists_congr fun v => (representation_iff_independence T v).symm).trans (basis_iff_embeddable T)

theorem independence_iff_faithfully_embeddable (T : BasisTable P) :
    (∃ v, RepresentsIndependence T v) ↔ ∃ w : P ⊕ Line T.bases → Vec, IsEmbedding (graph T.bases) w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ (graph T.bases).Adj a b) :=
  (exists_congr fun v => (representation_iff_independence T v).symm).trans
    (basis_iff_faithfully_embeddable T)


end MatroidOrthogonality

#print axioms MatroidOrthogonality.basis_iff_embeddable
#print axioms MatroidOrthogonality.basis_iff_faithfully_embeddable
#print axioms MatroidOrthogonality.size
