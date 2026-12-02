import OrthogonalGuards
import SparseEditReduction
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Counterexamples to two implications in Dawar and Shah (LICS 2026)

The constructions use Definition 5.2 and the product and consistency gadgets
of Section 6.1, DOI 10.4230/LIPIcs.LICS.2026.37.
-/

namespace DawarShahCounterexamples

open Matrix OrthogonalEmbeddability OrthogonalGuards
open scoped BigOperators Matrix

section CKE

variable {U W : Type*} [DecidableEq U] [DecidableEq W]

/-- The two terminal labels of a consistency gadget form an unordered pair. -/
abbrev TerminalPair (W : Type*) := {s : Finset W // s.card = 2}

abbrev CKEVertex (U W : Type*) := (U × W) ⊕ (U × TerminalPair W × Bool)

abbrev productVertex (u : U) (i : W) : CKEVertex U W := .inl (u, i)

abbrev gadgetVertex (u : U) (p : TerminalPair W) (b : Bool) : CKEVertex U W :=
  .inr (u, p, b)

private def baseVertex : CKEVertex U W → U
  | .inl (u, _) => u
  | .inr (u, _, _) => u

/-- Take the categorical product, then add two adjacent fresh vertices for
each base vertex and terminal pair. Both fresh vertices meet both terminals. -/
def cke (G : SimpleGraph U) (H : SimpleGraph W) : SimpleGraph (CKEVertex U W) where
  Adj
    | .inl (u, i), .inl (v, j) => G.Adj u v ∧ H.Adj i j
    | .inl (u, i), .inr (v, p, _) => u = v ∧ i ∈ p.val
    | .inr (u, p, _), .inl (v, j) => u = v ∧ j ∈ p.val
    | .inr (u, p, b), .inr (v, q, c) => u = v ∧ p = q ∧ b ≠ c
  symm := by
    intro x y h
    rcases x with ⟨u, i⟩ | ⟨u, p, b⟩ <;> rcases y with ⟨v, j⟩ | ⟨v, q, c⟩
    · exact ⟨G.symm h.1, H.symm h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2.1.symm, Ne.symm h.2.2⟩
  loopless := by
    rintro (⟨u, i⟩ | ⟨u, p, b⟩) h
    · exact G.loopless u h.1
    · exact h.2.2 rfl

variable {G : SimpleGraph U} {H : SimpleGraph W}

omit [DecidableEq W] in
/-- The base projection preserves clique size on cliques of product vertices. -/
private theorem project_product_clique {s : Finset (CKEVertex U W)}
    (hs : (cke G H).IsClique (s : Set (CKEVertex U W)))
    (hp : ∀ u p b, gadgetVertex u p b ∉ s) :
    G.IsClique (s.image baseVertex : Finset U) ∧ Set.InjOn baseVertex (s : Set (CKEVertex U W)) := by
  have adjacent {a b : CKEVertex U W} (ha : a ∈ s) (hb : b ∈ s) (hne : a ≠ b) :
      G.Adj (baseVertex a) (baseVertex b) := by
    have hab := hs ha hb hne
    rcases a with ⟨u, i⟩ | ⟨u, p, bit⟩
    · rcases b with ⟨v, j⟩ | ⟨v, q, bit⟩
      · exact hab.1
      · exact (hp v q bit hb).elim
    · exact (hp u p bit ha).elim
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact adjacent ha hb (fun h => huv (congrArg baseVertex h))
  · intro a ha b hb heq
    by_contra hne
    exact (adjacent ha hb hne).ne heq

/-- A clique through a gadget vertex is contained in one of the gadget triangles. -/
private theorem clique_in_gadget {s : Finset (CKEVertex U W)}
    (hs : (cke G H).IsClique (s : Set (CKEVertex U W)))
    {u : U} {p : TerminalPair W} {b : Bool} (ha : gadgetVertex u p b ∈ s) :
    ∃ i ∈ p.val, s ⊆ {productVertex u i, gadgetVertex u p false, gadgetVertex u p true} := by
  have aux_labels {v : U} {q : TerminalPair W} {d : Bool}
      (hv : gadgetVertex v q d ∈ s) : u = v ∧ p = q := by
    by_cases heq : gadgetVertex u p b = gadgetVertex v q d
    · injection heq with eq
      exact ⟨congrArg Prod.fst eq, congrArg (fun x : U × TerminalPair W × Bool => x.2.1) eq⟩
    · have h := hs ha hv heq
      exact ⟨h.1, h.2.1⟩
  have terminal_labels {v : U} {j : W} (hv : productVertex v j ∈ s) :
      u = v ∧ j ∈ p.val :=
    hs ha hv (by simp)
  obtain ⟨i, hi, terminal_eq⟩ : ∃ i ∈ p.val,
      ∀ v j, productVertex v j ∈ s → productVertex v j = productVertex u i := by
    by_cases h : ∃ v j, productVertex v j ∈ s
    · obtain ⟨v, i, hv⟩ := h
      obtain ⟨rfl, hi⟩ := terminal_labels hv
      refine ⟨i, hi, ?_⟩
      intro v j hj
      obtain ⟨rfl, _⟩ := terminal_labels hj
      by_contra ne
      exact G.loopless u (hs hj hv ne).1
    · have hp : p.val.Nonempty := Finset.card_pos.mp (by rw [p.property]; decide)
      obtain ⟨i, hi⟩ := hp
      exact ⟨i, hi, fun v j hv => (h ⟨v, j, hv⟩).elim⟩
  refine ⟨i, hi, ?_⟩
  intro a hva
  rcases a with ⟨v, j⟩ | ⟨v, q, d⟩
  · exact Finset.mem_insert.mpr (Or.inl (terminal_eq v j hva))
  · obtain ⟨rfl, rfl⟩ := aux_labels hva
    cases d <;> simp

private theorem cke_clique_card_le_three
    (hG : ∀ s : Finset U, G.IsClique (s : Set U) → s.card ≤ 3)
    {s : Finset (CKEVertex U W)} (hs : (cke G H).IsClique (s : Set (CKEVertex U W))) :
    s.card ≤ 3 := by
  by_cases h : ∃ u p b, gadgetVertex u p b ∈ s
  · obtain ⟨u, p, b, hb⟩ := h
    obtain ⟨i, _, sub⟩ := clique_in_gadget hs hb
    exact (Finset.card_le_card sub).trans (by simp)
  · have hp : ∀ u p b, gadgetVertex u p b ∉ s := fun u p b hm => h ⟨u, p, b, hm⟩
    obtain ⟨hc, hi⟩ := project_product_clique hs hp
    rw [← Finset.card_image_of_injOn hi]
    exact hG _ hc

private theorem cke_has_triangle [Nonempty U] [Nontrivial W] :
    ∃ s : Finset (CKEVertex U W), (cke G H).IsNClique 3 s := by
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨a, b, hab⟩ := exists_pair_ne W
  let p : TerminalPair W := ⟨{a, b}, by simp [hab]⟩
  use {productVertex u a, gadgetVertex u p false, gadgetVertex u p true}
  apply SimpleGraph.is3Clique_triple_iff.mpr
  refine ⟨⟨rfl, ?_⟩, ⟨rfl, ?_⟩, ⟨rfl, rfl, by decide⟩⟩ <;> simp [p]

private theorem cliqueNum_eq_three {V : Type*} [Finite V] {J : SimpleGraph V}
    (bound : ∀ s : Finset V, J.IsClique (s : Set V) → s.card ≤ 3)
    (witness : ∃ s, J.IsNClique 3 s) : J.cliqueNum = 3 := by
  obtain ⟨s, hs⟩ := J.exists_isNClique_cliqueNum
  obtain ⟨t, ht⟩ := witness
  exact le_antisymm (hs.card_eq ▸ bound s hs.isClique)
    (ht.card_eq ▸ SimpleGraph.IsClique.card_le_cliqueNum (tc := ht.isClique))

/-- For our base graphs, the clique bound uses the base projection, so no
orthogonality property of the factor graph is needed. -/
theorem cke_cliqueNum [Fintype U] [Fintype W] [Nonempty U] [Nontrivial W]
    (hG : G.cliqueNum ≤ 3) : (cke G H).cliqueNum = 3 :=
  cliqueNum_eq_three
    (fun _ hs => cke_clique_card_le_three (fun _ h => (SimpleGraph.IsClique.card_le_cliqueNum (tc := h)).trans hG) hs)
    cke_has_triangle

end CKE

section Projectors

abbrev Matrix3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The real orthogonal projectors in Definition 5.1. -/
def IsProjector (P : Matrix3) : Prop := Pᵀ = P ∧ P * P = P

/-- Definition 5.2, using maximum-cardinality cliques. -/
structure IsOrthogonalAssignment {V : Type*} [Fintype V] (G : SimpleGraph V)
    (P : V → Matrix3) : Prop where
  projector : ∀ v, IsProjector (P v)
  edge : ∀ v w, G.Adj v w → P v * P w = 0
  maximum_sum : ∀ s : Finset V, G.IsMaximumClique s → ∑ v ∈ s, P v = 1

def HasOrthogonalAssignment {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ P, IsOrthogonalAssignment G P

def HasRankOneAssignment {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∃ P, IsOrthogonalAssignment G P ∧ ∀ v, (P v).rank = 1

private theorem maximum_iff_triangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.cliqueNum = 3) (s : Finset V) : G.IsMaximumClique s ↔ G.IsNClique 3 s := by
  constructor
  · intro h
    exact ⟨h.isClique, (SimpleGraph.maximumClique_card_eq_cliqueNum s h).trans hG⟩
  · intro h
    refine ⟨h.isClique, ?_⟩
    intro t ht
    rw [h.card_eq, ← hG]
    exact SimpleGraph.IsClique.card_le_cliqueNum (tc := ht)

private theorem reverse_projector_product {P Q : Matrix3}
    (hP : IsProjector P) (hQ : IsProjector Q) (h : P * Q = 0) : Q * P = 0 := by
  have ht := congrArg Matrix.transpose h
  simpa [Matrix.transpose_mul, hP.1, hQ.1] using ht

/-- Conditions on the two fresh projectors of one consistency gadget. -/
private structure GadgetFill (P : Matrix3) (A : Bool → Matrix3) : Prop where
  projector : ∀ b, IsProjector (A b)
  terminal : ∀ b, P * A b = 0
  internal : A false * A true = 0
  total : P + A false + A true = 1

variable {U W : Type*} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]

private def extendProjectors (P : U → Matrix3) (A : U → Bool → Matrix3) :
    CKEVertex U W → Matrix3
  | .inl (u, _) => P u
  | .inr (u, _, b) => A u b

private theorem extend_projectors [Nonempty U] [Nontrivial W]
    {G : SimpleGraph U} {H : SimpleGraph W} (hG : G.cliqueNum = 3)
    {P : U → Matrix3} (hP : IsOrthogonalAssignment G P)
    {A : U → Bool → Matrix3} (hA : ∀ u, GadgetFill (P u) (A u)) :
    IsOrthogonalAssignment (cke G H) (extendProjectors P A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨u, i⟩ | ⟨u, p, b⟩)
    · exact hP.projector u
    · exact (hA u).projector b
  · rintro (⟨u, i⟩ | ⟨u, p, b⟩) (⟨v, j⟩ | ⟨v, q, c⟩) h
    · exact hP.edge u v h.1
    · obtain ⟨rfl, _⟩ := h
      exact (hA u).terminal c
    · obtain ⟨rfl, _⟩ := h
      exact reverse_projector_product (hP.projector u) ((hA u).projector b) ((hA u).terminal b)
    · obtain ⟨rfl, _, hbc⟩ := h
      cases b <;> cases c
      · exact (hbc rfl).elim
      · exact (hA u).internal
      · exact reverse_projector_product ((hA u).projector false) ((hA u).projector true)
          (hA u).internal
      · exact (hbc rfl).elim
  · intro s hs
    have h3 := (maximum_iff_triangle (cke_cliqueNum hG.le) s).mp hs
    by_cases h : ∃ u p b, gadgetVertex u p b ∈ s
    · obtain ⟨u, p, b, hb⟩ := h
      obtain ⟨i, _, hsub⟩ := clique_in_gadget h3.isClique hb
      have seq : s = {productVertex u i, gadgetVertex u p false, gadgetVertex u p true} :=
        Finset.eq_of_subset_of_card_le hsub (by simp [h3.card_eq])
      rw [seq]
      simpa [extendProjectors, add_assoc] using (hA u).total
    · have hp : ∀ u p b, gadgetVertex u p b ∉ s := fun u p b hm => h ⟨u, p, b, hm⟩
      obtain ⟨clique, inj⟩ := project_product_clique h3.isClique hp
      have himage : G.IsNClique 3 (s.image baseVertex) :=
        ⟨clique, (Finset.card_image_of_injOn inj).trans h3.card_eq⟩
      calc
        ∑ a ∈ s, extendProjectors P A a = ∑ a ∈ s, P (baseVertex a) := by
          apply Finset.sum_congr rfl
          rintro (⟨u, i⟩ | ⟨u, p, b⟩) ha
          · rfl
          · exact (hp u p b ha).elim
        _ = ∑ v ∈ s.image baseVertex, P v := (Finset.sum_image inj).symm
        _ = 1 := hP.maximum_sum _ ((maximum_iff_triangle hG _).mpr himage)

end Projectors

section Term

open scoped LinearAlgebra.Projectivization

abbrev ProjectiveDirection := ℙ ℝ Vec

/-- The cross product on projective directions is undefined for coincident
directions. In the defined case we return the projective class of the product. -/
noncomputable def projectiveCross (x y : ProjectiveDirection) : Option ProjectiveDirection :=
  if h : x.rep ×₃ y.rep = 0 then none
  else some (Projectivization.mk ℝ (x.rep ×₃ y.rep) h)

theorem projectiveCross_mk (u v : Vec) (hu : u ≠ 0) (hv : v ≠ 0) :
    projectiveCross (Projectivization.mk ℝ u hu) (Projectivization.mk ℝ v hv) =
      if h : u ×₃ v = 0 then none else some (Projectivization.mk ℝ (u ×₃ v) h) := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℝ u hu
  obtain ⟨b, hb⟩ := Projectivization.exists_smul_eq_mk_rep ℝ v hv
  have hscale : (Projectivization.mk ℝ u hu).rep ×₃ (Projectivization.mk ℝ v hv).rep =
      ((a : ℝ) * (b : ℝ)) • (u ×₃ v) := by
    rw [← ha, ← hb]
    change ((a : ℝ) • u) ×₃ ((b : ℝ) • v) = _
    simp only [LinearMap.map_smul, LinearMap.smul_apply, smul_smul]
  unfold projectiveCross
  by_cases h : u ×₃ v = 0
  · rw [dif_pos h, dif_pos]
    simp [hscale, h]
  · have hrep : (Projectivization.mk ℝ u hu).rep ×₃ (Projectivization.mk ℝ v hv).rep ≠ 0 := by
      rw [hscale]
      exact smul_ne_zero (mul_ne_zero a.ne_zero b.ne_zero) h
    rw [dif_neg h, dif_neg hrep]
    congr 1
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨_, hscale.symm⟩

@[simp] theorem projectiveCross_self (x : ProjectiveDirection) : projectiveCross x x = none := by
  simp [projectiveCross, cross_self]

theorem projectiveCross_comm (x y : ProjectiveDirection) :
    projectiveCross x y = projectiveCross y x := by
  have hs : y.rep ×₃ x.rep = -(x.rep ×₃ y.rep) := (cross_anticomm _ _).symm
  unfold projectiveCross
  by_cases h : x.rep ×₃ y.rep = 0
  · have h' : y.rep ×₃ x.rep = 0 := by rw [hs, h, neg_zero]
    rw [dif_pos h, dif_pos h']
  · have h' : y.rep ×₃ x.rep ≠ 0 := by rwa [hs, neg_ne_zero]
    rw [dif_neg h, dif_neg h']
    congr 1
    apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr
    exact ⟨-1, by rw [hs, neg_one_smul, neg_neg]⟩

/-- Node labels record the identifications in the parse graph. Evaluation
ignores them and uses only the variable labels and the cross products. -/
inductive CrossTerm (V N : Type*)
  | var (i : V)
  | cross (node : N) (left right : CrossTerm V N)

noncomputable def CrossTerm.eval {V N : Type*} (env : V → ProjectiveDirection) :
    CrossTerm V N → Option ProjectiveDirection
  | .var i => some (env i)
  | .cross _ a b => do
      let x ← a.eval env
      let y ← b.eval env
      projectiveCross x y

def CrossTerm.XSat {V N : Type*} (t : CrossTerm V N) (first : V) : Prop :=
  ∃ env : V → ProjectiveDirection, t.eval env = some (env first)

private def CrossTerm.nodeLabel {V N : Type*} (identify : V → N) : CrossTerm V N → N
  | .var i => identify i
  | .cross n _ _ => n

def CrossTerm.parseEdges {V N : Type*} (identify : V → N) : CrossTerm V N → List (N × N)
  | .var _ => []
  | .cross n a b => [(n, a.nodeLabel identify), (n, b.nodeLabel identify)] ++
      a.parseEdges identify ++ b.parseEdges identify

private def variableVertex (i : Fin 2) : Fin 4 := i.castLE (by decide)

private def innerVertex (j : Fin 2) : Fin 4 := j.natAdd 2

/-- The term (x₁ × x₂) × (x₂ × x₁), with outer node identified with x₁. -/
def counterexampleTerm : CrossTerm (Fin 2) (Fin 4) :=
  .cross (variableVertex 0)
    (.cross (innerVertex 0) (.var 0) (.var 1))
    (.cross (innerVertex 1) (.var 1) (.var 0))

theorem counterexampleTerm_undefined (env : Fin 2 → ProjectiveDirection) :
    counterexampleTerm.eval env = none := by
  change (projectiveCross (env 0) (env 1)).bind (fun x =>
    (projectiveCross (env 1) (env 0)).bind (projectiveCross x)) = none
  rw [← projectiveCross_comm (env 0) (env 1)]
  cases projectiveCross (env 0) (env 1) <;> simp [projectiveCross_self]

theorem counterexampleTerm_not_XSat : ¬ counterexampleTerm.XSat 0 := by
  rintro ⟨env, h⟩
  rw [counterexampleTerm_undefined] at h
  contradiction

def counterexampleParseGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun a b => (a, b) ∈ counterexampleTerm.parseEdges variableVertex

instance : DecidableRel counterexampleParseGraph.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧
    ((a, b) ∈ counterexampleTerm.parseEdges variableVertex ∨
      (b, a) ∈ counterexampleTerm.parseEdges variableVertex)))

/-- The four parse edges, with a unique index for each unordered edge. -/
theorem counterexampleParseGraph_adj (a b : Fin 4) :
    counterexampleParseGraph.Adj a b ↔
      ∃ i j : Fin 2, (a = variableVertex i ∧ b = innerVertex j) ∨
        (b = variableVertex i ∧ a = innerVertex j) := by
  have check : ∀ a b : Fin 4, counterexampleParseGraph.Adj a b ↔
      ∃ i j : Fin 2, (a = variableVertex i ∧ b = innerVertex j) ∨
        (b = variableVertex i ∧ a = innerVertex j) := by decide
  exact check a b

/-- Every parse edge has exactly one fresh-vertex index in the completion. -/
theorem counterexampleParseGraph_edge_index (s : Finset (Fin 4)) :
    counterexampleParseGraph.IsNClique 2 s ↔
      ∃! p : Fin 2 × Fin 2, s = {variableVertex p.1, innerVertex p.2} := by
  have check : ∀ s : Finset (Fin 4), counterexampleParseGraph.IsNClique 2 s ↔
      ∃! p : Fin 2 × Fin 2, s = {variableVertex p.1, innerVertex p.2} := by
    simp only [ExistsUnique]
    decide
  exact check s

abbrev TermGraphVertex := Fin 4 ⊕ (Fin 2 × Fin 2)

/-- Triangle completion of the parse graph. Each fresh vertex is indexed by
the two bipartition indices of its parse edge. -/
def counterexampleTermGraph : SimpleGraph TermGraphVertex where
  Adj
    | .inl a, .inl b => counterexampleParseGraph.Adj a b
    | .inl a, .inr (i, j) | .inr (i, j), .inl a =>
      a = variableVertex i ∨ a = innerVertex j
    | .inr _, .inr _ => False
  symm := by
    rintro (a | ⟨i, j⟩) (b | ⟨k, l⟩) h
    · exact counterexampleParseGraph.symm h
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (a | ⟨i, j⟩) h
    · exact counterexampleParseGraph.loopless a h
    · exact h

instance : DecidableRel counterexampleTermGraph.Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (counterexampleParseGraph.Adj a b))
  | .inl a, .inr (i, j) | .inr (i, j), .inl a =>
      inferInstanceAs (Decidable (a = variableVertex i ∨ a = innerVertex j))
  | .inr _, .inr _ => isFalse id

private def termColor : TermGraphVertex → Fin 3
  | .inl a => if a = 0 then 0 else if a = 1 then 1 else 2
  | .inr (i, _) => if i = 0 then 1 else 0

private theorem termColor_edge : ∀ a b, counterexampleTermGraph.Adj a b →
    termColor a ≠ termColor b := by decide

private theorem termGraph_cliqueNum : counterexampleTermGraph.cliqueNum = 3 := by
  apply cliqueNum_eq_three
  · intro s hs
    have inj : Set.InjOn termColor (s : Set TermGraphVertex) := by
      intro a ha b hb heq
      by_contra hne
      exact termColor_edge a b (hs ha hb hne) heq
    rw [← Finset.card_image_of_injOn inj]
    exact Finset.card_le_univ _
  · exact ⟨{.inl 0, .inl 2, .inr (0, 0)}, by decide⟩

private def axisProjector (i : Fin 3) : Matrix3 :=
  Matrix.diagonal (fun j => if j = i then 1 else 0)

private theorem axis_isProjector (i : Fin 3) : IsProjector (axisProjector i) := by
  refine ⟨Matrix.diagonal_transpose _, ?_⟩
  rw [axisProjector, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext j
  by_cases h : j = i <;> simp [h]

private theorem axis_rank (i : Fin 3) : (axisProjector i).rank = 1 := by
  classical
  rw [axisProjector, Matrix.rank_diagonal]
  let e : {j : Fin 3 // (if j = i then (1 : ℝ) else 0) ≠ 0} ≃ {j : Fin 3 // j = i} :=
    Equiv.subtypeEquivRight (fun j => by by_cases h : j = i <;> simp [h])
  exact (Fintype.card_congr e).trans (Fintype.card_subtype_eq i)

private theorem axis_orthogonal {i j : Fin 3} (h : i ≠ j) :
    axisProjector i * axisProjector j = 0 := by
  rw [axisProjector, axisProjector, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  apply congrArg Matrix.diagonal
  funext k
  by_cases hk : k = i <;> simp [hk, h]

private theorem axis_sum : (∑ i, axisProjector i) = 1 := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [Matrix.sum_apply, axisProjector]
  · simp [Matrix.sum_apply, axisProjector, Matrix.one_apply, h]

private theorem three_axes {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    axisProjector i + axisProjector j + axisProjector k = 1 := by
  have all : ({i, j, k} : Finset (Fin 3)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hij, hik, hjk])
  rw [← axis_sum, ← all]
  simp [hij, hik, hjk, add_assoc]

private def otherColor (i : Fin 3) (b : Bool) : Fin 3 :=
  i + if b then 2 else 1

private theorem otherColor_ne : ∀ i b, i ≠ otherColor i b := by decide

private theorem otherColors_ne : ∀ i, otherColor i false ≠ otherColor i true := by decide

private theorem axis_fill (i : Fin 3) :
    GadgetFill (axisProjector i) (fun b => axisProjector (otherColor i b)) :=
  ⟨fun _ => axis_isProjector _, fun b => axis_orthogonal (otherColor_ne i b),
    axis_orthogonal (otherColors_ne i),
    three_axes (otherColor_ne i false) (otherColor_ne i true) (otherColors_ne i)⟩

private theorem term_projectors :
    IsOrthogonalAssignment counterexampleTermGraph (fun v => axisProjector (termColor v)) := by
  refine ⟨fun _ => axis_isProjector _, fun a b hab => axis_orthogonal (termColor_edge a b hab), ?_⟩
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :=
    SimpleGraph.is3Clique_iff.mp ((maximum_iff_triangle termGraph_cliqueNum s).mp hs)
  simpa [hab.ne, hac.ne, hbc.ne, add_assoc] using
    three_axes (termColor_edge a b hab) (termColor_edge a c hac) (termColor_edge b c hbc)

/-- The graph side of Proposition 6.7 is true even at rank one, whereas its
term side is false. The factor may be any finite simple graph with at least
two vertices, including the CK factor. -/
theorem proposition67_counterexample {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) :
    HasRankOneAssignment (cke counterexampleTermGraph H) ∧
      ¬ counterexampleTerm.XSat 0 := by
  refine ⟨⟨extendProjectors (fun v => axisProjector (termColor v))
      (fun v b => axisProjector (otherColor (termColor v) b)),
      extend_projectors termGraph_cliqueNum term_projectors (fun v => axis_fill (termColor v)),
      ?_⟩, counterexampleTerm_not_XSat⟩
  rintro (⟨v, i⟩ | ⟨v, p, b⟩) <;> exact axis_rank _

/-- The reverse implication fails with the unrestricted target of item (2). -/
theorem proposition67_reverse_fails {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) :
    ¬ (HasOrthogonalAssignment (cke counterexampleTermGraph H) → counterexampleTerm.XSat 0) := by
  obtain ⟨⟨P, assignment, _⟩, unsatisfiable⟩ := proposition67_counterexample H
  exact fun reverse => unsatisfiable (reverse ⟨P, assignment⟩)

end Term

section Wheel

private def wheelEdge (a b : Fin 6) : Bool :=
  if a == 5 then b != 5 else if b == 5 then true else
    (a.val + 1) % 5 == b.val || (b.val + 1) % 5 == a.val

private def wheelAdj (a b : Fin 6) : Prop := wheelEdge a b = true

instance : DecidableRel wheelAdj :=
  fun a b => inferInstanceAs (Decidable (wheelEdge a b = true))

/-- The wheel with rim 0, 1, 2, 3, 4 and hub 5. -/
def wheel : SimpleGraph (Fin 6) where
  Adj := wheelAdj
  symm := by
    have check : ∀ a b : Fin 6, wheelAdj a b → wheelAdj b a := by decide
    exact fun {a b} => check a b
  loopless := by
    have check : ∀ a : Fin 6, ¬ wheelAdj a a := by decide
    exact check

instance : DecidableRel wheel.Adj := inferInstanceAs (DecidableRel wheelAdj)

private def rim (i : Fin 5) : Fin 6 := i.castLE (by decide)

private def wheelTriangle (i : Fin 5) : Finset (Fin 6) := {5, rim i, rim (i + 1)}

private theorem wheelTriangle_clique : ∀ i, wheel.IsNClique 3 (wheelTriangle i) := by decide

private theorem wheel_clique_extends :
    ∀ s : Finset (Fin 6), wheel.IsClique (s : Set (Fin 6)) → ∃ i, s ⊆ wheelTriangle i := by
  decide

private theorem wheel_cliqueNum : wheel.cliqueNum = 3 := by
  apply cliqueNum_eq_three
  · intro s hs
    obtain ⟨i, hi⟩ := wheel_clique_extends s hs
    rw [← (wheelTriangle_clique i).card_eq]
    exact Finset.card_le_card hi
  · exact ⟨wheelTriangle 0, wheelTriangle_clique 0⟩

/-- A 3-facet graph has maximum clique size three, and every
inclusion-maximal clique is a triangle. -/
def IsThreeFacet {V : Type*} (G : SimpleGraph V) : Prop :=
  G.cliqueNum = 3 ∧ ∀ s : Set V, Maximal G.IsClique s →
    ∃ t : Finset V, (t : Set V) = s ∧ G.IsNClique 3 t

theorem wheel_three_facet : IsThreeFacet wheel := by
  classical
  refine ⟨wheel_cliqueNum, ?_⟩
  intro s hs
  have hc : wheel.IsClique (s.toFinset : Set (Fin 6)) := by simpa using hs.prop
  obtain ⟨i, hi⟩ := wheel_clique_extends s.toFinset hc
  have hsub : s ⊆ (wheelTriangle i : Set (Fin 6)) := by
    intro v hv
    exact hi (by simpa using hv)
  have hmax := SimpleGraph.isMaximalClique_iff.mp hs
  exact ⟨wheelTriangle i, Set.Subset.antisymm
    (hmax.2 _ (wheelTriangle_clique i).isClique hsub) hsub, wheelTriangle_clique i⟩

private def wheelProjector (a : Fin 6) : Matrix3 := if a = 5 then 1 else 0

private def wheelFill (a : Fin 6) (b : Bool) : Matrix3 :=
  if b then 0 else 1 - wheelProjector a

private theorem wheel_projectors : IsOrthogonalAssignment wheel wheelProjector := by
  refine ⟨?_, ?_, ?_⟩
  · intro a
    by_cases h : a = 5 <;> simp [wheelProjector, h, IsProjector]
  · intro a b hab
    by_cases h : a = 5
    · have hb : b ≠ 5 := fun hb => hab.ne (h.trans hb.symm)
      simp [wheelProjector, h, hb]
    · simp [wheelProjector, h]
  · intro s hs
    obtain ⟨i, hi⟩ := wheel_clique_extends s hs.isClique
    have seq := Finset.eq_of_subset_of_card_le hi (by
      rw [(wheelTriangle_clique i).card_eq, SimpleGraph.maximumClique_card_eq_cliqueNum s hs,
          wheel_cliqueNum])
    rw [seq]
    fin_cases i <;> simp [wheelTriangle, wheelProjector, rim]

private theorem wheel_fill (a : Fin 6) : GadgetFill (wheelProjector a) (wheelFill a) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> by_cases h : a = 5 <;> simp [wheelFill, wheelProjector, IsProjector, h]
  · intro b
    cases b <;> by_cases h : a = 5 <;> simp [wheelFill, wheelProjector, h]
  · simp [wheelFill]
  · by_cases h : a = 5 <;> simp [wheelFill, wheelProjector, h]

/-- Choose a nonzero image vector of each projector and normalize it.
Symmetry and zero matrix products imply vector orthogonality. -/
theorem rankOne_gives_weak {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h : HasRankOneAssignment G) : SparseEditReduction.HasOrthogonalVectors G := by
  obtain ⟨P, hP, rank⟩ := h
  have exists_image (v : V) : ∃ x : Vec, P v *ᵥ x ≠ 0 := by
    by_contra! hz
    have hp : P v = 0 := Matrix.ext_of_mulVec_single (fun i => by simpa using hz (Pi.single i 1))
    have hr := rank v
    rw [hp, Matrix.rank_zero] at hr
    omega
  choose x hx using exists_image
  refine ⟨fun v => normalize (P v *ᵥ x v), fun v => normalize_unit (hx v), ?_⟩
  intro v w edge
  apply normalize_dot
  rw [← Matrix.vecMul_transpose (P v) (x v), ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, (hP.projector v).1, hP.edge v w edge]
  simp

/-- In the hub's orthogonal plane the directions of rim vertices 0, 2, and
4 coincide. The closing edge from 4 to 0 then contradicts nonzeroness. -/
theorem wheel_no_weak_representation : ¬ SparseEditReduction.HasOrthogonalVectors wheel := by
  rintro ⟨v, unit, orth⟩
  have cross1 := unit_orthogonal_cross (unit 5) (unit 1) (orth 5 1 (by decide))
  have parallel02 := common_normals_parallel cross1.ne_zero
    (orth 5 0 (by decide)) (orth 5 2 (by decide))
    (orth 1 0 (by decide)) (orth 1 2 (by decide))
  have cross3 := unit_orthogonal_cross (unit 5) (unit 3) (orth 5 3 (by decide))
  have parallel24 := common_normals_parallel cross3.ne_zero
    (orth 5 2 (by decide)) (orth 5 4 (by decide))
    (orth 3 2 (by decide)) (orth 3 4 (by decide))
  obtain ⟨a, ha⟩ := (cross_zero_iff_multiple (show UnitVector (v 0) from unit 0).ne_zero).mp parallel02
  obtain ⟨b, hb⟩ := (cross_zero_iff_multiple (show UnitVector (v 2) from unit 2).ne_zero).mp parallel24
  have h40 : v 4 = (b * a) • v 0 := by rw [hb, ha, MulAction.mul_smul]
  have hzero : b * a = 0 := by
    simpa [h40, dotProduct_smul, unit 0] using orth 0 4 (by decide)
  exact (show UnitVector (v 4) from unit 4).ne_zero (by simp [h40, hzero])

theorem wheel_no_rank_one_assignment : ¬ HasRankOneAssignment wheel :=
  fun h => wheel_no_weak_representation (rankOne_gives_weak h)

/-- A 3-facet graph for which the antecedent of Lemma 6.6 holds and the
conclusion fails. The factor may be any finite simple graph with at least
two vertices, including the CK factor. -/
theorem lemma66_counterexample {W : Type*} [Fintype W] [DecidableEq W] [Nontrivial W]
    (H : SimpleGraph W) :
    IsThreeFacet wheel ∧ HasOrthogonalAssignment (cke wheel H) ∧
      ¬ HasRankOneAssignment wheel :=
  ⟨wheel_three_facet,
    ⟨extendProjectors wheelProjector wheelFill,
      extend_projectors wheel_cliqueNum wheel_projectors wheel_fill⟩,
    wheel_no_rank_one_assignment⟩

end Wheel

end DawarShahCounterexamples
