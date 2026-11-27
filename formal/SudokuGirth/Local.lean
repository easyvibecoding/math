import Mathlib.Data.Set.Insert
import SudokuGirth.Geometry

/-! Extending a supported value along an order of units that overlap their
predecessors in at most one blank. The model permits arbitrary unit relations. -/

namespace SudokuGirth

structure UnitNetwork (U E A : Type*) where
  scope : U → Set E
  allowed : E → A → Prop
  valid : U → (E → A) → Prop
  extensional : ∀ u f g, (∀ e ∈ scope u, f e = g e) → valid u f → valid u g

namespace UnitNetwork

variable {U E A : Type*} (N : UnitNetwork U E A)

def Local (u : U) (f : E → A) : Prop :=
  N.valid u f ∧ ∀ e ∈ N.scope u, N.allowed e (f e)

def Supported (u : U) : Prop :=
  (∃ f, N.Local u f) ∧ ∀ e ∈ N.scope u, ∀ a, N.allowed e a → ∃ f, N.Local u f ∧ f e = a

def OneOverlap (assigned : Set E) (u : U) : Prop :=
  ∀ ⦃e d : E⦄, e ∈ assigned → d ∈ assigned → e ∈ N.scope u → d ∈ N.scope u → e = d

def Appendable : Set E → List U → Prop
  | _, [] => True
  | assigned, u :: rest => N.OneOverlap assigned u ∧ Appendable (assigned ∪ N.scope u) rest

theorem extend_order (support : ∀ u, N.Supported u) (assigned : Set E) (units : List U)
    (order : N.Appendable assigned units) (f : E → A)
    (hf : ∀ e ∈ assigned, N.allowed e (f e)) :
    ∃ g, (∀ e ∈ assigned, f e = g e) ∧ ∀ u ∈ units, N.Local u g := by
  classical
  induction units generalizing assigned f with
  | nil => exact ⟨f, fun _ _ => rfl, by simp⟩
  | cons u rest inductionHypothesis =>
    rcases order with ⟨overlap, order⟩
    obtain ⟨fill, hfill, agrees⟩ :
        ∃ fill, N.Local u fill ∧ ∀ e ∈ assigned, e ∈ N.scope u → f e = fill e := by
      by_cases shared : ∃ e ∈ assigned, e ∈ N.scope u
      · obtain ⟨e, old, here⟩ := shared
        obtain ⟨localFill, localValid, same⟩ := (support u).2 e here (f e) (hf e old)
        refine ⟨localFill, localValid, ?_⟩
        intro d dOld dHere
        rw [overlap dOld old dHere here]
        exact same.symm
      · obtain ⟨localFill, localValid⟩ := (support u).1
        exact ⟨localFill, localValid, fun d dOld dHere => (shared ⟨d, dOld, dHere⟩).elim⟩
    let merged : E → A := fun e => if e ∈ N.scope u then fill e else f e
    have newValues : ∀ e ∈ N.scope u, fill e = merged e := fun e he => (if_pos he).symm
    have oldValues : ∀ e ∈ assigned, f e = merged e := by
      intro e he
      by_cases h : e ∈ N.scope u
      · exact (agrees e he h).trans (newValues e h)
      · exact (if_neg h).symm
    have good : ∀ e ∈ assigned ∪ N.scope u, N.allowed e (merged e) := by
      intro e he
      rcases he with h | h
      · exact oldValues e h ▸ hf e h
      · exact newValues e h ▸ hfill.2 e h
    obtain ⟨g, gMerged, gRest⟩ := inductionHypothesis _ order merged good
    refine ⟨g, fun e he => (oldValues e he).trans (gMerged e (Or.inl he)), ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with hv | hv
    · subst v
      have h : ∀ e ∈ N.scope u, fill e = g e :=
        fun e he => (newValues e he).trans (gMerged e (Or.inr he))
      exact ⟨N.extensional _ _ _ h hfill.1, fun e he => h e he ▸ hfill.2 e he⟩
    · exact gRest v hv

theorem extend_one_candidate (support : ∀ u, N.Supported u)
    (root : U) (rest : List U) (order : N.Appendable (N.scope root) rest)
    (e : E) (he : e ∈ N.scope root) (a : A) (ha : N.allowed e a) :
    ∃ f, f e = a ∧ ∀ u ∈ root :: rest, N.Local u f := by
  obtain ⟨initial, good, atRoot⟩ := (support root).2 e he a ha
  obtain ⟨f, agree, other⟩ := N.extend_order support _ _ order initial good.2
  refine ⟨f, (agree e he).symm.trans atRoot, ?_⟩
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨N.extensional _ _ _ agree good.1, fun d hd => agree d hd ▸ good.2 d hd⟩
  · exact other u hu

def overlapGraph : SimpleGraph U where
  Adj u v := u ≠ v ∧ ∃ e, e ∈ N.scope u ∧ e ∈ N.scope v
  symm := by
    intro u v
    rintro ⟨ne,e,a,b⟩
    exact ⟨ne.symm,e,b,a⟩
  loopless := fun _ h => h.1 rfl

def PairwiseSingleIntersection : Prop :=
  ∀ u v, u ≠ v → ∀ ⦃e d⦄, e ∈ N.scope u → d ∈ N.scope u →
    e ∈ N.scope v → d ∈ N.scope v → e = d

theorem forest_candidate_support [DecidableEq U] (support : ∀ u, N.Supported u)
    (intersections : N.PairwiseSingleIntersection) (root : U) (e : E)
    (he : e ∈ N.scope root) (a : A) (ha : N.allowed e a)
    (selected : Finset U) (hroot : root ∈ selected)
    (acyclic : (N.overlapGraph.induce (selected : Set U)).IsAcyclic) :
    ∃ f, f e = a ∧ ∀ u ∈ selected, N.Local u f := by
  classical
  revert hroot acyclic
  refine Finset.strongInductionOn selected ?_
  intro selected inductionHypothesis hroot acyclic
  by_cases solo : ∀ u ∈ selected, u = root
  · obtain ⟨f, good, pinned⟩ := (support root).2 e he a ha
    exact ⟨f, pinned, fun u hu => (solo u hu).symm ▸ good⟩
  · push_neg at solo
    obtain ⟨y, hy, hyr⟩ := solo
    let vRoot : (selected : Set U) := ⟨root, hroot⟩
    have other : ∃ v : (selected : Set U), v ≠ vRoot :=
      ⟨⟨y,hy⟩, fun h => hyr (congrArg Subtype.val h)⟩
    obtain ⟨leaf, notRoot, leafBound⟩ := acyclic_leaf_away_from _ acyclic vRoot other
    have different : leaf.val ≠ root := fun h => notRoot (Subtype.ext h)
    let remain := selected.erase leaf.val
    have rootRemain : root ∈ remain := Finset.mem_erase.mpr ⟨different.symm, hroot⟩
    have subAcyclic : (N.overlapGraph.induce (remain : Set U)).IsAcyclic :=
      induced_acyclic_of_subset _ (fun _ hv => Finset.mem_of_mem_erase hv) acyclic
    obtain ⟨f, pinned, good⟩ := inductionHypothesis remain (Finset.erase_ssubset leaf.property)
      rootRemain subAcyclic
    let assigned : Set E := {d | ∃ u ∈ remain, d ∈ N.scope u}
    have overlap : N.OneOverlap assigned leaf.val := by
      rintro d d' ⟨u, hu, du⟩ ⟨w, hw, dw⟩ dl dl'
      have nu : leaf.val ≠ u := (Finset.ne_of_mem_erase hu).symm
      have nw : leaf.val ≠ w := (Finset.ne_of_mem_erase hw).symm
      let left : (selected : Set U) := ⟨u, Finset.mem_of_mem_erase hu⟩
      let right : (selected : Set U) := ⟨w, Finset.mem_of_mem_erase hw⟩
      have adjLeft : (N.overlapGraph.induce (selected : Set U)).Adj leaf left := ⟨nu,d,dl,du⟩
      have adjRight : (N.overlapGraph.induce (selected : Set U)).Adj leaf right := ⟨nw,d',dl',dw⟩
      have eq : u = w := congrArg Subtype.val (leafBound adjLeft adjRight)
      exact intersections _ _ nu dl dl' du (eq.symm ▸ dw)
    obtain ⟨g, preserves, validLeaf⟩ := N.extend_order support assigned [leaf.val] ⟨overlap,trivial⟩ f
      (fun d ⟨u,hu,hd⟩ => (good u hu).2 d hd)
    refine ⟨g, (preserves e ⟨root,rootRemain,he⟩).symm.trans pinned, ?_⟩
    intro u hu
    by_cases isLeaf : u = leaf.val
    · subst u
      exact validLeaf _ (by simp)
    · have hu' : u ∈ remain := Finset.mem_erase.mpr ⟨isLeaf, hu⟩
      have h : ∀ d ∈ N.scope u, f d = g d := fun d hd => preserves d ⟨u,hu',hd⟩
      exact ⟨N.extensional _ _ _ h (good u hu').1, fun d hd => h d hd ▸ (good u hu').2 d hd⟩

theorem girth_candidate_support [DecidableEq U] (support : ∀ u, N.Supported u)
    (intersections : N.PairwiseSingleIntersection) (root : U) (e : E)
    (he : e ∈ N.scope root) (a : A) (ha : N.allowed e a)
    (selected : Finset U) (hroot : root ∈ selected) {k : Nat}
    (cycles : LongCycles N.overlapGraph k) (few : selected.card < k) :
    ∃ f, f e = a ∧ ∀ u ∈ selected, N.Local u f :=
  N.forest_candidate_support support intersections root e he a ha selected hroot
    (small_induced_forest _ cycles selected few)

end UnitNetwork

end SudokuGirth
