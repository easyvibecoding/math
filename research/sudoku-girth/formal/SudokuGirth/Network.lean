import SudokuGirth.Gadgets

/-! Compositional proof for the variable cycles and the two clause copies.
The interface uses terminal colors, as justified by `alternatingEquiv`. -/

namespace SudokuGirth

variable {V C : Type*}

abbrev Occurrence (C : Type*) := C × Fin 3

def variableAt (F : C → Fin 3 → V) (o : Occurrence C) : V := F o.1 o.2

structure VariableCycles (F : C → Fin 3 → V) where
  next : Equiv.Perm (Occurrence C)
  sameVariable : ∀ o, variableAt F (next o) = variableAt F o
  representative : V → Occurrence C
  representative_spec : ∀ v, variableAt F (representative v) = v
  connected : ∀ o p, variableAt F o = variableAt F p →
    Relation.EqvGen (fun i j => next i = j) o p

structure NetworkColoring (C : Type*) where
  ports : Occurrence C → Bool → Fin 3 → Bool
  clause : C → Bool → ClauseEdges

def Wired {F : C → Fin 3 → V} (cycles : VariableCycles F) (x : NetworkColoring C) : Prop :=
  (∀ o side, allColors (color12 (x.ports o side 0)) (color23 (x.ports o side 1))
    (color31 (x.ports o side 2))) ∧
  (∀ o, x.ports o false 1 = x.ports o true 1) ∧
  (∀ o, x.ports o true 2 = x.ports (cycles.next o) false 2) ∧
  (∀ j side, ValidClause (x.ports (j,0) side 0) (x.ports (j,1) side 0)
    (x.ports (j,2) side 0) (x.clause j side))

namespace VariableCycles

variable {F : C → Fin 3 → V} (cycles : VariableCycles F)

def project (x : NetworkColoring C) : V → Bool := fun v => x.ports (cycles.representative v) false 0

theorem same_hub {x : NetworkColoring C} (valid : Wired cycles x) (o : Occurrence C)
    (side : Bool) (channel : Fin 3) : x.ports o side channel = x.ports o side 0 := by
  obtain ⟨first, second⟩ := (hub_choices _ _ _).mp (valid.1 o side)
  fin_cases channel
  · rfl
  · exact first.symm
  · exact second.symm.trans first.symm

theorem same_occurrence {x : NetworkColoring C} (valid : Wired cycles x) (o : Occurrence C) :
    x.ports o false 0 = x.ports o true 0 := by
  calc
    x.ports o false 0 = x.ports o false 1 := (cycles.same_hub valid o false 1).symm
    _ = x.ports o true 1 := valid.2.1 o
    _ = x.ports o true 0 := cycles.same_hub valid o true 1

theorem follows_next {x : NetworkColoring C} (valid : Wired cycles x) (o : Occurrence C) :
    x.ports o false 0 = x.ports (cycles.next o) false 0 := by
  calc
    x.ports o false 0 = x.ports o true 0 := cycles.same_occurrence valid o
    _ = x.ports o true 2 := (cycles.same_hub valid o true 2).symm
    _ = x.ports (cycles.next o) false 2 := valid.2.2.1 o
    _ = x.ports (cycles.next o) false 0 := cycles.same_hub valid (cycles.next o) false 2

theorem port_project {x : NetworkColoring C} (valid : Wired cycles x) (o : Occurrence C)
    (side : Bool) (channel : Fin 3) : x.ports o side channel = cycles.project x (variableAt F o) := by
  rw [cycles.same_hub valid o side channel]
  have hs : x.ports o side 0 = x.ports o false 0 := by
    cases side
    · rfl
    · exact (cycles.same_occurrence valid o).symm
  rw [hs]
  have linked := cycles.connected o (cycles.representative (variableAt F o))
    (cycles.representative_spec _).symm
  have constant : ∀ i j, Relation.EqvGen (fun i j => cycles.next i = j) i j →
      x.ports i false 0 = x.ports j false 0 := by
    intro i j chain
    induction chain with
    | rel i j h => rw [← h]; exact cycles.follows_next valid i
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact constant _ _ linked

def lift (model : V → Bool) : NetworkColoring C where
  ports o _ _ := model (variableAt F o)
  clause j _ := clauseEdges (model (F j 0)) (model (F j 1))

theorem lift_valid (model : V → Bool) (good : TripleModels F model) : Wired cycles (lift (F:=F) model) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro o side
    apply (hub_choices _ _ _).mpr
    exact ⟨rfl, rfl⟩
  · intro o
    rfl
  · intro o
    exact congrArg model (cycles.sameVariable o).symm
  · intro j side
    exact (clause_signature _ _ _ _).mpr ⟨good j, rfl⟩

theorem project_valid {x : NetworkColoring C} (valid : Wired cycles x) :
    TripleModels F (cycles.project x) := by
  intro j
  have good := ((clause_signature _ _ _ _).mp (valid.2.2.2 j false)).1
  rwa [cycles.port_project valid, cycles.port_project valid, cycles.port_project valid] at good

def networkEquiv : {x : NetworkColoring C // Wired cycles x} ≃
    {a : V → Bool // TripleModels F a} where
  toFun x := ⟨cycles.project x.val, cycles.project_valid x.property⟩
  invFun a := ⟨lift (F:=F) a.val, cycles.lift_valid a.val a.property⟩
  left_inv x := by
    apply Subtype.ext
    suffices h : lift (F:=F) (cycles.project x.val) = x.val from h
    rcases x with ⟨⟨ports, clauses⟩, valid⟩
    change NetworkColoring.mk _ _ = NetworkColoring.mk _ _
    congr 1
    · funext o side channel
      exact (cycles.port_project valid o side channel).symm
    · funext j side
      have h := ((clause_signature _ _ _ _).mp (valid.2.2.2 j side)).2
      rw [cycles.port_project valid, cycles.port_project valid] at h
      exact h.symm
  right_inv a := by
    apply Subtype.ext
    funext v
    exact congrArg a.val (cycles.representative_spec v)

end VariableCycles

end SudokuGirth
