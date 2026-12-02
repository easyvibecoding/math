import Mathlib.Logic.Relation

namespace OptionalCycles

open Relation

variable {V E : Type*}

def enabled (fixed : V → V → Prop) (src dst : E → V) (on : E → Prop)
    (u v : V) : Prop :=
  fixed u v ∨ ∃ e, on e ∧ src e = u ∧ dst e = v

def follows (fixed : V → V → Prop) (src dst : E → V) (on : E → Prop)
    (a b : E) : Prop :=
  on a ∧ on b ∧ ReflTransGen fixed (dst a) (src b)

variable {fixed : V → V → Prop} {src dst : E → V} {on : E → Prop}

private theorem retain_fixed {u v : V} (h : ReflTransGen fixed u v) :
    ReflTransGen (enabled fixed src dst on) u v :=
  ReflTransGen.mono (fun _ _ h => Or.inl h) h

theorem decompose_return {e : E} (he : on e) {v : V}
    (walk : ReflTransGen (enabled fixed src dst on) (dst e) v) :
    ∃ last, ReflTransGen (follows fixed src dst on) e last ∧
      on last ∧ ReflTransGen fixed (dst last) v := by
  induction walk with
  | refl => exact ⟨e, .refl, he, .refl⟩
  | tail _ step ih =>
    obtain ⟨last, picked, hlast, fixedPath⟩ := ih
    rcases step with step | ⟨next, hnext, hsrc, hdst⟩
    · exact ⟨last, picked, hlast, fixedPath.tail step⟩
    · exact ⟨next, picked.tail ⟨hlast, hnext, hsrc ▸ fixedPath⟩, hnext,
        hdst ▸ ReflTransGen.refl⟩

theorem expand_walk {a b : E} (walk : TransGen (follows fixed src dst on) a b) :
    ReflTransGen (enabled fixed src dst on) (dst a) (src b) := by
  induction walk with
  | single step => exact retain_fixed step.2.2
  | @tail next last _ step ih =>
    have edge : enabled fixed src dst on (src next) (dst next) :=
      Or.inr ⟨next, step.1, rfl, rfl⟩
    exact (ih.tail edge).trans (retain_fixed step.2.2)

/-- An enabled optional edge lies on a directed cycle exactly when its auxiliary
vertex admits a nonempty return walk. The left side is the return-path criterion
for cycle membership of the labelled edge. -/
theorem cycle_membership {e : E} (he : on e) :
    ReflTransGen (enabled fixed src dst on) (dst e) (src e) ↔
      TransGen (follows fixed src dst on) e e := by
  constructor
  · intro walk
    obtain ⟨last, picked, hlast, fixedPath⟩ := decompose_return he walk
    exact TransGen.tail' picked ⟨hlast, he, fixedPath⟩
  · exact expand_walk

end OptionalCycles
