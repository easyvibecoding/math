import Mathlib.Logic.Relation
import Mathlib.Order.Basic

namespace RangeSpanningForest

open Relation

variable {V E K : Type*} [LinearOrder K] [DecidableEq E]

def earlier (src dst : E → V) (key : E → K) (present : E → Prop) (e : E)
    (u v : V) : Prop :=
  ∃ f, present f ∧ key f < key e ∧
    ((src f = u ∧ dst f = v) ∨ (src f = v ∧ dst f = u))

def selected (src dst : E → V) (key : E → K) (present : E → Prop) (e : E) : Prop :=
  present e ∧ ¬ ReflTransGen (earlier src dst key present e) (src e) (dst e)

def admissible (lo hi : E → K) (required : E → Prop) (key : E → K)
    (present : E → Prop) : Prop :=
  (∀ f, lo f ≤ key f ∧ key f ≤ hi f) ∧ (∀ f, required f → present f)

def bestKey (lo hi : E → K) (e f : E) : K := if f = e then lo e else hi f

def worstKey (lo hi : E → K) (e f : E) : K := if f = e then hi e else lo f

variable (src dst : E → V) (lo hi : E → K) (required : E → Prop)
variable {key : E → K} {present : E → Prop} (e : E)

theorem best_earlier (h : admissible lo hi required key present) {u v : V}
    (huv : earlier src dst (bestKey lo hi e) (fun f => f = e ∨ required f) e u v) :
    earlier src dst key present e u v := by
  obtain ⟨f, hp, hlt, endpoints⟩ := huv
  have hne : f ≠ e := by
    intro eq
    subst f
    exact (lt_irrefl _) hlt
  have before : hi f < lo e := by simpa [bestKey, hne] using hlt
  exact ⟨f, h.2 f (hp.resolve_left hne), (h.1 f).2.trans_lt (before.trans_le (h.1 e).1),
    endpoints⟩

theorem worst_earlier (h : admissible lo hi required key present) {u v : V}
    (huv : earlier src dst key present e u v) :
    earlier src dst (worstKey lo hi e) (fun _ => True) e u v := by
  obtain ⟨f, _, hlt, endpoints⟩ := huv
  have hne : f ≠ e := fun eq => (lt_irrefl _) (eq ▸ hlt)
  have before : lo f < hi e := (h.1 f).1.trans_lt (hlt.trans_le (h.1 e).2)
  exact ⟨f, trivial, by simpa [worstKey, hne] using before, endpoints⟩

/-- The best scenario is selected exactly when an admissible scenario selects
the edge. "Selected" is Kruskal's predecessor-connectivity test. -/
theorem sometimes_selected (horder : ∀ f, lo f ≤ hi f) :
    (∃ key present, admissible lo hi required key present ∧ selected src dst key present e) ↔
      selected src dst (bestKey lo hi e) (fun f => f = e ∨ required f) e := by
  constructor
  · rintro ⟨key, present, h, _, hn⟩
    exact ⟨Or.inl rfl, fun walk => hn
      (ReflTransGen.mono (fun _ _ => best_earlier src dst lo hi required e h) walk)⟩
  · intro h
    refine ⟨_, _, ⟨?_, fun _ hr => Or.inr hr⟩, h⟩
    intro f
    by_cases he : f = e
    · subst f
      exact ⟨by simp [bestKey], by simpa [bestKey] using horder e⟩
    · exact ⟨by simpa [bestKey, he] using horder f, by simp [bestKey, he]⟩

/-- Mandatory presence and selection in the worst scenario are together
equivalent to selection in every admissible scenario. -/
theorem always_selected (horder : ∀ f, lo f ≤ hi f) :
    (∀ key present, admissible lo hi required key present → selected src dst key present e) ↔
      required e ∧ selected src dst (worstKey lo hi e) (fun _ => True) e := by
  constructor
  · intro hall
    refine ⟨(hall lo required ⟨fun f => ⟨le_rfl, horder f⟩, fun _ h => h⟩).1, ?_⟩
    apply hall
    refine ⟨?_, fun _ _ => trivial⟩
    intro f
    by_cases he : f = e
    · subst f
      exact ⟨by simpa [worstKey] using horder e, by simp [worstKey]⟩
    · exact ⟨by simp [worstKey, he], by simpa [worstKey, he] using horder f⟩
  · rintro ⟨he, _, hn⟩ key present h
    exact ⟨h.2 e he, fun walk => hn
      (ReflTransGen.mono (fun _ _ => worst_earlier src dst lo hi required e h) walk)⟩

end RangeSpanningForest
