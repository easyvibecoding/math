import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Logic.Relation

/-!
# Propagation of equilibrium coefficients

Only the linear-algebra step with two remaining independent directions and
the abstract connected propagation argument are formalized here. The graph
Jacobian, its projective coordinates and its local rings are treated in the
accompanying manuscript.
-/

namespace OrthogonalDegree

variable {K E M : Type*}

theorem two_remaining_coefficients [Field K] [AddCommGroup M] [Module K M]
    (x y z : M) (a b c : K)
    (hxy : ∀ s t : K, s • x + t • y = 0 → s = 0 ∧ t = 0)
    (balance : c • z + (a • x + b • y) = 0) (zero_c : c = 0) :
    a = 0 ∧ b = 0 := by
  apply hxy
  simpa [zero_c] using balance

theorem coefficients_zero_of_reachable [Zero K]
    (touch : E → E → Prop) (stress : E → K) {start finish : E}
    (reach : Relation.ReflTransGen touch start finish)
    (spread : ∀ ⦃e f : E⦄, touch e f → stress e = 0 → stress f = 0)
    (zero_at_start : stress start = 0) : stress finish = 0 := by
  induction reach with
  | refl => exact zero_at_start
  | tail _ step ih => exact spread step ih

theorem coefficients_proportional [Field K]
    (touch : E → E → Prop) (first second : E → K) (start : E)
    (reachable : ∀ e, Relation.ReflTransGen touch start e)
    (spread : ∀ c : K, ∀ ⦃e f : E⦄, touch e f →
      first e - c * second e = 0 → first f - c * second f = 0)
    (nonzero_at_start : second start ≠ 0) :
    ∃ c : K, ∀ e, first e = c * second e := by
  let c := first start / second start
  have hzero : first start - c * second start = 0 := by
    rw [div_mul_cancel₀ _ nonzero_at_start, sub_self]
  refine ⟨c, fun e => sub_eq_zero.mp ?_⟩
  exact coefficients_zero_of_reachable touch (fun f => first f - c * second f)
    (reachable e) (spread c) hzero

end OrthogonalDegree

#print axioms OrthogonalDegree.two_remaining_coefficients
#print axioms OrthogonalDegree.coefficients_zero_of_reachable
#print axioms OrthogonalDegree.coefficients_proportional
