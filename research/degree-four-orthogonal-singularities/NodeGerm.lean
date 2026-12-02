import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic

open Filter Topology

namespace NodeGerm

/-- Equation transmitted by the two multiplication cells, with complementary inputs. -/
theorem balance_eq_crossing (x y : ℝ) :
    x * (1 - x) = y * (1 - y) ↔ (x - y) * (1 - x - y) = 0 := by
  constructor <;> intro h <;> nlinarith

/-- Linear inverse of the two centered coordinates at x = y = 1/2. -/
theorem crossing_chart_inverse (u v : ℝ) :
    (1 + u - v) / 2 - (1 - u - v) / 2 = u ∧
      1 - (1 + u - v) / 2 - (1 - u - v) / 2 = v := by
  constructor <;> ring

def Velocity (a b : ℝ) : Prop :=
  ∃ f g : ℝ → ℝ, f 0 = 0 ∧ g 0 = 0 ∧
    HasDerivAt f a 0 ∧ HasDerivAt g b 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), f t * g t = 0

/-- The first-order velocities of actual arcs in the node are exactly the two axes. -/
theorem velocity_iff (a b : ℝ) : Velocity a b ↔ a * b = 0 := by
  constructor
  · rintro ⟨f, g, hf0, hg0, hf, hg, hfg⟩
    have hlim :
        Tendsto (fun t : ℝ => (t⁻¹ * f t) * (t⁻¹ * g t)) (𝓝[>] (0 : ℝ)) (𝓝 (a * b)) := by
      simpa [hf0, hg0, smul_eq_mul] using
        hf.tendsto_slope_zero_right.mul hg.tendsto_slope_zero_right
    have heq : (fun t : ℝ => (t⁻¹ * f t) * (t⁻¹ * g t)) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => 0) := by
      filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with t ht
      calc
        (t⁻¹ * f t) * (t⁻¹ * g t) = (t⁻¹ * t⁻¹) * (f t * g t) := by ring
        _ = 0 := by rw [ht, mul_zero]
    exact tendsto_nhds_unique hlim ((tendsto_congr' heq).2 tendsto_const_nhds)
  · intro h
    refine ⟨fun t => a * t, fun t => b * t, by simp, by simp, ?_, ?_, ?_⟩
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul a
    · simpa using (hasDerivAt_id (0 : ℝ)).const_mul b
    · exact Filter.Eventually.of_forall fun t => by
        calc
          (a * t) * (b * t) = (a * b) * (t * t) := by ring
          _ = 0 := by rw [h, zero_mul]

theorem velocity_not_additive :
    Velocity 1 0 ∧ Velocity 0 1 ∧ ¬ Velocity 1 1 := by
  simp [velocity_iff]

end NodeGerm

#print axioms NodeGerm.balance_eq_crossing
#print axioms NodeGerm.crossing_chart_inverse
#print axioms NodeGerm.velocity_iff
#print axioms NodeGerm.velocity_not_additive
