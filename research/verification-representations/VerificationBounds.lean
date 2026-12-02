import Mathlib.Tactic

namespace VerificationBounds

/-- Squared norm of the shifted Wilson symbol H(k) - 3 gamma5. -/
theorem shifted_symbol_bound (x y z w : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    (x + y + z + w)^2 + (1 - x^2) + (1 - y^2) + (1 - z^2) + (1 - w^2) ≤ 16 := by
  have pair {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : a * b ≤ 1 := by
    calc
      a * b ≤ |a * b| := le_abs_self _
      _ = |a| * |b| := abs_mul a b
      _ ≤ 1 := by simpa using mul_le_mul ha hb (abs_nonneg b) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith [pair hx hy, pair hx hz, pair hx hw, pair hy hz, pair hy hw, pair hz hw]

/-- The diagonal noncentral blocks have squared gap at least 1/4.
The first t coordinate stands for an axis whose fine momentum is noncentral. -/
theorem noncentral_squared_gap (h t u v w : ℝ)
    (h0 : 0 ≤ h) (ht0 : 1/2 ≤ t) (ht1 : t ≤ 2)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 2) (hv0 : 0 ≤ v) (hv1 : v ≤ 2)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 2) :
    1/4 ≤ h^2 * (t*(2-t)+u*(2-u)+v*(2-v)+w*(2-w)) +
      (1 + h * (t+u+v+w-2))^2 := by
  have ht : 0 ≤ t := by linarith
  let T := t+u+v+w
  let W := t*(2-t)+u*(2-u)+v*(2-v)+w*(2-w)
  change 1/4 ≤ h^2 * W + (1 + h * (T-2))^2
  by_cases big : 2 ≤ T
  · have hprod : 0 ≤ h * (T - 2) := mul_nonneg h0 (sub_nonneg.mpr big)
    have hW : 0 ≤ W := by
      dsimp [W]
      exact add_nonneg (add_nonneg (add_nonneg
        (mul_nonneg ht (sub_nonneg.mpr ht1)) (mul_nonneg hu0 (sub_nonneg.mpr hu1)))
        (mul_nonneg hv0 (sub_nonneg.mpr hv1))) (mul_nonneg hw0 (sub_nonneg.mpr hw1))
    have hm : 1 ≤ (1+h*(T-2))^2 := by nlinarith [sq_nonneg (h*(T-2))]
    exact (by norm_num : (1/4 : ℝ) ≤ 1).trans
      (hm.trans (le_add_of_nonneg_left (mul_nonneg (sq_nonneg h) hW)))
  · have hW : 2*T - T^2 ≤ W := by
      dsimp [T, W]
      nlinarith [mul_nonneg ht hu0, mul_nonneg ht hv0, mul_nonneg ht hw0,
        mul_nonneg hu0 hv0, mul_nonneg hu0 hw0, mul_nonneg hv0 hw0]
    have hh : h*(1-h) ≤ 1/4 := by nlinarith [sq_nonneg (h-1/2)]
    have hfac : 0 ≤ 2*(2-T) := by linarith
    have hT : 1/2 ≤ T := by dsimp [T]; linarith
    calc
      1/4 ≤ T/2 := by linarith
      _ ≤ 1-2*(2-T)*(h*(1-h)) := by
        nlinarith [mul_nonneg hfac (sub_nonneg.mpr hh)]
      _ = h^2*(2*T-T^2) + (1+h*(T-2))^2 := by ring
      _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hW (sq_nonneg h)) _

def poleFreeFactor (r q s w K a bb bc bu uc : ℝ) : ℝ :=
  r * (1 + 2*s*bc + s^2*K*(bb-a^2)) + 2*s*w*uc
    + 2*s^2*w*K*(bu-a*q) + s^2*w^2*K

/-- Cleared Clifford Schur factor without division by the central gap.
The final argument of the norm expansion is |u|^2 = r + q^2. -/
theorem pole_free_factor_identity (r q s w K a bb bc bu uc : ℝ) :
    r * poleFreeFactor r q s w K a bb bc bu uc =
      s^2*K*(r^2*bb + 2*r*w*bu + w^2*(r+q^2) - (r*a+w*q)^2)
        + r^2*(1+2*s*bc) + 2*s*r*w*uc := by
  unfold poleFreeFactor
  ring

def enoughForBox (q h k variance g : ℚ) : Prop :=
  (g+h^2/2)^2 + h^2 + variance*k^2 < q^2

/-- Three rational margins, using pi < 22/7 and the conservative s constant. -/
theorem original_interpolation_margins :
    enoughForBox (484/1000) (22/168) (1/64) 25 (4502/10000) ∧
    enoughForBox (459/1000) (22/336) (1/128) 25 (4502/10000) ∧
    enoughForBox (4524/10000) (22/672) (1/256) 25 (4502/10000) := by
  norm_num [enoughForBox]

/-- The same vertex tests suffice when the s-direction Lipschitz bound is 8. -/
theorem stronger_interpolation_margins :
    enoughForBox (484/1000) (22/168) (1/64) 16 (4504/10000) ∧
    enoughForBox (459/1000) (22/336) (1/128) 16 (4504/10000) ∧
    enoughForBox (4524/10000) (22/672) (1/256) 16 (4504/10000) := by
  norm_num [enoughForBox]

end VerificationBounds

#print axioms VerificationBounds.noncentral_squared_gap
#print axioms VerificationBounds.pole_free_factor_identity
#print axioms VerificationBounds.stronger_interpolation_margins
