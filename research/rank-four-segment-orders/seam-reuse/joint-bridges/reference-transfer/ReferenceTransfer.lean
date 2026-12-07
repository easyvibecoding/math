import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourReferenceTransfer

abbrev Point := ℝ × ℝ

def det (u v : Point) : ℝ :=
  u.1*v.2 - u.2*v.1

/-- The parameterization of the carrier between its two marked hits,
in coordinates translated by the common reference pivot. -/
def carrier (u v : Point) (a b t : ℝ) : Point :=
  (a*(1-t)*u.1+b*t*v.1, a*(1-t)*u.2+b*t*v.2)

theorem orientedAreaProduct (u v : Point) (a b t s : ℝ) :
    det u (carrier u v a b t) * det v (carrier u v a b s) =
      a*b*(t*(s-1))*(det u v)^2 := by
  unfold det carrier
  ring

theorem exteriorTransfersSide (u v : Point) {a b t s : ℝ}
    (huv : det u v ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (outside : (t < 0 ∧ s < 0) ∨ (1 < t ∧ 1 < s)) :
    0 < det u (carrier u v a b t) * det v (carrier u v a b s) := by
  have tails : 0 < t*(s-1) := by
    rcases outside with h | h
    · exact mul_pos_of_neg_of_neg h.1 (sub_neg.mpr (h.2.trans zero_lt_one))
    · exact mul_pos (zero_lt_one.trans h.1) (sub_pos.mpr h.2)
  rw [orientedAreaProduct]
  exact mul_pos (mul_pos (mul_pos ha hb) tails) (sq_pos_of_ne_zero huv)

theorem composeOrientedSides {a b c : ℝ} (ab : 0 < a*b) (bc : 0 < b*c) :
    0 < a*c := by
  have p : 0 < (a*c)*(b*b) := by
    calc
      0 < (a*b)*(b*c) := mul_pos ab bc
      _ = (a*c)*(b*b) := by ring
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg b))) p

theorem sameAndOppositeComparisonTransfer {p₀ p₁ q₀ q₁ : ℝ}
    (pPreserved : 0 < p₀*p₁) (qPreserved : 0 < q₀*q₁) :
    (0 < p₀*q₀ ↔ 0 < p₁*q₁) ∧ (p₀*q₀ < 0 ↔ p₁*q₁ < 0) := by
  have p : 0 < (p₀*q₀)*(p₁*q₁) := by
    calc
      0 < (p₀*p₁)*(q₀*q₁) := mul_pos pPreserved qPreserved
      _ = (p₀*q₀)*(p₁*q₁) := by ring
  rcases mul_pos_iff.mp p with bothPositive | bothNegative
  · exact ⟨⟨fun _ => bothPositive.2, fun _ => bothPositive.1⟩,
      ⟨fun h => False.elim ((not_lt_of_ge bothPositive.1.le) h),
       fun h => False.elim ((not_lt_of_ge bothPositive.2.le) h)⟩⟩
  · exact ⟨⟨fun h => False.elim ((not_lt_of_ge bothNegative.1.le) h),
       fun h => False.elim ((not_lt_of_ge bothNegative.2.le) h)⟩,
      ⟨fun _ => bothNegative.2, fun _ => bothNegative.1⟩⟩

/-- The two outgoing marks on the common reference must lie beyond the
same end of its two pivots. Signals strictly between the parallel input
references obstruct both choices. -/
theorem betweenParallelReferencesNoCommonJoin {p q bx by' : ℝ}
    (hp : 0 < p) (hq₀ : 0 < q) (hq₁ : q < 1)
    (xOutside : ¬ (0 ≤ p ∧ p ≤ bx)) (yOutside : ¬ (by' ≤ q ∧ q ≤ 1))
    (split : (bx < 0 ∧ by' < 0) ∨ (1 < bx ∧ 1 < by'))
    (hp₁ : p < 1) : False := by
  rcases split with left | right
  · exact yOutside ⟨(left.2.trans hq₀).le, hq₁.le⟩
  · exact xOutside ⟨hp.le, (hp₁.trans right.1).le⟩

def reuseArea (d w x f : ℝ) : ℝ :=
  (1-w-d)*f - w*(x-d)

theorem bypassSignOnLargeBranch {a b d w f : ℝ}
    (ha : 1 < a) (hab : a < b) (hd : d < 1) (hw : w < 0) (hf : 0 < f) :
    0 < reuseArea d w (a-(a/b)*f) f := by
  have hb : 0 < b := zero_lt_one.trans (ha.trans hab)
  have fraction : a/b < 1 := (div_lt_one hb).2 hab
  let k := (1-d)/w-1
  have slope : k < -1 := by
    dsimp [k]
    linarith only [div_neg_of_pos_of_neg (sub_pos.mpr hd) hw]
  have gap : 0 < a-d+(-(a/b)-k)*f := by
    have opening : 0 < a-d := sub_pos.mpr (hd.trans ha)
    have tilt : 0 < -(a/b)-k := sub_pos.mpr (slope.trans (neg_lt_neg fraction))
    exact add_pos opening (mul_pos tilt hf)
  have factor : reuseArea d w (a-(a/b)*f) f = -w*(a-d+(-(a/b)-k)*f) := by
    unfold reuseArea
    dsimp [k]
    field_simp [hb.ne', hw.ne]
    ring
  rw [factor]
  exact mul_pos (neg_pos.mpr hw) gap

theorem reuseCounterexampleAreas :
    reuseArea (3/5) (-1/2) (1/3) (1/6) = 1/60 ∧
    reuseArea (3/5) (-3/4) (1/3) (1/6) = -1/120 := by
  norm_num [reuseArea]

#print axioms exteriorTransfersSide
#print axioms composeOrientedSides
#print axioms sameAndOppositeComparisonTransfer
#print axioms betweenParallelReferencesNoCommonJoin
#print axioms bypassSignOnLargeBranch
#print axioms reuseCounterexampleAreas

end RankFourReferenceTransfer
