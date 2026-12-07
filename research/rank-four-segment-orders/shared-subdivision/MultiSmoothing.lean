import Mathlib.Tactic

namespace RankFourMultiSmoothing

noncomputable def slopeThrough (p q hp hq : ℝ) : ℝ :=
  (hq-hp)/(q-p)

theorem slopeDifferenceAnchorCoefficient (p q r : ℝ) (hq : q ≠ p) (hr : r ≠ p)
    (hqr : q ≠ r) : 1/(r-p) - 1/(q-p) ≠ 0 := by
  have eq : 1/(r-p) - 1/(q-p) = (q-r)/((r-p)*(q-p)) := by
    field_simp [sub_ne_zero.mpr hq, sub_ne_zero.mpr hr]
  rw [eq]
  exact div_ne_zero (sub_ne_zero.mpr hqr) (mul_ne_zero (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hq))

theorem pinnedSlopeNonzero (p q h : ℝ) (hq : q ≠ p) (hh : h ≠ 0) :
    slopeThrough p q 0 h ≠ 0 := by
  unfold slopeThrough
  simp [div_ne_zero hh (sub_ne_zero.mpr hq)]

/-- Two offset lines passing through the same moving anchor
    meet there whenever their first-order slopes differ. -/
theorem commonAnchorIsUnique (η x h a b u : ℝ)
    (hη : η ≠ 0) (hab : a ≠ b)
    (meet : η * (h + a*(u-x)) = η * (h + b*(u-x))) : u=x := by
  have diff : η*(a-b)*(u-x) = 0 := by nlinarith only [meet]
  have nonzero : η*(a-b) ≠ 0 := mul_ne_zero hη (sub_ne_zero.mpr hab)
  exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_left nonzero)

/-- An extra power at the marked anchor makes the displacement
    linear in the small parameter when slopes separate one order sooner. -/
theorem higherOrderDisplacement (δ c E ε : ℝ)
    (hc : 0 < c) (hε : 0 < ε)
    (slope offset : ℝ) (hs : c*ε ≤ (abs slope))
    (hd : (abs offset) ≤ E*ε^2) (eq : slope*δ=offset) :
      (abs δ) ≤ (E/c)*ε := by
  have le₁ : c*ε*(abs δ) ≤ (abs offset) := by
    calc
      c*ε*(abs δ) ≤ (abs slope) * (abs δ) := mul_le_mul_of_nonneg_right hs (abs_nonneg δ)
      _ = (abs offset) := by rw [← abs_mul, eq]
  have le₂ : (abs δ) * (c*ε) ≤ E*ε^2 := by
    rw [mul_comm]
    exact le₁.trans hd
  have le₃ := (le_div_iff₀ (mul_pos hc hε)).2 le₂
  have hrewrite : E*ε^2/(c*ε) = (E/c)*ε := by
    field_simp [ne_of_gt hc, ne_of_gt hε]
    ring
  rwa [hrewrite] at le₃

open scoped BigOperators

/-- A row-span certificate turns a common projected-displacement bound
    into a positive lower bound. The finite set is the terminal edge set. -/
theorem radiusFromRowSpan {ι : Type*} [Fintype ι]
    (row slope weight displacement : ι → ℝ) (ρ C M : ℝ)
    (hρ : 0 ≤ ρ) (hC : 0 < C) (hM : 0 < M)
    (hrow : ∀ f, row f = displacement f * slope f)
    (hδ : ∀ f, |displacement f| ≤ ρ) (hs : ∀ f, |slope f| ≤ M)
    (hcomb : M = |∑ f, weight f * row f|)
    (hnorm : (∑ f, |weight f|) ≤ C) :
    1 / C ≤ ρ := by
  have rowBound (f : ι) : |row f| ≤ ρ * M := by
    rw [hrow f, abs_mul]
    exact mul_le_mul (hδ f) (hs f) (abs_nonneg _) hρ
  have bound : M ≤ (C * ρ) * M := calc
    M = |∑ f, weight f * row f| := hcomb
    _ ≤ ∑ f, |weight f * row f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ f, |weight f|) * (ρ * M) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun f _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (rowBound f) (abs_nonneg _)
    _ ≤ C * (ρ * M) := mul_le_mul_of_nonneg_right hnorm (mul_nonneg hρ hM.le)
    _ = (C * ρ) * M := (mul_assoc _ _ _).symm
  have unitBound : 1 ≤ C * ρ :=
    (mul_le_mul_right hM).1 (by simpa only [one_mul] using bound)
  exact (div_le_iff₀ hC).2 (by simpa only [mul_comm ρ C] using unitBound)

/-- Cancel the three directions in the six-contact example. -/
theorem anchoredTriangleProduct (a b c u v t mx my mz : ℝ)
    (hx : mx ≠ 0) (hy : my ≠ 0) (hz : mz ≠ 0)
    (hxy : mx * (u - a) = my * (u - b))
    (hyz : my * (v - b) = mz * (v - c))
    (hzx : mz * (t - c) = mx * (t - a)) :
    (u - a) * (v - b) * (t - c) = (b - u) * (c - v) * (t - a) := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hx hy) hz)
  calc
    mx * my * mz * ((u - a) * (v - b) * (t - c)) =
        (mx * (u - a)) * (my * (v - b)) * (mz * (t - c)) := by ring
    _ = (my * (u - b)) * (mz * (v - c)) * (mx * (t - a)) := by
      rw [hxy, hyz, hzx]
    _ = mx * my * mz * ((b - u) * (c - v) * (t - a)) := by ring

/-- The three returning colors have disjoint closed abscissa intervals. -/
theorem cyclicThreeSlotOrder (a b c : ℝ) (hab : a < b) (hbc : b < c) :
    a < (a + b) / 2 ∧ (a + b) / 2 < b ∧
      b < (b + 2*c) / 3 ∧ (b + 2*c) / 3 < c ∧ c < 2*c - a := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The interior third virtual mark leaves its two contacts on the same side. -/
theorem repeatedFirstInMiddle (c : ℝ) (h0 : 0 < c) (h1 : c < 1) :
    c < (1 + (1+c/2)*c) / (2+c/2) ∧
      1/2 < (1 + (1+c/2)*c) / (2+c/2) := by
  have hd : 0 < 2+c/2 := by linarith
  constructor
  · apply (lt_div_iff₀ hd).2
    nlinarith only [h1]
  · apply (lt_div_iff₀ hd).2
    nlinarith only [h0, sq_nonneg c]

/-- The closing abscissa for an adjacent directed-cycle edge is strictly
    inside its gap, and supplies the required remaining factor. -/
theorem closingCycleGap (a b D : ℝ) (hD : D < 0) :
    let x := (D*a - b)/(D-1)
    D*(x-a) = x-b ∧ (a < b → a < x ∧ x < b) ∧ (b < a → b < x ∧ x < a) := by
  have hd : 0 < 1-D := by linarith
  have hd' : D-1 ≠ 0 := by linarith
  have repr : (D*a-b)/(D-1) = ((-D)*a+b)/(1-D) := by
    field_simp [hd.ne', hd']
    ring
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hd']
    ring
  · intro h
    rw [repr]
    refine ⟨(lt_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_⟩
    · nlinarith only [h]
    · nlinarith only [mul_pos (neg_pos.mpr hD) (sub_pos.mpr h)]
  · intro h
    rw [repr]
    refine ⟨(lt_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_⟩
    · nlinarith only [mul_pos (neg_pos.mpr hD) (sub_pos.mpr h)]
    · nlinarith only [h]

/-- Agreement of the two affine coefficient orders puts the crossing to
    the left of the chosen separator, after normalizing it to x = 0. -/
theorem agreementCrossesLeft (m n b c : ℝ) (hm : m < n) (hb : b < c) :
    (c-b)/(m-n) < 0 :=
  div_neg_of_pos_of_neg (sub_pos.mpr hb) (sub_neg.mpr hm)

theorem disagreementCrossesRight (m n b c : ℝ) (hm : m < n) (hb : c < b) :
    0 < (c-b)/(m-n) :=
  div_pos_of_neg_of_neg (sub_neg.mpr hb) (sub_neg.mpr hm)

theorem positiveBetween (a b t : ℝ) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (ht' : t < 1) :
    0 < (1-t)*a + t*b :=
  add_pos (mul_pos (sub_pos.mpr ht') ha) (mul_pos ht hb)

end RankFourMultiSmoothing
