import Mathlib.Tactic

namespace RankFourLargeRays

theorem rescale_preserves_order {s t l : ℝ} (hs : 0 < 1 + l * s)
    (ht : 0 < 1 + l * t) (h : s < t) :
    s / (1 + l*s) < t / (1 + l*t) := by
  apply (div_lt_div_iff₀ hs ht).2
  nlinarith

theorem threeConesDisjoint {x y u v : ℝ} (hx : 0 < x) (hu : 0 < u) (hv : 0 < v)
    (hup : 2*y - 3*x = 7*u) (hdown : 3*x + 2*y = -7*v) : False := by linarith

theorem upperReceiver {loX loY hiX hiY slope intercept : ℝ}
    (hlx : loX < 0) (hly : loX < loY) (hln : loY < 0)
    (hhx : 0 < hiX) (hhy : hiX < hiY) (hhu : hiY < 2*hiX)
    (hl : loY = slope*loX + intercept) (hh : hiY = slope*hiX + intercept) :
    0 < slope ∧ slope < 2 ∧ 0 < intercept := by
  have hd : 0 < hiX-loX := by linarith
  have hp : 0 < slope * (hiX - loX) := by nlinarith
  have hq : 0 < (2-slope) * (hiX - loX) := by nlinarith
  refine ⟨pos_of_mul_pos_left hp hd.le, sub_pos.mp (pos_of_mul_pos_left hq hd.le), ?_⟩
  by_cases hm : slope ≤ 1
  · nlinarith [mul_nonneg (sub_nonneg.mpr hm) hhx.le]
  · nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (neg_nonneg.mpr hlx.le)]

theorem steepReceiver {x₀ y₀ x₁ y₁ m b : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hy₀ : y₀ < -2*x₀) (hy₁ : 2*x₁ < y₁)
    (h₀ : y₀ = m*x₀+b) (h₁ : y₁ = m*x₁+b) (hne : x₀ ≠ x₁) :
    (2 < m ∧ b < 0) ∨ (m < -2 ∧ 0 < b) := by
  rcases lt_or_gt_of_ne hne with hd | hd
  · have hp : 0 < (m-2)*(x₁-x₀) := by nlinarith
    have hm : 2 < m := sub_pos.mp (pos_of_mul_pos_left hp (sub_pos.mpr hd).le)
    exact Or.inl ⟨hm, by nlinarith [mul_pos (show 0 < m by linarith) hx₀]⟩
  · have hp : 0 < (-m-2)*(x₀-x₁) := by nlinarith
    have hm : m < -2 := by linarith [pos_of_mul_pos_left hp (sub_pos.mpr hd).le]
    exact Or.inr ⟨hm, by nlinarith [mul_pos (show 0 < -m by linarith) hx₁]⟩

theorem oppositeHeights {m b p c q d x y : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hc : 0 < c)
    (hq : q < 0) (hq₂ : -2 < q) (hd : d < 0)
    (hmain : (2 < m ∧ b < 0) ∨ (m < -2 ∧ 0 < b))
    (crossAbove : m*x+b = p*x+c) (crossBelow : m*y+b = q*y+d) :
    0 < m*x+b ∧ m*y+b < 0 := by
  rcases hmain with hmain | hmain
  · have hx : 0 < x := by
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ m-p by linarith) (neg_nonneg.mpr hn)]
    constructor
    · nlinarith [mul_pos hp hx]
    · rcases le_or_gt y 0 with hy | hy
      · nlinarith [mul_nonneg (show 0 ≤ m by linarith) (neg_nonneg.mpr hy)]
      · nlinarith [mul_pos (show 0 < -q by linarith) hy]
  · have hy : 0 < y := by
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ q-m by linarith) (neg_nonneg.mpr hn)]
    constructor
    · rcases le_or_gt x 0 with hx | hx
      · nlinarith [mul_nonneg (show 0 ≤ -m by linarith) (neg_nonneg.mpr hx)]
      · nlinarith [mul_pos hp hx]
    · nlinarith [mul_pos (show 0 < -q by linarith) hy]

end RankFourLargeRays
