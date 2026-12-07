import TwoSeparator

namespace RankFourSeparator

theorem threePointAlignment (q₁ q₂ q₃ p₁ p₂ p₃ : Point)
    (hq : det (shift q₂ q₁) (shift q₃ q₁) ≠ 0)
    (hp : det (shift p₂ p₁) (shift p₃ p₁) ≠ 0) :
    ∃ f : Point → Point, Function.Bijective f ∧
      (∀ x y t, f (combo x y t) = combo (f x) (f y) t) ∧
      f q₁ = p₁ ∧ f q₂ = p₂ ∧ f q₃ = p₃ := by
  let a := align q₁ (shift q₂ q₁) (shift q₃ q₁) p₁ (shift p₂ p₁) (shift p₃ p₁)
  let b := align p₁ (shift p₂ p₁) (shift p₃ p₁) q₁ (shift q₂ q₁) (shift q₃ q₁)
  have hba : Function.LeftInverse b a := fun x => align_inverse _ _ _ _ _ _ x hq hp
  have hab : Function.RightInverse b a := fun x => align_inverse _ _ _ _ _ _ x hp hq
  refine ⟨a, ⟨hba.injective, hab.surjective⟩, align_affine _ _ _ _ _ _, ?_, ?_, ?_⟩
  · simpa [a, frame] using
      aligns_frames q₁ (shift q₂ q₁) (shift q₃ q₁) p₁ (shift p₂ p₁) (shift p₃ p₁)
        hq 0 0
  · simpa [a, frame, shift] using
      aligns_frames q₁ (shift q₂ q₁) (shift q₃ q₁) p₁ (shift p₂ p₁) (shift p₃ p₁)
        hq 1 0
  · simpa [a, frame, shift] using
      aligns_frames q₁ (shift q₂ q₁) (shift q₃ q₁) p₁ (shift p₂ p₁) (shift p₃ p₁)
        hq 0 1

theorem contactDirectionTestInjective (p d e : Point) (c : ℝ)
    (hc : c ≠ 0) (hde : det d e ≠ 0) :
    Function.Injective (fun t : ℝ => det d (p.1 + t * c * e.1, p.2 + t * c * e.2)) := by
  intro t s h
  have eqn (r : ℝ) :
      det d (p.1 + r * c * e.1, p.2 + r * c * e.2) =
        det d p + r * (c * det d e) := by
    simp [det]
    ring
  dsimp at h
  rw [eqn t, eqn s] at h
  exact mul_right_cancel₀ (mul_ne_zero hc hde) (add_left_cancel h)

theorem fullTriangleOneContactEach (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : 2 + a + b ≤ 4) :
    a = 1 ∧ b = 1 := by omega

theorem noOpposingExteriorSplit (corners a b : ℕ)
    (h : corners = 2) (ha : 1 ≤ a) :
    ¬ (corners + a ≤ 2 ∧ b ≤ 2) := by omega

theorem oppositeHeavyEnds (aX aY aZ bX bY bZ : ℕ)
    (haX : 1 ≤ aX) (haY : 1 ≤ aY) (haZ : 1 ≤ aZ)
    (hbX : 1 ≤ bX) (hbY : 1 ≤ bY) (hbZ : 1 ≤ bZ)
    (capX : aX + bX ≤ 3) (capY : aY + bY ≤ 2) (capZ : aZ + bZ ≤ 3)
    (totalA : 4 ≤ aX + aY + aZ) (totalB : 4 ≤ bX + bY + bZ) :
    aY = 1 ∧ bY = 1 ∧
      ((aX = 2 ∧ bX = 1 ∧ aZ = 1 ∧ bZ = 2) ∨
       (aX = 1 ∧ bX = 2 ∧ aZ = 2 ∧ bZ = 1)) := by omega

theorem rightExteriorRatio (a b : ℝ) (ha : a < 1) (hb : 0 < b)
    (hne : a ≠ b) : 1 < a * (1 - b) / (a - b) ↔ b < a := by
  have num : 0 < b * (1 - a) := mul_pos hb (by linarith)
  rcases lt_or_gt_of_ne hne with h | h
  · have den : a - b < 0 := sub_neg.mpr h
    have hr : ¬ 1 < a * (1 - b) / (a - b) := by
      intro e
      have e' := (lt_div_iff_of_neg den).1 e
      nlinarith only [num, e']
    exact iff_of_false hr (not_lt_of_gt h)
  · have den : 0 < a - b := sub_pos.mpr h
    have hr : 1 < a * (1 - b) / (a - b) := by
      apply (lt_div_iff₀ den).2
      nlinarith only [num]
    exact iff_of_true hr h

theorem rightProbeThreshold (u v : ℝ) (hu : u < 1) (hv : 0 < v) :
    (∃ a b : ℝ, a < u ∧ v < b ∧ a ≠ b ∧ 1 < a * (1 - b) / (a - b)) ↔ v < u := by
  constructor
  · rintro ⟨a, b, hau, hvb, hne, h⟩
    exact hvb.trans (((rightExteriorRatio a b (hau.trans hu) (hv.trans hvb) hne).1 h).trans hau)
  · intro h
    let b := (2 * v + u) / 3
    let a := (v + 2 * u) / 3
    have hab : b < a := by dsimp [b, a]; linarith
    have hvb : v < b := by dsimp [b]; linarith
    have hau : a < u := by dsimp [a]; linarith
    exact ⟨a, b, hau, hvb, hab.ne',
      (rightExteriorRatio a b (hau.trans hu) (hv.trans hvb) hab.ne').2 hab⟩

#print axioms threePointAlignment
#print axioms contactDirectionTestInjective
#print axioms fullTriangleOneContactEach
#print axioms noOpposingExteriorSplit
#print axioms oppositeHeavyEnds
#print axioms rightProbeThreshold

end RankFourSeparator
