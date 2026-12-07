import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourCubicTriangles

/-- The constraints come from two separated two-mark blocks on one line.
The anchors have order a < d and the retained marks have coordinates 0, 1. -/
theorem lowerFirstIff {r m : ℝ} (hm : 0 < m) (hne : m ≠ 1) :
    (∃ a d : ℝ, a < d ∧ a < 1 ∧ 0 < d ∧ a-r = m*(d-r)) ↔
      (1 < m ∧ 0 < r) ∨ (m < 1 ∧ r < 1) := by
  constructor
  · rintro ⟨a, d, order, upper, lower, relation⟩
    have product : (m-1)*(d-r) < 0 := by nlinarith only [order, relation]
    rcases lt_or_gt_of_ne hne with small | large
    · have dr : 0 < d-r := pos_of_mul_neg_right product (sub_nonpos.mpr small.le)
      have ar := mul_pos hm dr
      right
      exact ⟨small, by linarith only [ar, upper, relation]⟩
    · have dr : d-r < 0 := neg_of_mul_neg_right product (sub_nonneg.mpr large.le)
      left
      exact ⟨large, by linarith only [dr, lower]⟩
  · rintro (⟨large, left⟩ | ⟨small, right⟩)
    · let d := min r 1 / 2
      let a := r + m*(d-r)
      have ld : 0 < d := by dsimp [d]; linarith only [lt_min left zero_lt_one]
      have right_d : d < r := by dsimp [d]; linarith only [min_le_left r (1 : ℝ), left]
      have du : d < 1 := by dsimp [d]; linarith only [min_le_right r (1 : ℝ)]
      have order : a < d := by
        dsimp [a]
        nlinarith only [mul_neg_of_pos_of_neg (sub_pos.mpr large) (sub_neg.mpr right_d)]
      exact ⟨a, d, order, order.trans du, ld, by dsimp [a]; ring⟩
    · let a := (max 0 r + 1) / 2
      let d := r + (a-r)/m
      have au : a < 1 := by dsimp [a]; linarith only [max_lt zero_lt_one right]
      have la : 0 < a := by dsimp [a]; linarith only [le_max_left (0 : ℝ) r]
      have ar : 0 < a-r := by dsimp [a]; linarith only [le_max_right (0 : ℝ) r, right]
      have order : a < d := by
        dsimp [d]
        have strict := mul_lt_of_lt_one_right ar small
        have bound : a-r < (a-r)/m := (lt_div_iff₀ hm).2 (by simpa [mul_comm] using strict)
        linarith only [bound]
      exact ⟨a, d, order, au, la.trans order, by dsimp [d]; field_simp [hm.ne']; ring⟩

private theorem chordSigns {l h : ℝ} (hne : l ≠ h) :
    ((l < h ∧ 0 < -l/(h-l)) ∨ (h < l ∧ -l/(h-l) < 1)) ↔ l < 0 ∨ h < 0 := by
  rcases lt_or_gt_of_ne hne with lh | hl
  · have comparison : 0 < -l/(h-l) ↔ l < 0 := by
      rw [lt_div_iff₀ (sub_pos.mpr lh), zero_mul, neg_pos]
    constructor
    · rintro (⟨_, bound⟩ | ⟨wrong, _⟩)
      · exact Or.inl (comparison.mp bound)
      · exact (lt_asymm lh wrong).elim
    · intro neg
      exact Or.inl ⟨lh, comparison.mpr (neg.elim id (lt_trans lh))⟩
  · have comparison : -l/(h-l) < 1 ↔ h < 0 := by
      rw [div_lt_iff_of_neg (sub_neg.mpr hl)]
      constructor <;> intro x <;> linarith
    constructor
    · rintro (⟨wrong, _⟩ | ⟨_, bound⟩)
      · exact (lt_asymm hl wrong).elim
      · exact Or.inr (comparison.mp bound)
    · intro neg
      exact Or.inr ⟨hl, comparison.mpr (neg.elim (lt_trans hl) id)⟩

/-- For equal-side mutual singletons, l and h are the signed chord
orientations at the two retained anchors, after multiplying by the sign
of the remote side. Ordering the anchors this way needs a negative end. -/
theorem orientedChordIff {l h m : ℝ} (hm : 0 < m) (hlh : l ≠ h)
    (up : 1 < m ↔ l < h) (down : m < 1 ↔ h < l) :
    (∃ a d : ℝ, a < d ∧ a < 1 ∧ 0 < d ∧
      a-(-l/(h-l)) = m*(d-(-l/(h-l)))) ↔ l < 0 ∨ h < 0 := by
  have hne : m ≠ 1 := by
    intro eq
    rcases lt_or_gt_of_ne hlh with small | large
    · exact (lt_irrefl 1) (eq ▸ up.mpr small)
    · exact (lt_irrefl 1) (eq ▸ down.mpr large)
  rw [lowerFirstIff hm hne, up, down]
  exact chordSigns hlh

/-- A negative mutual height makes both local parameters negative. The
coefficient ratio has its order dictated by the two remote heights. -/
theorem mutualBelowRatio {b e y : ℝ} (hb : 0 < b) (he : 0 < e) (hy : y < 0) :
    let m := (b*(e-y))/(e*(b-y))
    0 < m ∧ (1 < m ↔ e < b) ∧ (m < 1 ↔ b < e) := by
  dsimp
  have base := mul_pos he (sub_pos.mpr (hy.trans hb))
  have top := mul_pos hb (sub_pos.mpr (hy.trans he))
  refine ⟨div_pos top base, ?_, ?_⟩
  · rw [lt_div_iff₀ base, one_mul]
    constructor
    · intro H
      have p : 0 < (b-e)*(-y) := by nlinarith only [H]
      exact sub_pos.mp (pos_of_mul_pos_left p (neg_nonneg.mpr hy.le))
    · intro H
      nlinarith only [mul_pos (sub_pos.mpr H) (neg_pos.mpr hy)]
  · rw [div_lt_iff₀ base, one_mul]
    constructor
    · intro H
      have p : 0 < (e-b)*(-y) := by nlinarith only [H]
      exact sub_pos.mp (pos_of_mul_pos_left p (neg_nonneg.mpr hy.le))
    · intro H
      nlinarith only [mul_pos (sub_pos.mpr H) (neg_pos.mpr hy)]

private abbrev Point := ℝ × ℝ
private def det (u v : Point) : ℝ := u.1*v.2-u.2*v.1
private def minus (u v : Point) : Point := (u.1-v.1, u.2-v.2)
private def side (u v p : Point) : ℝ := det (minus v u) (minus p u)

theorem chordDifference (U V R S : Point) :
    side R S V-side R S U = side U V R-side U V S := by
  unfold side det minus
  ring

theorem sharedZIdentities (z v p q : ℝ) :
    side (0,z) (v,1-v) (p,0) = (p-v)*z+p*v-p ∧
    side (0,z) (v,1-v) (0,q) = v*(q-z) ∧
    -side (p,0) (0,q) (0,z) = p*(z-q) ∧
    -side (p,0) (0,q) (v,1-v) = q*(v-p)+p*(1-v) := by
  unfold side det minus
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem sharedBothIdentities (u v p q : ℝ) :
    side (u,0) (0,v) (p,0) = v*(u-p) ∧
    side (u,0) (0,v) (0,q) = u*(v-q) ∧
    side (p,0) (0,q) (u,0) = q*(p-u) ∧
    side (p,0) (0,q) (0,v) = p*(q-v) := by
  unfold side det minus
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

example :
    side (0,3) (-4,-5) (4,0) = 44 ∧ side (0,3) (-4,-5) (0,-2) = 20 ∧
    side (4,0) (0,-2) (0,3) = -20 ∧ side (4,0) (0,-2) (-4,-5) = 4 := by
  norm_num [side, det, minus]

end RankFourCubicTriangles
