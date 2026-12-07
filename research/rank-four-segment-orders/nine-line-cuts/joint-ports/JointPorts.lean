import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourJointPorts

theorem twoCuts {x₁ x₂ y₁ y₂ : ℝ} :
    (x₁ < x₂ ∧ y₁ < y₂) ↔
      ∃ s t : ℝ, x₁ < s ∧ s < x₂ ∧ y₁ < t ∧ t < y₂ := by
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(x₁+x₂)/2, (y₁+y₂)/2, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨s, t, hs₁, hs₂, ht₁, ht₂⟩
    exact ⟨lt_trans hs₁ hs₂, lt_trans ht₁ ht₂⟩

theorem prefixBelow {S : Set ℝ} (hne : S.Nonempty) (hbounded : BddBelow S) (t : ℝ) :
    (∃ z ∈ S, z < t) ↔ sInf S < t :=
  (csInf_lt_iff hbounded hne).symm

theorem prefixAbove {S : Set ℝ} (hne : S.Nonempty) (hbounded : BddAbove S) (t : ℝ) :
    (∃ z ∈ S, t < z) ↔ t < sSup S :=
  (lt_csSup_iff hbounded hne).symm

theorem increasingThreshold (R : ℝ → ℝ → Prop) {s t : ℝ} (hst : s ≤ t) :
    {y | ∃ x, x < s ∧ R x y} ⊆ {y | ∃ x, x < t ∧ R x y} := by
  rintro y ⟨x, hx, hxy⟩
  exact ⟨x, lt_of_lt_of_le hx hst, hxy⟩

theorem monotoneLevelInterval {f : ℝ → ℝ} (hf : Monotone f)
    {a x b y : ℝ} (hax : a ≤ x) (hxb : x ≤ b) (ha : f a = y) (hb : f b = y) :
    f x = y := by
  exact le_antisymm (hb ▸ hf hxb) (ha ▸ hf hax)

theorem crossCompare {p q r s : ℝ} (hq : 0 < q) (hs : 0 < s) :
    p / q < r / s ↔ p * s < r * q :=
  div_lt_div_iff₀ hq hs

theorem tangentBlocks {x : ℝ} (h : 0 < x) : 2 - x ≤ 1 / x := by
  apply (le_div_iff₀ h).mpr
  nlinarith [sq_nonneg (x-1)]

theorem jointOrderRatio {bl br cl cr dl dr : ℝ}
    (hb : 0 < bl) (hbb : bl < br) (hcc : cr < cl)
    (hdd : dl < dr) (hd : dl < 1) (hdc : cl < dl) :
    bl * ((dl-cl)/(1-cl)) < br * ((dr-cr)/(1-cr)) := by
  have hcl : 0 < 1-cl := by linarith
  have hcr : 0 < 1-cr := by linarith
  have h₁ : (dl-cl)/(1-cl) < (dl-cr)/(1-cr) := by
    apply (div_lt_div_iff₀ hcl hcr).mpr
    nlinarith [mul_pos (sub_pos.mpr hd) (sub_pos.mpr hcc)]
  have h₂ : (dl-cr)/(1-cr) < (dr-cr)/(1-cr) := by
    exact (div_lt_div_iff_of_pos_right hcr).mpr (by linarith)
  have first : 0 < (dl-cl)/(1-cl) := div_pos (sub_pos.mpr hdc) hcl
  have middle := mul_lt_mul_of_pos_right hbb first
  have last := mul_lt_mul_of_pos_left (lt_trans h₁ h₂) (lt_trans hb hbb)
  exact lt_trans middle last

theorem parabolicStep {x : ℝ} (h : (1/2 : ℝ) < x) :
    (3*x-1)/(4*x-1) - 1/2 = (x-1/2)/(1+4*(x-1/2)) := by
  have hn : 4*x-1 ≠ 0 := by linarith
  have he : 1+4*(x-1/2) = 4*x-1 := by ring
  rw [he]
  field_simp [hn]; ring

theorem parabolicNonincrease {b : ℝ} (hb : (1/4 : ℝ) < b) :
    (3*b-1)/(4*b-1) ≤ b := by
  apply (div_le_iff₀ (show 0 < 4*b-1 by linarith)).mpr
  nlinarith [sq_nonneg (2*b-1)]

theorem biasedSeam {ain dout b c : ℝ} (ha : ain < 1) (hd : 0 < dout)
    (hb : b < 1) (hc : 0 < c) (h : dout+(1-dout)*b < ain*c) : b < c := by
  nlinarith [mul_pos hd (sub_pos.mpr hb), mul_pos (sub_pos.mpr ha) hc]

theorem finiteDescentImpossible {ι : Type*} [Fintype ι] [Nonempty ι]
    (v : ι → ℝ) (next : ι → ι) (h : ∀ i, v (next i) < v i) : False := by
  classical
  let values := Finset.univ.image v
  have hne : values.Nonempty := by
    let i : ι := Classical.choice inferInstance
    exact ⟨v i, Finset.mem_image_of_mem v (Finset.mem_univ i)⟩
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem values hne)
  have hn : v (next i) ∈ values := Finset.mem_image_of_mem v (Finset.mem_univ (next i))
  have hm := Finset.min'_le values (v (next i)) hn
  rw [← hi] at hm
  exact (not_lt_of_ge hm) (h i)

#print axioms twoCuts
#print axioms prefixBelow
#print axioms prefixAbove
#print axioms increasingThreshold
#print axioms monotoneLevelInterval
#print axioms crossCompare
#print axioms tangentBlocks
#print axioms jointOrderRatio
#print axioms parabolicStep
#print axioms parabolicNonincrease
#print axioms biasedSeam
#print axioms finiteDescentImpossible

end RankFourJointPorts
