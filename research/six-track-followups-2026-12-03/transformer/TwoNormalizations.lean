import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

namespace TwoNormalizations

noncomputable def sigmoid (t : ℝ) : ℝ := Real.exp t / (1 + Real.exp t)

theorem sigmoid_neg (t : ℝ) : sigmoid (-t) = 1 - sigmoid t := by
  unfold sigmoid
  rw [Real.exp_neg]
  have h : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have h₁ : 1 + Real.exp t ≠ 0 := by positivity
  have h₂ : 1 + (Real.exp t)⁻¹ ≠ 0 := by positivity
  field_simp
  ring

theorem sigmoid_mono : Monotone sigmoid := by
  intro x y h
  unfold sigmoid
  have hxy := Real.exp_le_exp.mpr h
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

noncomputable def bend (u : ℝ) : ℝ := u * (1 - u ^ 2) / (2 * (1 + u ^ 2))

theorem doubling_identity (t : ℝ) :
    sigmoid (2 * t) - sigmoid t = bend (2 * sigmoid t - 1) := by
  have heq : Real.exp (2 * t) = Real.exp t ^ 2 := by
    rw [show 2 * t = t + t by ring, Real.exp_add, pow_two]
  unfold bend sigmoid
  rw [heq]
  have h₀ : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
  have h₁ : 1 + Real.exp t ≠ 0 := by positivity
  have h₂ : 1 + Real.exp t ^ 2 ≠ 0 := by positivity
  have h₃ : 1 + (2 * (Real.exp t / (1 + Real.exp t)) - 1) ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem bend_mono_interval {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 7 / 15) : bend u ≤ bend v := by
  have hv₀ : 0 ≤ v := hu.trans huv
  have hu₇ : u ≤ 7 / 15 := huv.trans hv
  have hsum : (u + v) ^ 2 ≤ (14 / 15 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hprod : (u * v) ^ 2 ≤ ((7 / 15 : ℝ) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by
      simpa [pow_two] using mul_le_mul hu₇ hv hv₀ (by norm_num : (0 : ℝ) ≤ 7 / 15)) 2
  have hpos : 0 ≤ 1 - (u + v) ^ 2 - (u * v) ^ 2 := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    u * (1 - u ^ 2) * (2 * (1 + v ^ 2)) ≤
        u * (1 - u ^ 2) * (2 * (1 + v ^ 2)) +
          2 * (v - u) * (1 - (u + v) ^ 2 - (u * v) ^ 2) := by
            exact le_add_of_nonneg_right
              (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr huv)) hpos)
    _ = v * (1 - v ^ 2) * (2 * (1 + u ^ 2)) := by ring

noncomputable def inputZ (t a : ℝ) : ℝ := 1 / 4 + sigmoid t - sigmoid (a * t)

noncomputable def lowZ : ℝ := inputZ 1 2
noncomputable def highZ : ℝ := inputZ (-1) 2

theorem input_reflection (t a : ℝ) : inputZ (-t) a = 1 / 2 - inputZ t a := by
  unfold inputZ
  rw [mul_neg, sigmoid_neg t, sigmoid_neg (a * t)]
  ring

theorem input_bounds {t a : ℝ}
    (htlo : -1 ≤ t) (hthi : t ≤ 1) (halo : 1 ≤ a) (hahi : a ≤ 2) :
    lowZ ≤ inputZ t a ∧ inputZ t a ≤ highZ := by
  have e_upper : Real.exp 1 < 11 / 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have sigma1 : sigmoid 1 ≤ 11 / 15 := by
    unfold sigmoid
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have sigma0 : sigmoid 0 = 1 / 2 := by norm_num [sigmoid, Real.exp_zero]
  have aux (s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
      0 ≤ sigmoid (a * s) - sigmoid s ∧
        sigmoid (a * s) - sigmoid s ≤ sigmoid (2 * 1) - sigmoid 1 := by
    have h₁ := sigmoid_mono (show s ≤ a * s by nlinarith [mul_nonneg (sub_nonneg.mpr halo) hs])
    have h₂ := sigmoid_mono (mul_le_mul_of_nonneg_right hahi hs)
    have h₃ := sigmoid_mono hs
    have h₄ := sigmoid_mono hs₁
    have hgap := bend_mono_interval (u := 2 * sigmoid s - 1) (v := 2 * sigmoid 1 - 1)
      (by linarith) (by linarith) (by linarith)
    rw [← doubling_identity, ← doubling_identity] at hgap
    constructor <;> linarith
  have hpos (s : ℝ) (hs : 0 ≤ s) (hs₁ : s ≤ 1) :
      lowZ ≤ inputZ s a ∧ inputZ s a ≤ 1 / 4 := by
    obtain ⟨h₁, h₂⟩ := aux s hs hs₁
    unfold lowZ inputZ
    simp only [mul_one] at h₂ ⊢
    constructor <;> linarith only [h₁, h₂]
  have hlo : lowZ ≤ 1 / 4 := by
    unfold lowZ inputZ
    have h := sigmoid_mono (show (1 : ℝ) ≤ 2 * 1 by norm_num)
    exact sub_le_iff_le_add.mpr (add_le_add_left h _)
  have hhigh : highZ = 1 / 2 - lowZ := input_reflection 1 2
  rw [hhigh]
  by_cases ht : 0 ≤ t
  · obtain ⟨h₁, h₂⟩ := hpos t ht hthi
    constructor <;> linarith only [h₁, h₂, hlo]
  · obtain ⟨h₁, h₂⟩ := hpos (-t) (by linarith) (by linarith)
    have href : inputZ t a = 1 / 2 - inputZ (-t) a := by simpa using input_reflection (-t) a
    rw [href]
    constructor <;> linarith only [h₁, h₂, hlo]

theorem endpoint_rational_bounds :
    1 / 10 < lowZ ∧ lowZ < 101 / 1000 ∧ 399 / 1000 < highZ ∧ highZ < 2 / 5 := by
  have h₀ : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h₁ : Real.exp 1 < (2719 / 1000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h₂ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2718 / 1000) h₀.le 2
  have h₃ := pow_le_pow_left₀ (Real.exp_pos 1).le h₁.le 2
  have eh : Real.exp (2 * 1) = Real.exp 1 ^ 2 := by
    rw [show (2 : ℝ) * 1 = 1 + 1 by ring, Real.exp_add, pow_two]
  have bounds {s x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hxs : x ≤ Real.exp s) (hsy : Real.exp s ≤ y) :
      x / (1 + x) ≤ sigmoid s ∧ sigmoid s ≤ y / (1 + y) := by
    unfold sigmoid
    constructor
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
    · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith
  obtain ⟨ha, hb⟩ := bounds (by norm_num) (by norm_num) h₀.le h₁.le
  obtain ⟨hc, hd⟩ := bounds (s := 2 * 1) (x := (2718 / 1000) ^ 2) (y := (2719 / 1000) ^ 2)
    (by norm_num) (by norm_num) (by rwa [eh]) (by rwa [eh])
  have hhigh : highZ = 1 / 4 + (sigmoid (2 * 1) - sigmoid 1) := by
    unfold highZ inputZ
    rw [show (2 : ℝ) * (-1) = -(2 * 1) by ring, sigmoid_neg, sigmoid_neg]
    ring
  unfold lowZ inputZ
  rw [hhigh]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

noncomputable def c : ℝ := 1 / 16
noncomputable def competitor : ℝ := 3 / 64
noncomputable def variance (x y z : ℝ) : ℝ :=
  let average := (x + y + z) / 3
  ((x - average) ^ 2 + (y - average) ^ 2 + (z - average) ^ 2) / 3

theorem variance_nonnegative (x y z : ℝ) : 0 ≤ variance x y z := by
  unfold variance
  positivity

theorem variance_closed_form (x y z : ℝ) :
    variance x y z = (2 / 9) * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - x * z - y * z) := by
  unfold variance
  ring

noncomputable def denom1 (z : ℝ) : ℝ := Real.sqrt (variance z 0 c + 1 / 16)

theorem denom1_pos (z : ℝ) : 0 < denom1 z :=
  Real.sqrt_pos.2 (by linarith [variance_nonnegative z 0 c])

theorem denom1_sq (z : ℝ) :
    denom1 z ^ 2 =
      (2 / 9) * (z - competitor) ^ 2 + (1 / 144) * (z - competitor) + 1165 / 18432 := by
  unfold denom1
  rw [Real.sq_sqrt (by linarith [variance_nonnegative z 0 c])]
  unfold variance competitor c
  ring

noncomputable def unshiftedGap (z : ℝ) : ℝ := (z - competitor) / denom1 z

theorem unshiftedGap_mono {x y : ℝ}
    (hx : competitor ≤ x) (hxy : x ≤ y) : unshiftedGap x ≤ unshiftedGap y := by
  let u := x - competitor
  let v := y - competitor
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have huv : u ≤ v := by dsimp [u, v]; linarith
  have hd : 0 ≤ (v - u) * ((1 / 144) * u * v + (1165 / 18432) * (u + v)) :=
    mul_nonneg (sub_nonneg.mpr huv) (by positivity)
  have hcross : u ^ 2 * denom1 y ^ 2 ≤ v ^ 2 * denom1 x ^ 2 := by
    rw [denom1_sq, denom1_sq]
    change u ^ 2 * ((2 / 9) * v ^ 2 + (1 / 144) * v + 1165 / 18432) ≤
      v ^ 2 * ((2 / 9) * u ^ 2 + (1 / 144) * u + 1165 / 18432)
    linarith only [hd]
  unfold unshiftedGap
  apply (div_le_div_iff₀ (denom1_pos x) (denom1_pos y)).mpr
  change u * denom1 y ≤ v * denom1 x
  apply (sq_le_sq₀ (mul_nonneg hu (denom1_pos y).le) (mul_nonneg hv (denom1_pos x).le)).mp
  simpa [mul_pow] using hcross

/-- A common shift in the second pre-normalization vector leaves all output gaps fixed.
    These three coordinates use that freedom to omit the first mean. -/
noncomputable def denom2 (z k : ℝ) : ℝ :=
  Real.sqrt (variance (z / denom1 z) (c / (4 * denom1 z))
    (competitor / denom1 z + k) + 1 / 16)

theorem denom2_pos (z k : ℝ) : 0 < denom2 z k := by
  apply Real.sqrt_pos.2
  linarith [variance_nonnegative (z / denom1 z) (c / (4 * denom1 z))
    (competitor / denom1 z + k)]

noncomputable def firstMargin (z k : ℝ) : ℝ := ((z - c / 4) / denom1 z) / denom2 z k
noncomputable def secondMargin (z k : ℝ) : ℝ := (unshiftedGap z - k) / denom2 z k
noncomputable def critical : ℝ := unshiftedGap lowZ

theorem positive_radius_iff {k : ℝ} :
    (∀ t a : ℝ, -1 ≤ t → t ≤ 1 → 1 ≤ a → a ≤ 2 →
      0 < firstMargin (inputZ t a) k ∧ 0 < secondMargin (inputZ t a) k) ↔ k < critical := by
  constructor
  · intro h
    have tight := (h 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    have hp := (div_pos_iff_of_pos_right (denom2_pos lowZ k)).mp tight
    exact sub_pos.mp hp
  · intro h t a htlo hthi halo hahi
    have hz := (input_bounds htlo hthi halo hahi).1
    have hlo : competitor ≤ lowZ := by
      unfold competitor
      linarith [endpoint_rational_bounds.1]
    have hb := unshiftedGap_mono hlo hz
    constructor
    · unfold firstMargin
      exact div_pos (div_pos (by unfold c; linarith [hz, endpoint_rational_bounds.1])
        (denom1_pos _)) (denom2_pos _ _)
    · unfold secondMargin
      exact div_pos (sub_pos.mpr (h.trans_le hb)) (denom2_pos _ _)

theorem endpoint_tie : secondMargin lowZ critical = 0 := by
  simp [secondMargin, critical]

theorem endpoint_flip {k : ℝ} (h : critical < k) : secondMargin lowZ k < 0 :=
  div_neg_of_neg_of_pos (sub_neg.mpr h) (denom2_pos _ _)

theorem safe_one_fifth : (1 / 5 : ℝ) < critical := by
  have hd : denom1 (1 / 10) < 51 / 200 := by
    have hh : denom1 (1 / 10) ^ 2 < (51 / 200 : ℝ) ^ 2 := by
      rw [denom1_sq]
      norm_num [competitor]
    nlinarith [denom1_pos (1 / 10)]
  have hk : (1 / 5 : ℝ) < unshiftedGap (1 / 10) := by
    apply (lt_div_iff₀ (denom1_pos _)).mpr
    unfold competitor
    linarith
  exact hk.trans_le (unshiftedGap_mono (by norm_num [competitor]) endpoint_rational_bounds.1.le)

theorem independent_box_reversal :
    (lowZ - competitor) / denom1 highZ < 1 / 5 := by
  have hv : (399 / 1000 : ℝ) < highZ := endpoint_rational_bounds.2.2.1
  have he : (3 / 10 : ℝ) < denom1 highZ := by
    have hsq : ((3 / 10 : ℝ) ^ 2) < denom1 highZ ^ 2 := by
      rw [denom1_sq]
      unfold competitor
      nlinarith [sq_nonneg (highZ - 399 / 1000)]
    nlinarith [denom1_pos highZ]
  apply (div_lt_iff₀ (denom1_pos _)).mpr
  unfold competitor
  linarith [endpoint_rational_bounds.2.1]

theorem denom2_sq (z k : ℝ) : denom2 z k ^ 2 =
    (variance z 0 c - c ^ 2 / 8) / denom1 z ^ 2
      + (2 / 9) * k ^ 2 + (2 / 9) * k * (5 * c / 4 - z) / denom1 z + 1 / 16 := by
  unfold denom2
  have h := variance_nonnegative (z / denom1 z) (c / (4 * denom1 z))
    (competitor / denom1 z + k)
  rw [Real.sq_sqrt (by linarith only [h])]
  simp only [variance_closed_form]
  unfold competitor c
  have hr := (denom1_pos z).ne'
  generalize denom1 z = r at hr ⊢
  field_simp [hr]
  ring

theorem denom2_upper {z k : ℝ} (hz₀ : 1 / 10 ≤ z) (hz₁ : z ≤ 2 / 5)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1 / 5) : denom2 z k < 13 / 20 := by
  have hV : variance z 0 c ≤ variance (2 / 5) 0 c := by
    simp only [variance_closed_form, c]
    nlinarith [mul_nonneg (sub_nonneg.mpr hz₁)
      (show 0 ≤ (2 / 5 : ℝ) + z - 1 / 16 by linarith)]
  have hr : denom1 z ^ 2 = variance z 0 c + 1 / 16 := by
    unfold denom1
    exact Real.sq_sqrt (by linarith [variance_nonnegative z 0 c])
  have hfrac : variance z 0 c / denom1 z ^ 2 ≤ 17 / 50 := by
    apply (div_le_iff₀ (pow_pos (denom1_pos z) 2)).mpr
    rw [hr]
    norm_num [variance_closed_form, c] at hV ⊢
    linarith
  have hbase : (variance z 0 c - c ^ 2 / 8) / denom1 z ^ 2 ≤
      variance z 0 c / denom1 z ^ 2 :=
    div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have hcross : (2 / 9) * k * (5 * c / 4 - z) / denom1 z ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by unfold c; linarith)) (denom1_pos z).le
  have hksq := pow_le_pow_left₀ hk₀ hk₁ 2
  have hsq : denom2 z k ^ 2 < (13 / 20 : ℝ) ^ 2 := by
    rw [denom2_sq]
    linarith only [hfrac, hbase, hcross, hksq]
  nlinarith [denom2_pos z k]

theorem quantitative_margin {t a k : ℝ}
    (htlo : -1 ≤ t) (hthi : t ≤ 1) (halo : 1 ≤ a) (hahi : a ≤ 2)
    (hklo : 0 ≤ k) (hkhi : k ≤ 1 / 5) :
    1 / 78 < firstMargin (inputZ t a) k ∧ 1 / 78 < secondMargin (inputZ t a) k := by
  let z := inputZ t a
  have hz := input_bounds htlo hthi halo hahi
  have hzlo : 1 / 10 ≤ z := endpoint_rational_bounds.1.le.trans hz.1
  have hzhi : z ≤ 2 / 5 := hz.2.trans endpoint_rational_bounds.2.2.2.le
  have hg : (5 / 24 : ℝ) < unshiftedGap (1 / 10) := by
    have hr : denom1 (1 / 10) < 51 / 200 := by
      have hs : denom1 (1 / 10) ^ 2 < (51 / 200 : ℝ) ^ 2 := by
        rw [denom1_sq]
        norm_num [competitor]
      nlinarith [denom1_pos (1 / 10)]
    apply (lt_div_iff₀ (denom1_pos _)).mpr
    unfold competitor
    linarith
  have hgz := hg.trans_le (unshiftedGap_mono (by norm_num [competitor]) hzlo)
  have hD := denom2_upper hzlo hzhi hklo hkhi
  have hsecond : (1 / 78 : ℝ) < secondMargin z k := by
    apply (lt_div_iff₀ (denom2_pos z k)).mpr
    linarith only [hD, hgz, hkhi]
  have hfirst : secondMargin z k ≤ firstMargin z k := by
    apply div_le_div_of_nonneg_right _ (denom2_pos z k).le
    have hl := div_le_div_of_nonneg_right
      (show z - competitor ≤ z - c / 4 by unfold c competitor; linarith) (denom1_pos z).le
    unfold unshiftedGap
    linarith only [hl, hklo]
  exact ⟨hsecond.trans_le hfirst, hsecond⟩

noncomputable def normalized (x y z value : ℝ) : ℝ :=
    (value - (x + y + z) / 3) / Real.sqrt (variance x y z + 1 / 16)

theorem normalized_shift (x y z value shift : ℝ) :
    normalized (x + shift) (y + shift) (z + shift) (value + shift) = normalized x y z value := by
  have h : variance (x + shift) (y + shift) (z + shift) = variance x y z := by
    simp only [variance_closed_form]
    ring
  unfold normalized
  rw [h]
  ring

theorem normalized_difference (x y z left right : ℝ) :
    normalized x y z left - normalized x y z right =
      (left - right) / Real.sqrt (variance x y z + 1 / 16) := by
  unfold normalized
  rw [← sub_div]
  ring

/-- The reduced margins equal those of LayerNorm, a residual mixing of the competitors,
    a single additive edit, and a second LayerNorm. -/
theorem composed_margins (z k : ℝ) :
    let y₀ := normalized z 0 c z
    let y₁ := normalized z 0 c 0
    let y₂ := normalized z 0 c c
    let v₀ := y₀
    let v₁ := (3 * y₁ + y₂) / 4
    let v₂ := (y₁ + 3 * y₂) / 4 + k
    normalized v₀ v₁ v₂ v₀ - normalized v₀ v₁ v₂ v₁ = firstMargin z k ∧
    normalized v₀ v₁ v₂ v₀ - normalized v₀ v₁ v₂ v₂ = secondMargin z k := by
  let shift := -(z + c) / 3 / denom1 z
  let w₀ := z / denom1 z
  let w₁ := c / (4 * denom1 z)
  let w₂ := competitor / denom1 z + k
  have h₀ : normalized z 0 c z = w₀ + shift := by
    unfold normalized w₀ shift denom1
    ring
  have h₁ : (3 * normalized z 0 c 0 + normalized z 0 c c) / 4 = w₁ + shift := by
    change (3 * ((0 - (z + 0 + c) / 3) / denom1 z) +
      (c - (z + 0 + c) / 3) / denom1 z) / 4 = w₁ + shift
    unfold w₁ shift
    field_simp [(denom1_pos z).ne']
    ring
  have h₂ : (normalized z 0 c 0 + 3 * normalized z 0 c c) / 4 + k = w₂ + shift := by
    change (((0 - (z + 0 + c) / 3) / denom1 z) +
      3 * ((c - (z + 0 + c) / 3) / denom1 z)) / 4 + k = w₂ + shift
    unfold w₂ shift competitor c
    field_simp [(denom1_pos z).ne']
    ring
  dsimp only
  rw [h₁, h₂, h₀]
  simp only [normalized_shift, normalized_difference]
  constructor
  · unfold firstMargin denom2 w₀ w₁ w₂
    congr 1
    field_simp [(denom1_pos z).ne']
    ring
  · unfold secondMargin unshiftedGap denom2 w₀ w₁ w₂
    congr 1
    field_simp [(denom1_pos z).ne']
    ring

theorem rational_edit_flip : secondMargin lowZ (11 / 50) < 0 := by
  apply endpoint_flip
  have hr : (1 / 4 : ℝ) ≤ denom1 lowZ := by
    unfold denom1
    rw [show (1 / 4 : ℝ) = Real.sqrt (1 / 16) by
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [variance_nonnegative lowZ 0 c])
  unfold critical unshiftedGap
  apply (div_lt_iff₀ (denom1_pos _)).mpr
  unfold competitor
  linarith only [hr, endpoint_rational_bounds.2.1]

end TwoNormalizations

#print axioms TwoNormalizations.positive_radius_iff
#print axioms TwoNormalizations.endpoint_tie
#print axioms TwoNormalizations.endpoint_flip
#print axioms TwoNormalizations.safe_one_fifth
#print axioms TwoNormalizations.independent_box_reversal
#print axioms TwoNormalizations.quantitative_margin
#print axioms TwoNormalizations.composed_margins
#print axioms TwoNormalizations.rational_edit_flip
