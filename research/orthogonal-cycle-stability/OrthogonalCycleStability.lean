import OrthogonalCycleObstructions

/-! Quantitative bounds for cyclic three-dimensional orthogonality. -/

open Matrix OrthogonalEmbeddability OrthogonalCycleObstructions
open scoped BigOperators Matrix

namespace OrthogonalCycleStability

noncomputable def vectorNorm (x : Vec) : ℝ :=
  ‖(WithLp.equiv 2 Vec).symm x‖

noncomputable def separation (x y : Vec) : ℝ := vectorNorm (x ×₃ y)

private theorem norm_nonneg' (x : Vec) : 0 ≤ vectorNorm x := norm_nonneg _

private theorem norm_sq (x : Vec) : vectorNorm x ^ 2 = x ⬝ᵥ x := by
  rw [vectorNorm, PiLp.norm_eq_of_L2, Real.sq_sqrt]
  · simp [dotProduct, Real.norm_eq_abs, sq_abs, pow_two]
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem unit_norm {x : Vec} (hx : x ⬝ᵥ x = 1) : vectorNorm x = 1 := by
  have hx := (norm_sq x).trans hx
  nlinarith [norm_nonneg' x]

private theorem norm_add' (x y : Vec) :
    vectorNorm (x + y) ≤ vectorNorm x + vectorNorm y :=
  norm_add_le _ _

private theorem norm_smul' (c : ℝ) (x : Vec) : vectorNorm (c • x) = |c| * vectorNorm x :=
  norm_smul c ((WithLp.equiv 2 Vec).symm x)

private theorem dot_abs_le (x y : Vec) :
    |x ⬝ᵥ y| ≤ vectorNorm x * vectorNorm y := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg' _) (norm_nonneg' _))).mp
  rw [sq_abs, mul_pow, norm_sq, norm_sq]
  have hn := sq_nonneg (separation x y)
  rwa [separation, norm_sq, cross_dot_cross, dotProduct_comm y x, ← pow_two,
    sub_nonneg] at hn

private theorem sep_sq (x y : Vec) :
    separation x y ^ 2 = (x ⬝ᵥ x) * (y ⬝ᵥ y) - (x ⬝ᵥ y) ^ 2 := by
  rw [separation, norm_sq, cross_dot_cross, dotProduct_comm y x, pow_two]

private theorem sep_nonneg (x y : Vec) : 0 ≤ separation x y := norm_nonneg' _

private theorem sep_symm (x y : Vec) : separation x y = separation y x := by
  have h := sep_sq x y
  rw [mul_comm (x ⬝ᵥ x), dotProduct_comm x y, ← sep_sq y x] at h
  have := (sq_eq_sq_iff_abs_eq_abs _ _).mp h
  simpa only [abs_of_nonneg (sep_nonneg x y), abs_of_nonneg (sep_nonneg y x)] using this

private theorem norm_cross_le (x y : Vec) :
    separation x y ≤ vectorNorm x * vectorNorm y := by
  apply (sq_le_sq₀ (sep_nonneg _ _) (mul_nonneg (norm_nonneg' _) (norm_nonneg' _))).mp
  rw [sep_sq, mul_pow, norm_sq, norm_sq]
  exact sub_le_self _ (sq_nonneg _)

private theorem absDot_le_one {x y : Vec} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    |x ⬝ᵥ y| ≤ 1 := by
  simpa only [unit_norm hx, unit_norm hy, mul_one] using dot_abs_le x y

private theorem sep_le_one {x y : Vec} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    separation x y ≤ 1 := by
  simpa only [unit_norm hx, unit_norm hy, mul_one] using norm_cross_le x y

private theorem dot_congr_left {x x' y : Vec} (hy : y ⬝ᵥ y = 1) :
    |x ⬝ᵥ y| ≤ |x' ⬝ᵥ y| + vectorNorm (x - x') := by
  have h := dot_abs_le (x - x') y
  rw [sub_dotProduct, unit_norm hy, mul_one] at h
  linarith only [abs_sub_abs_le_abs_sub (x ⬝ᵥ y) (x' ⬝ᵥ y), h]

private theorem dot_congr {x x' y y' : Vec}
    (hy : y ⬝ᵥ y = 1) (hx' : x' ⬝ᵥ x' = 1) :
    |x ⬝ᵥ y| ≤ |x' ⬝ᵥ y'| + (vectorNorm (x - x') + vectorNorm (y - y')) := by
  have first := dot_congr_left (x := x) (x' := x') hy
  have second := dot_congr_left (x := y) (x' := y') hx'
  rw [dotProduct_comm y x', dotProduct_comm y' x'] at second
  linarith only [first, second]

private theorem sep_congr_left {x x' y : Vec} (hy : y ⬝ᵥ y = 1) :
    separation x y ≤ separation x' y + vectorNorm (x - x') := by
  have h := norm_cross_le (x - x') y
  rw [unit_norm hy, mul_one] at h
  have add := norm_add' (x' ×₃ y) ((x - x') ×₃ y)
  have id : x' ×₃ y + (x - x') ×₃ y = x ×₃ y := by
    simpa only [LinearMap.map_add₂] using congrArg (fun v : Vec => v ×₃ y)
      (show x' + (x - x') = x by abel)
  rw [id] at add
  unfold separation at *
  exact add.trans (add_le_add_left h _)

private theorem sep_congr {x x' y y' : Vec}
    (hy : y ⬝ᵥ y = 1) (hx' : x' ⬝ᵥ x' = 1) :
    separation x y ≤ separation x' y' + (vectorNorm (x - x') + vectorNorm (y - y')) := by
  have first := sep_congr_left (x := x) (x' := x') hy
  have second := sep_congr_left (x := y) (x' := y') hx'
  rw [sep_symm y x', sep_symm y' x'] at second
  linarith only [first, second]

private theorem norm_sub_symm' (x y : Vec) :
    vectorNorm (x - y) = vectorNorm (y - x) := by
  have h : x - y = (-1 : ℝ) • (y - x) := by rw [neg_one_smul, neg_sub]
  rw [h, norm_smul']
  norm_num

private theorem repair {x s r : Vec} (hx : x ⬝ᵥ x = 1)
    (hsum : x = s + r) (horth : s ⬝ᵥ r = 0) (hr : vectorNorm r < 1) :
    ∃ t : ℝ, (t • s : Vec) ⬝ᵥ (t • s) = 1 ∧
      vectorNorm (t • s - x) ≤ 2 * vectorNorm r := by
  have hsq : vectorNorm s ^ 2 + vectorNorm r ^ 2 = 1 := by
    have h' : (s + r) ⬝ᵥ (s + r) = 1 := hsum ▸ hx
    rw [norm_sq, norm_sq]
    simpa only [dotProduct_add, add_dotProduct, horth, dotProduct_comm r s, add_zero, zero_add] using h'
  have hs_pos : 0 < vectorNorm s := by
    have hr_sq : vectorNorm r ^ 2 < 1 ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg' r) zero_le_one).mpr hr
    by_contra! hh
    have hz : vectorNorm s = 0 := le_antisymm hh (norm_nonneg' s)
    nlinarith only [hsq, hr_sq, hz]
  have hs_le : vectorNorm s ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg' s) zero_le_one).mp (by nlinarith only [hsq, sq_nonneg (vectorNorm r)])
  refine ⟨(vectorNorm s)⁻¹, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, ← norm_sq, pow_two]
    field_simp
  · have norm_diff :
        vectorNorm ((vectorNorm s)⁻¹ • s - s) = 1 - vectorNorm s := by
      have hv : (vectorNorm s)⁻¹ • s - s = ((vectorNorm s)⁻¹ - 1) • s := by
        rw [sub_smul, one_smul]
      rw [hv, norm_smul', abs_of_nonneg]
      · field_simp
      · have h := (le_div_iff₀ hs_pos).2 (one_mul (vectorNorm s) ▸ hs_le)
        simpa only [one_div, sub_nonneg] using h
    have bound := norm_add' ((vectorNorm s)⁻¹ • s - s) ((-1 : ℝ) • r)
    have vec_eq : (vectorNorm s)⁻¹ • s - s + ((-1 : ℝ) • r) =
        (vectorNorm s)⁻¹ • s - x := by rw [neg_one_smul, hsum]; abel
    rw [vec_eq, norm_diff, norm_smul', abs_neg, abs_one, one_mul] at bound
    have tr := norm_add' s r
    rw [← hsum, unit_norm hx] at tr
    linarith only [bound, tr]

private theorem project_one {x n : Vec} (hx : x ⬝ᵥ x = 1)
    (hn : n ⬝ᵥ n = 1) (h : |n ⬝ᵥ x| < 1) :
    ∃ y : Vec, y ⬝ᵥ y = 1 ∧ n ⬝ᵥ y = 0 ∧
      vectorNorm (y - x) ≤ 2 * |n ⬝ᵥ x| := by
  let r := (n ⬝ᵥ x) • n
  let s := x - r
  have nr : vectorNorm r = |n ⬝ᵥ x| := by simp [r, norm_smul', unit_norm hn]
  have ns : n ⬝ᵥ s = 0 := by simp [s, r, dotProduct_sub, dotProduct_smul, hn]
  have hs : s ⬝ᵥ r = 0 := by simp [r, dotProduct_smul, dotProduct_comm s n, ns]
  obtain ⟨t, ht, hdist⟩ := repair hx (show x = s + r by simp [s]) hs (nr ▸ h)
  exact ⟨t • s, ht, by simp [dotProduct_smul, ns], nr ▸ hdist⟩

private theorem project_two {x n p : Vec} (hx : x ⬝ᵥ x = 1)
    (hn : n ⬝ᵥ n = 1) (hp : p ⬝ᵥ p = 1) (horth : n ⬝ᵥ p = 0)
    (h : |n ⬝ᵥ x| + |p ⬝ᵥ x| < 1) :
    ∃ y : Vec, y ⬝ᵥ y = 1 ∧ n ⬝ᵥ y = 0 ∧ p ⬝ᵥ y = 0 ∧
      vectorNorm (y - x) ≤ 2 * (|n ⬝ᵥ x| + |p ⬝ᵥ x|) := by
  let r := (n ⬝ᵥ x) • n + (p ⬝ᵥ x) • p
  let s := x - r
  have nr : vectorNorm r ≤ |n ⬝ᵥ x| + |p ⬝ᵥ x| := by
    simpa only [norm_smul', unit_norm hn, unit_norm hp, mul_one, r] using
      norm_add' ((n ⬝ᵥ x) • n) ((p ⬝ᵥ x) • p)
  have hpn : p ⬝ᵥ n = 0 := (dotProduct_comm _ _).trans horth
  have ns : n ⬝ᵥ s = 0 := by simp [s, r, dotProduct_sub, dotProduct_add, dotProduct_smul, hn, horth]
  have ps : p ⬝ᵥ s = 0 := by simp [s, r, dotProduct_sub, dotProduct_add, dotProduct_smul, hp, hpn]
  have hs : s ⬝ᵥ r = 0 := by
    simp [r, dotProduct_add, dotProduct_smul, dotProduct_comm s n, dotProduct_comm s p, ns, ps]
  obtain ⟨t, ht, hdist⟩ := repair hx (show x = s + r by simp [s]) hs (nr.trans_lt h)
  exact ⟨t • s, ht, by simp [dotProduct_smul, ns], by simp [dotProduct_smul, ps],
    hdist.trans (mul_le_mul_of_nonneg_left nr (by norm_num))⟩

/-- Coordinates of two locally corrected frames give a reverse triangle bound. -/
private theorem corrected_step {a c p q b d : Vec}
    (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hp : p ⬝ᵥ p = 1)
    (hq : q ⬝ᵥ q = 1) (hb : b ⬝ᵥ b = 1) (hd : d ⬝ᵥ d = 1)
    (hca : c ⬝ᵥ a = 0) (hap : a ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (hcq : c ⬝ᵥ q = 0) (hpb : p ⬝ᵥ b = 0) (hqd : q ⬝ᵥ d = 0) :
    separation a b * |c ⬝ᵥ d| - |a ⬝ᵥ b| * |p ⬝ᵥ q| * separation c d
      ≤ |b ⬝ᵥ d| ∧ |a ⬝ᵥ b| = separation c b := by
  have hac : a ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hca
  have hpc : p ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hcp
  have hqc : q ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hcq
  let t := c ×₃ q
  have ht : t ⬝ᵥ t = 1 := by simp [t, cross_dot_cross, hc, hq, hcq, hqc]
  have hct : c ⬝ᵥ t = 0 := dot_self_cross _ _
  have hqt : q ⬝ᵥ t = 0 := dot_cross_self _ _
  have htq : t ⬝ᵥ q = 0 := (dotProduct_comm _ _).trans hqt
  have htc : t ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hct
  have a_energy := plane_energy ht hq hc htq htc hqc hca
  have q_energy := plane_energy ha hp hc hap hac hpc hcq
  rw [ha, dotProduct_comm q a] at a_energy
  rw [hq] at q_energy
  have hat : |a ⬝ᵥ t| = |p ⬝ᵥ q| := by
    rw [← sq_eq_sq_iff_abs_eq_abs, dotProduct_comm a t]
    linarith only [a_energy, q_energy]
  have d_energy := plane_energy hc ht hq hct hcq htq hqd
  have htd : |t ⬝ᵥ d| = separation c d := by
    have sep := sep_sq c d
    rw [hc, hd, one_mul] at sep
    rw [hd] at d_energy
    have h : (t ⬝ᵥ d)^2 = separation c d ^ 2 := by linarith only [d_energy, sep]
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp h).trans (abs_of_nonneg (sep_nonneg c d))
  have ad : a ⬝ᵥ d = (t ⬝ᵥ d) * (a ⬝ᵥ t) := by
    have eqn := congrArg (fun v : Vec => a ⬝ᵥ v) (plane_expand hc ht hq hct hcq htq hqd)
    simpa only [dotProduct_add, dotProduct_smul, smul_eq_mul, hac, mul_zero, zero_add] using eqn
  have b_energy := plane_energy ha hc hp hac hap hcp hpb
  rw [hb] at b_energy
  have hab_norm : |a ⬝ᵥ b| = separation c b := by
    have sep := sep_sq c b
    rw [hc, hb, one_mul] at sep
    have heq : (a ⬝ᵥ b)^2 = separation c b ^ 2 := by linarith only [b_energy, sep]
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp heq).trans (abs_of_nonneg (sep_nonneg c b))
  have hcb_norm : |c ⬝ᵥ b| = separation a b := by
    have sep := sep_sq a b
    rw [ha, hb, one_mul] at sep
    have heq : (c ⬝ᵥ b)^2 = separation a b ^ 2 := by linarith only [b_energy, sep]
    exact ((sq_eq_sq_iff_abs_eq_abs _ _).mp heq).trans (abs_of_nonneg (sep_nonneg a b))
  have bd : b ⬝ᵥ d = (a ⬝ᵥ b) * (a ⬝ᵥ d) + (c ⬝ᵥ b) * (c ⬝ᵥ d) := by
    have h := congrArg (fun v : Vec => v ⬝ᵥ d) (plane_expand ha hc hp hac hap hcp hpb)
    simpa only [add_dotProduct, smul_dotProduct] using h
  have reverse := abs_sub_abs_le_abs_sub ((c ⬝ᵥ b) * (c ⬝ᵥ d)) (-(a ⬝ᵥ b * (a ⬝ᵥ d)))
  rw [sub_neg_eq_add, add_comm, ← bd, abs_neg, abs_mul, abs_mul, hcb_norm, ad,
    abs_mul, hat, htd] at reverse
  exact ⟨by simpa only [mul_assoc, mul_comm (separation c d) |p ⬝ᵥ q|] using reverse, hab_norm⟩

private theorem exists_nondecrease {n : ℕ} [NeZero n] (f : Fin n → ℝ) :
    ∃ i, f i ≤ f (i + 1) := by
  classical
  by_contra! h
  have strict : ∑ i : Fin n, f (i + 1) < ∑ i : Fin n, f i :=
    Finset.sum_lt_sum (fun i _ => (h i).le) ⟨0, Finset.mem_univ _, h 0⟩
  exact (ne_of_lt strict) (Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f)

private theorem gap_bound {a b p q : Vec} {δ : ℝ}
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hp : p ⬝ᵥ p = 1) (hq : q ⬝ᵥ q = 1)
    (hδ : 0 ≤ δ) (hs : δ ≤ |a ⬝ᵥ b|) (ht : δ ≤ separation a b)
    (hD : δ ≤ separation p q) :
    δ ^ 3 / 4 ≤ |a ⬝ᵥ b| * separation a b * (1 - |p ⬝ᵥ q|) := by
  let s := |a ⬝ᵥ b|
  let t := separation a b
  let g := |p ⬝ᵥ q|
  change δ ≤ s at hs
  change δ ≤ t at ht
  change δ ^ 3 / 4 ≤ s * t * (1 - g)
  have g1 : g ≤ 1 := absDot_le_one hp hq
  have eg : separation p q ^ 2 = 1 - g ^ 2 := by
    simpa only [g, sq_abs, hp, hq, mul_one] using sep_sq p q
  have es : s ^ 2 + t ^ 2 = 1 := by
    have h := sep_sq a b
    rw [ha, hb, mul_one] at h
    dsimp only [s, t]
    rw [sq_abs]
    linarith only [h]
  have st : δ / 2 ≤ s * t := by
    by_cases hh : 1 / 2 ≤ s
    · nlinarith only [mul_le_mul hh ht (by linarith : 0 ≤ δ) (hδ.trans hs)]
    · have hh' : 1 / 2 ≤ t := by
        by_contra! hh'
        have hss := (sq_lt_sq₀ (hδ.trans hs) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 (lt_of_not_ge hh)
        have htt := (sq_lt_sq₀ (hδ.trans ht) (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 hh'
        nlinarith only [es, hss, htt]
      nlinarith only [mul_le_mul hs hh' (by norm_num : (0 : ℝ) ≤ 1 / 2) (hδ.trans hs)]
  have gd : δ ^ 2 / 2 ≤ 1 - g := by
    have h := (sq_le_sq₀ hδ (sep_nonneg p q)).2 hD
    rw [eg] at h
    nlinarith only [h, sq_nonneg (1 - g)]
  nlinarith only [mul_le_mul st gd (by positivity : 0 ≤ δ ^ 2 / 2)
    (mul_nonneg (hδ.trans hs) (hδ.trans ht))]

private theorem local_all_edges {a c p q b d : Vec} {δ ε : ℝ}
    (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hp : p ⬝ᵥ p = 1)
    (hq : q ⬝ᵥ q = 1) (hb : b ⬝ᵥ b = 1) (hd : d ⬝ᵥ d = 1)
    (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) (small : ε < δ / 40)
    (hca : |c ⬝ᵥ a| ≤ ε) (hap : |a ⬝ᵥ p| ≤ ε) (hcp : |c ⬝ᵥ p| ≤ ε)
    (hcq : |c ⬝ᵥ q| ≤ ε) (hpb : |p ⬝ᵥ b| ≤ ε) (hqd : |q ⬝ᵥ d| ≤ ε)
    (hbd : |b ⬝ᵥ d| ≤ ε)
    (hab_sep : δ ≤ separation a b) (hcb_sep : δ ≤ separation c b)
    (hpq_sep : δ ≤ separation p q) (mono : |a ⬝ᵥ b| ≤ |c ⬝ᵥ d|) :
    δ ^ 3 / 2500 ≤ ε := by
  have εsmall : ε < 1 / 40 := by linarith only [small, hδ1]
  obtain ⟨a', ha', hca', ea⟩ := project_one ha hc (hca.trans_lt (by linarith only [εsmall]))
  have da : vectorNorm (a' - a) ≤ 2 * ε := by linarith only [ea, hca]
  have hap_tmp : |a' ⬝ᵥ p| ≤ 3 * ε := by
    linarith only [dot_congr_left (x := a') (x' := a) hp, da, hap]
  obtain ⟨p', hp', hcp', hap', ep⟩ :=
    project_two hp hc ha' hca' (by linarith only [hcp, hap_tmp, εsmall])
  have dp : vectorNorm (p' - p) ≤ 8 * ε := by linarith only [ep, hcp, hap_tmp]
  obtain ⟨q', hq', hcq', eq⟩ := project_one hq hc (hcq.trans_lt (by linarith only [εsmall]))
  have dq : vectorNorm (q' - q) ≤ 2 * ε := by linarith only [eq, hcq]
  have hpb_tmp : |p' ⬝ᵥ b| ≤ 9 * ε := by
    linarith only [dot_congr_left (x := p') (x' := p) hb, dp, hpb]
  have hqd_tmp : |q' ⬝ᵥ d| ≤ 3 * ε := by
    linarith only [dot_congr_left (x := q') (x' := q) hd, dq, hqd]
  obtain ⟨b', hb', hpb', eb⟩ := project_one hb hp' (hpb_tmp.trans_lt (by linarith only [εsmall]))
  obtain ⟨d', hd', hqd', ed⟩ := project_one hd hq' (hqd_tmp.trans_lt (by linarith only [εsmall]))
  have db : vectorNorm (b' - b) ≤ 18 * ε := by linarith only [eb, hpb_tmp]
  have dd : vectorNorm (d' - d) ≤ 6 * ε := by linarith only [ed, hqd_tmp]
  have da_rev : vectorNorm (a - a') ≤ 2 * ε := by rwa [norm_sub_symm']
  have dp_rev : vectorNorm (p - p') ≤ 8 * ε := by rwa [norm_sub_symm']
  have dq_rev : vectorNorm (q - q') ≤ 2 * ε := by rwa [norm_sub_symm']
  have db_rev : vectorNorm (b - b') ≤ 18 * ε := by rwa [norm_sub_symm']
  have dd_rev : vectorNorm (d - d') ≤ 6 * ε := by rwa [norm_sub_symm']
  have hcb' : δ / 2 ≤ separation c b' := by
    have h := sep_congr_left (x := b) (x' := b') hc
    rw [sep_symm b c, sep_symm b' c] at h
    linarith only [h, hcb_sep, db_rev, small, hε]
  have hab' : δ / 2 ≤ separation a' b' := by
    linarith only [sep_congr (x := a) (x' := a') (y' := b') hb ha', hab_sep, da_rev, db_rev, small]
  have hpq' : δ / 2 ≤ separation p' q' := by
    linarith only [sep_congr (x := p) (x' := p') (y' := q') hq hp', hpq_sep, dp_rev, dq_rev, small, hε]
  have base := corrected_step ha' hc hp' hq' hb' hd' hca' hap' hcp' hcq' hpb' hqd'
  let s := |a' ⬝ᵥ b'|
  let t := separation a' b'
  let g := |p' ⬝ᵥ q'|
  let w := |c ⬝ᵥ d'|
  let z := separation c d'
  have gap := gap_bound ha' hb' hp' hq' (by positivity : 0 ≤ δ / 2)
    (by rw [base.2]; exact hcb') hab' hpq'
  have es : s ≤ w + 26 * ε := by
    have h := dot_congr_left (x := d) (x' := d') hc
    rw [dotProduct_comm d c, dotProduct_comm d' c] at h
    dsimp only [s, w]
    linarith only [dot_congr (x := a') (x' := a) (y := b') (y' := b) hb' ha,
      h, da, db, dd_rev, mono]
  have mono_sep : separation c d ≤ separation a b := by
    have h := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 mono
    rw [sq_abs, sq_abs] at h
    apply (sq_le_sq₀ (sep_nonneg _ _) (sep_nonneg _ _)).1
    rw [sep_sq, sep_sq, ha, hb, hc, hd]
    linarith only [h]
  have ez : z ≤ t + 26 * ε := by
    have h := sep_congr_left (x := d') (x' := d) hc
    rw [sep_symm d' c, sep_symm d c] at h
    dsimp only [t, z]
    linarith only [h, sep_congr (x := a) (x' := a') (y' := b') hb ha',
      da_rev, db_rev, dd, mono_sep]
  have er : |b' ⬝ᵥ d'| ≤ 25 * ε := by
    linarith only [dot_congr (x := b') (x' := b) (y' := d) hd' hb, db, dd, hbd]
  have t_pos : 0 ≤ t := sep_nonneg _ _
  have sg_pos : 0 ≤ s * g := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have t_le : t ≤ 1 := sep_le_one ha' hb'
  have sg_le : s * g ≤ 1 :=
    mul_le_one₀ (absDot_le_one ha' hb') (abs_nonneg _) (absDot_le_one hp' hq')
  have move_s := mul_le_mul_of_nonneg_left es t_pos
  have move_z := mul_le_mul_of_nonneg_left ez sg_pos
  have error_t := mul_le_mul_of_nonneg_left t_le (show 0 ≤ 26 * ε by positivity)
  have error_sg := mul_le_mul_of_nonneg_left sg_le (show 0 ≤ 26 * ε by positivity)
  have step : t * w - s * g * z ≤ |b' ⬝ᵥ d'| := base.1
  have product : s * t * (1 - g) ≤ 77 * ε := by
    nlinarith only [step, move_s, move_z, error_t, error_sg, er]
  change (δ / 2) ^ 3 / 4 ≤ s * t * (1 - g) at gap
  have lower : δ ^ 3 / 32 ≤ 77 * ε := by nlinarith only [gap, product]
  nlinarith only [lower, hε]

/-- All five classes of prescribed edges may have nonzero inner product. -/
theorem cycle_cubic {n : ℕ} [NeZero n] (hn : 1 < n) (v : Vertex n → Vec)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (unit : ∀ u, v u ⬝ᵥ v u = 1)
    (sep : ∀ ⦃u w⦄, u ≠ w → δ ≤ separation (v u) (v w))
    (edge : ∀ ⦃u w⦄, (cycleGraph n hn).Adj u w → |v u ⬝ᵥ v w| ≤ ε) :
    δ ^ 3 / 2500 ≤ ε := by
  let a := fun i => v (.outer i)
  let b := fun i => v (.inner i)
  let p := fun i => v (.triangle i)
  have hδ1 : δ ≤ 1 :=
    (sep (show Vertex.outer (0 : Fin n) ≠ Vertex.inner 0 by simp)).trans
      (sep_le_one (unit _) (unit _))
  by_cases small : ε < δ / 40
  · obtain ⟨i, hi⟩ := exists_nondecrease (fun i => |a i ⬝ᵥ b i|)
    exact local_all_edges (a := a i) (c := a (i + 1)) (p := p i) (q := p (i + 1))
      (b := b i) (d := b (i + 1)) (unit _) (unit _) (unit _) (unit _) (unit _) (unit _)
      hδ hδ1 hε small
      (edge (Or.inr rfl)) (edge (Or.inr (Or.inl rfl))) (edge (Or.inr (Or.inr rfl)))
      (edge (Or.inr (Or.inl rfl))) (edge (Or.inl rfl)) (edge (Or.inl rfl)) (edge (Or.inl rfl))
      (sep (by simp)) (sep (by simp))
      (sep (fun h => next_ne hn i (Vertex.triangle.inj h).symm)) hi
  · have δpow : δ ^ 3 ≤ δ := by
      have hs : δ * δ ≤ δ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hδ1 hδ
      nlinarith only [hs, mul_le_mul_of_nonneg_left hs hδ]
    linarith only [δpow, le_of_not_gt small, hδ]

/-- A sharper constant applies when only inner edges may deviate from orthogonality. -/
theorem protected_cubic {n : ℕ} [NeZero n] (a b p : Fin n → Vec)
    {δ ε : ℝ} (hδ : 0 ≤ δ)
    (ua : ∀ i, a i ⬝ᵥ a i = 1) (ub : ∀ i, b i ⬝ᵥ b i = 1)
    (up : ∀ i, p i ⬝ᵥ p i = 1)
    (outer : ∀ i, a (i + 1) ⬝ᵥ a i = 0)
    (first : ∀ i, a i ⬝ᵥ p i = 0) (second : ∀ i, a (i + 1) ⬝ᵥ p i = 0)
    (spoke : ∀ i, p i ⬝ᵥ b i = 0)
    (inner : ∀ i, |b i ⬝ᵥ b (i + 1)| ≤ ε)
    (sep_a : ∀ i, δ ≤ separation (a i) (b i))
    (sep_c : ∀ i, δ ≤ separation (a (i + 1)) (b i))
    (sep_p : ∀ i, δ ≤ separation (p i) (p (i + 1))) :
    δ ^ 3 / 4 ≤ ε := by
  obtain ⟨i, hi⟩ := exists_nondecrease (fun i => |a i ⬝ᵥ b i|)
  have base := corrected_step (ua i) (ua (i + 1)) (up i) (up (i + 1)) (ub i) (ub (i + 1))
    (outer i) (first i) (second i) (first (i + 1)) (spoke i) (spoke (i + 1))
  have gap := gap_bound (ua i) (ub i) (up i) (up (i + 1)) hδ
    (by rw [base.2]; exact sep_c i) (sep_a i) (sep_p i)
  have dot_sq := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 hi
  rw [sq_abs, sq_abs] at dot_sq
  have mono_sep : separation (a (i + 1)) (b (i + 1)) ≤ separation (a i) (b i) := by
    apply (sq_le_sq₀ (sep_nonneg _ _) (sep_nonneg _ _)).1
    rw [sep_sq, sep_sq, ua, ua, ub, ub]
    linarith only [dot_sq]
  have mul_dot := mul_le_mul_of_nonneg_left hi (sep_nonneg (a i) (b i))
  have mul_sep := mul_le_mul_of_nonneg_left mono_sep
    (mul_nonneg (abs_nonneg (a i ⬝ᵥ b i)) (abs_nonneg (p i ⬝ᵥ p (i + 1))))
  nlinarith only [base.1, gap, mul_dot, mul_sep, inner i]

#print axioms cycle_cubic
#print axioms protected_cubic

end OrthogonalCycleStability
