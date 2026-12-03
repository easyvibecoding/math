import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace GramGap

theorem series_terminal {G : Type*} [AddCommGroup G] (A B : Set G) (u v : G) :
    (∃ w : G, w - u ∈ A ∧ v - w ∈ B) ↔
    (∃ a ∈ A, ∃ b ∈ B, v - u = a + b) := by
  constructor
  · rintro ⟨w, ha, hb⟩
    refine ⟨w - u, ha, v - w, hb, ?_⟩
    abel
  · rintro ⟨a, ha, b, hb, hd⟩
    refine ⟨u + a, ?_, ?_⟩
    · convert ha using 1
      abel
    · convert hb using 1
      rw [show v - (u + a) = (v - u) - a by abel]
      rw [hd]
      abel

theorem parallel_terminal {G : Type*} [AddCommGroup G] (A B : Set G) (u v : G) :
    (v - u ∈ A ∧ v - u ∈ B) ↔ v - u ∈ A ∩ B := Iff.rfl

set_option maxHeartbeats 1000000 in
theorem near_real_target (x z : ℂ) (e : ℝ) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1)
    (he : 0 ≤ e) (heMax : e ≤ 1 / 10) (hr : |x.re - z.re| ≤ e)
    (hc : |z.re| ≤ 1 / 2) (hsign : 0 ≤ x.im * z.im) :
    ‖x - z‖ ≤ Real.sqrt 2 * e := by
  have hxUnit : x.re ^ 2 + x.im ^ 2 = 1 := by
    have h := Complex.sq_norm x
    rw [hx, Complex.normSq_apply] at h
    nlinarith
  have hzUnit : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, Complex.normSq_apply] at h
    nlinarith
  have hxRe : |x.re| ≤ 3 / 5 := by
    calc
      |x.re| = |(x.re - z.re) + z.re| := by rw [sub_add_cancel]
      _ ≤ |x.re - z.re| + |z.re| := abs_add_le ..
      _ ≤ 3 / 5 := by linarith
  have hsum : |x.re + z.re| ≤ 11 / 10 := by
    exact (abs_add_le ..).trans (by linarith)
  have hxi : 4 / 5 ≤ |x.im| := by
    have hs : x.re ^ 2 ≤ (3 / 5 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)])
    rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) (abs_nonneg _), sq_abs]
    nlinarith only [hxUnit, hs]
  have hzi : 4 / 5 ≤ |z.im| := by
    have hs : z.re ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
    rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 4 / 5) (abs_nonneg _), sq_abs]
    nlinarith only [hzUnit, hs]
  have hsqdiff : |x.im ^ 2 - z.im ^ 2| ≤ e * (11 / 10) := by
    calc
      |x.im ^ 2 - z.im ^ 2| = |z.re ^ 2 - x.re ^ 2| := by rw [show
        x.im ^ 2 - z.im ^ 2 = z.re ^ 2 - x.re ^ 2 by linarith]
      _ = |x.re - z.re| * |x.re + z.re| := by
        rw [← abs_mul, ← abs_neg (z.re ^ 2 - x.re ^ 2)]
        congr 1
        ring
      _ ≤ e * (11 / 10) := mul_le_mul hr hsum (abs_nonneg _) he
  have himsum : |x.im + z.im| = |x.im| + |z.im| := by
    rcases mul_nonneg_iff.mp hsign with h | h
    · rw [abs_of_nonneg (add_nonneg h.1 h.2), abs_of_nonneg h.1, abs_of_nonneg h.2]
    · rw [abs_of_nonpos (add_nonpos h.1 h.2), abs_of_nonpos h.1, abs_of_nonpos h.2]
      ring
  have him : |x.im - z.im| ≤ e := by
    have hfactor : |x.im - z.im| * |x.im + z.im| = |x.im ^ 2 - z.im ^ 2| := by
      rw [← abs_mul]
      congr 1
      ring
    have himsum' : 11 / 10 ≤ |x.im + z.im| := by rw [himsum]; linarith
    have hbound := mul_le_mul_of_nonneg_left himsum' (abs_nonneg (x.im - z.im))
    have h : |x.im - z.im| * (11 / 10) ≤ e * (11 / 10) :=
      hbound.trans (by rw [hfactor]; exact hsqdiff)
    linarith
  have hnorm : ‖x - z‖ ^ 2 = (x.re - z.re) ^ 2 + (x.im - z.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hr2 : (x.re - z.re) ^ 2 ≤ e ^ 2 := by
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg he] using hr)
  have hi2 : (x.im - z.im) ^ 2 ≤ e ^ 2 := by
    exact sq_le_sq.mpr (by simpa [abs_of_nonneg he] using him)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) he), hnorm, mul_pow, hs]
  linarith only [hr2, hi2]

theorem product_error (pairs : List (ℂ × ℂ)) (r : ℝ)
    (h : ∀ p ∈ pairs, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖p.1 - p.2‖ ≤ r) :
    ‖(pairs.map Prod.fst).prod - (pairs.map Prod.snd).prod‖ ≤ pairs.length * r := by
  induction pairs with
  | nil => simp
  | cons a rest ih =>
    have ha : ‖a.1‖ = 1 ∧ ‖a.2‖ = 1 ∧ ‖a.1 - a.2‖ ≤ r := h a (by simp)
    have ht : ∀ p ∈ rest, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖p.1 - p.2‖ ≤ r := by
      intro p hp
      exact h p (List.mem_cons_of_mem _ hp)
    have hprod (l : List ℂ) (hl : ∀ x ∈ l, ‖x‖ = 1) : ‖l.prod‖ = 1 := by
      induction l with
      | nil => simp
      | cons x xs hx =>
        rw [List.prod_cons, norm_mul, hl x (by simp), hx, one_mul]
        intro y hy
        exact hl y (List.mem_cons_of_mem _ hy)
    let X := (rest.map Prod.fst).prod
    let Z := (rest.map Prod.snd).prod
    have hZ : ‖Z‖ = 1 := by
      apply hprod
      intro x hx
      rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
      exact (ht p hp).2.1
    have ih' : ‖X - Z‖ ≤ rest.length * r := ih ht
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    change ‖a.1 * X - a.2 * Z‖ ≤ (↑rest.length + 1) * r
    calc
      ‖a.1 * X - a.2 * Z‖ = ‖a.1 * (X - Z) + (a.1 - a.2) * Z‖ := by congr 1; ring
      _ ≤ ‖a.1 * (X - Z)‖ + ‖(a.1 - a.2) * Z‖ := norm_add_le _ _
      _ ≤ (↑rest.length + 1) * r := by
        rw [norm_mul, norm_mul, ha.1, hZ, one_mul, mul_one]
        linarith [ha.2.2]

theorem seven_phase_gap (pairs : List (ℂ × ℂ)) (hlen : pairs.length = 7)
    (hprod : (pairs.map Prod.fst).prod = 1)
    (hfar : 1 ≤ ‖(1 : ℂ) - (pairs.map Prod.snd).prod‖)
    (h : ∀ p ∈ pairs, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧
      |p.1.re - p.2.re| ≤ 1 / 10 ∧ |p.2.re| ≤ 1 / 2 ∧ 0 ≤ p.1.im * p.2.im) :
    False := by
  have hBound := product_error pairs (Real.sqrt 2 * (1 / 10)) (by
    intro p hp
    obtain ⟨hu, hv, hr, hc, hs⟩ := h p hp
    exact ⟨hu, hv, near_real_target _ _ _ hu hv (by norm_num) le_rfl hr hc hs⟩)
  rw [hprod, hlen] at hBound
  norm_num at hBound
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hc : (10 / 7 : ℝ) ≤ Real.sqrt 2 := by linarith only [hfar.trans hBound]
  have hc2 := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 10 / 7) (Real.sqrt_nonneg _)).mpr hc
  nlinarith only [hc2, hs]

theorem equality_phase_distance (x : ℂ) (e : ℝ) (hu : ‖x‖ = 1)
    (he : 0 ≤ e) (h : 1 - e ≤ x.re) : ‖x - 1‖ ≤ Real.sqrt (2 * e) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by linarith), Complex.sq_norm, Complex.normSq_sub,
    Complex.normSq_eq_norm_sq, hu]
  simp only [one_pow, Complex.normSq_one, map_one, mul_one]
  linarith

theorem bounded_degree_phase_gap (pairs : List (ℂ × ℂ)) (q : ℕ) (hq : 0 < q)
    (hlen : pairs.length ≤ 24 * q)
    (hprod : (pairs.map Prod.fst).prod = 1)
    (hfar : 1 ≤ ‖(1 : ℂ) - (pairs.map Prod.snd).prod‖)
    (h : ∀ p ∈ pairs, ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ‖p.1 - p.2‖ ≤ 1 / (25 * (q : ℝ))) :
    False := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hlen' : (pairs.length : ℝ) ≤ 24 * (q : ℝ) := by exact_mod_cast hlen
  have hBound := product_error pairs _ h
  rw [hprod] at hBound
  have hnum : (1 : ℝ) ≤ (pairs.length : ℝ) / (25 * (q : ℝ)) := by
    simpa [div_eq_mul_inv] using hfar.trans hBound
  have hbad := (le_div_iff₀ (by positivity : (0 : ℝ) < 25 * (q : ℝ))).mp hnum
  linarith only [hbad, hlen', hq']

#print axioms series_terminal
#print axioms near_real_target
#print axioms seven_phase_gap
#print axioms bounded_degree_phase_gap

end GramGap
