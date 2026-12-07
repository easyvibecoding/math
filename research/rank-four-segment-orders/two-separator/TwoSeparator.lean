import Mathlib.Tactic
import Mathlib.Data.Real.Basic

/-!
Local algebra of the two-line gluing argument and the three-line threshold.
See paper.pdf for the perturbation and the graph decomposition.
-/

namespace RankFourSeparator

abbrev Point := ℝ × ℝ

def det (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

def shift (x p : Point) : Point := (x.1 - p.1, x.2 - p.2)

def frame (p u v : Point) (a b : ℝ) : Point :=
  (p.1 + a * u.1 + b * v.1, p.2 + a * u.2 + b * v.2)

noncomputable def coord (p u v x : Point) : Point :=
  (det (shift x p) v / det u v, det u (shift x p) / det u v)

theorem coord_frame (p u v : Point) (h : det u v ≠ 0) (a b : ℝ) :
    coord p u v (frame p u v a b) = (a, b) := by
  have hn : u.1 * v.2 - u.2 * v.1 ≠ 0 := h
  apply Prod.ext <;> simp [coord, frame, det, shift] <;> field_simp [hn] <;> ring

theorem frame_coord (p u v x : Point) (h : det u v ≠ 0) :
    frame p u v (coord p u v x).1 (coord p u v x).2 = x := by
  have hn : u.1 * v.2 - u.2 * v.1 ≠ 0 := h
  apply Prod.ext <;> simp [coord, frame, det, shift] <;> field_simp [hn] <;> ring

noncomputable def align (p u v p' u' v' x : Point) : Point :=
  frame p' u' v' (coord p u v x).1 (coord p u v x).2

theorem aligns_frames (p u v p' u' v' : Point) (h : det u v ≠ 0) (a b : ℝ) :
    align p u v p' u' v' (frame p u v a b) = frame p' u' v' a b := by
  simp [align, coord_frame p u v h a b]

theorem align_inverse (p u v p' u' v' x : Point)
    (h : det u v ≠ 0) (h' : det u' v' ≠ 0) :
    align p' u' v' p u v (align p u v p' u' v' x) = x := by
  rw [show align p u v p' u' v' x =
    frame p' u' v' (coord p u v x).1 (coord p u v x).2 from rfl]
  rw [aligns_frames _ _ _ _ _ _ h', frame_coord _ _ _ _ h]

def combo (x y : Point) (t : ℝ) : Point :=
  ((1 - t) * x.1 + t * y.1, (1 - t) * x.2 + t * y.2)

theorem align_affine (p u v p' u' v' x y : Point) (t : ℝ) :
    align p u v p' u' v' (combo x y t) =
      combo (align p u v p' u' v' x) (align p u v p' u' v' y) t := by
  apply Prod.ext <;> simp [align, combo, frame, coord, det, shift] <;> ring

theorem forward_scale (source target : ℝ) (h : 0 < target * source) :
    0 < target / source := by
  rcases mul_pos_iff.mp h with ⟨ht, hf⟩ | ⟨ht, hf⟩
  · exact div_pos ht hf
  · exact div_pos_of_neg_of_neg ht hf

/- The coefficients on each shared line are measured in its own orientation.
   Equal sides mean positive products of the anchor-to-intersection parameters.
   This is the affine alignment, without the later generic perturbation. -/
theorem twoPoleAffineAlignment
    (p u v p' u' v' : Point) (h : det u v ≠ 0) (h' : det u' v' ≠ 0)
    (t₁ t₂ t₁' t₂' : ℝ) (hs₁ : 0 < t₁' * t₁) (hs₂ : 0 < t₂' * t₂) :
    ∃ f : Point → Point, Function.Bijective f ∧
      (∀ x y t, f (combo x y t) = combo (f x) (f y) t) ∧
      f p = p' ∧
      (∀ a, f (frame p u v (1 - a / t₁) 0) =
        frame p' u' v' (1 - (a * (t₁' / t₁)) / t₁') 0) ∧
      (∀ a, f (frame p u v 0 (1 - a / t₂)) =
        frame p' u' v' 0 (1 - (a * (t₂' / t₂)) / t₂')) ∧
      0 < t₁' / t₁ ∧ 0 < t₂' / t₂ := by
  refine ⟨align p u v p' u' v', ?_, align_affine p u v p' u' v', ?_, ?_, ?_,
    forward_scale _ _ hs₁,
    forward_scale _ _ hs₂⟩
  · have hl : Function.LeftInverse (align p' u' v' p u v) (align p u v p' u' v') :=
      fun x => align_inverse p u v p' u' v' x h h'
    have hr : Function.RightInverse (align p' u' v' p u v) (align p u v p' u' v') :=
      fun x => align_inverse p' u' v' p u v x h' h
    exact ⟨hl.injective, hr.surjective⟩
  · simpa [frame] using aligns_frames p u v p' u' v' h 0 0
  · intro a
    rw [aligns_frames _ _ _ _ _ _ h]
    have h1 : t₁ ≠ 0 := by intro e; simp [e] at hs₁
    have h1' : t₁' ≠ 0 := by intro e; simp [e] at hs₁
    congr 1
    field_simp
    ring
  · intro a
    rw [aligns_frames _ _ _ _ _ _ h]
    have h2 : t₂ ≠ 0 := by intro e; simp [e] at hs₂
    have h2' : t₂' ≠ 0 := by intro e; simp [e] at hs₂
    congr 1
    field_simp
    ring

theorem threshold_equiv (u v s : ℝ) (hu : u < 1) (hv : 0 < v) (hs : 0 < s) :
    u * (1 - v) > s * (v - u) ↔
    s / (1 + s) < (u / (1 - u)) * ((1 - v) / v) := by
  have ha : 0 < (1 - u) * v := mul_pos (by linarith) hv
  have hb : 0 < 1 + s := by linarith
  rw [div_mul_div_comm, lt_div_iff₀ ha, div_mul_eq_mul_div,
    div_lt_iff₀ hb]
  constructor <;> intro h <;> nlinarith only [h]

/- Strict feasibility for the interval primitives on the admissible branch
   of the probe. B is chosen below the threshold u*(1+s)/(u+s). -/
theorem strictProbeFeasibility (u v s : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hs : 0 < s) :
    (∃ A B : ℝ, 0 < A ∧ A < B ∧ B < 1 ∧ A < u ∧ v < B ∧
      s * (B - A) < A * (1 - B)) ↔
      s * (v - u) < u * (1 - v) := by
  constructor
  · rintro ⟨A, B, _, _, hB, hAu, hvB, hAB⟩
    have hx : 0 < (u - A) * (s + 1 - B) := mul_pos (by linarith) (by linarith)
    have hy : 0 < (B - v) * (u + s) := mul_pos (by linarith) (by linarith)
    nlinarith only [hAB, hx, hy]
  · intro ht
    have hsu : 0 < s + u := by linarith
    let T := u * (1 + s) / (s + u)
    have hvT : v < T := by
      dsimp [T]
      apply (lt_div_iff₀ hsu).2
      nlinarith only [ht]
    have hT : T < 1 := by
      dsimp [T]
      apply (div_lt_iff₀ hsu).2
      have hm : 0 < s * (1 - u) := mul_pos hs (by linarith)
      nlinarith only [hm]
    let B := (v + T) / 2
    have hvB : v < B := by dsimp [B]; linarith
    have hBT : B < T := by dsimp [B]; linarith
    have hB : B < 1 := hBT.trans hT
    have hb : 0 < B := hv.trans hvB
    have hden : 0 < s + 1 - B := by linarith
    let R := s * B / (s + 1 - B)
    have hr : 0 < R := div_pos (mul_pos hs hb) hden
    have hRu : R < u := by
      apply (div_lt_iff₀ hden).2
      have hh := (lt_div_iff₀ hsu).1 hBT
      nlinarith only [hh]
    have hRb : R < B := by
      apply (div_lt_iff₀ hden).2
      have hm : 0 < B * (1 - B) := mul_pos hb (by linarith)
      nlinarith only [hm]
    let A := (R + min u B) / 2
    have hRm : R < min u B := lt_min hRu hRb
    have hRA : R < A := by dsimp [A]; linarith
    have hAm : A < min u B := by dsimp [A]; linarith
    refine ⟨A, B, hr.trans hRA, hAm.trans_le (min_le_right ..), hB,
      hAm.trans_le (min_le_left ..), hvB, ?_⟩
    have hh := (div_lt_iff₀ hden).1 hRA
    nlinarith only [hh]

theorem completeProbeThreshold (u v s : ℝ)
    (hu : 0 < u) (hu' : u < 1) (hv : 0 < v) (hs : 0 < s) :
    (∃ A B : ℝ, A ≠ 0 ∧ A ≠ B ∧ A < u ∧ v < B ∧
      A * (1 - B) / (A - B) < -s ∧
      ¬ (A < A * (1 - B) / (A - B) ∧ A * (1 - B) / (A - B) < 0)) ↔
    s * (v - u) < u * (1 - v) := by
  rw [← strictProbeFeasibility u v s hu hu' hv hs]
  constructor
  · rintro ⟨A, B, hA0, hAB0, hAu, hvB, hZ, hEnd⟩
    have hB0 : 0 < B := hv.trans hvB
    have hC : A * (1 - B) / (A - B) < 0 := hZ.trans (by linarith)
    have hA : 0 < A := by
      by_contra! hle
      have ha : A < 0 := lt_of_le_of_ne hle hA0
      have hd : A - B < 0 := by linarith
      have hm : A * (1 - A) < 0 := mul_neg_of_neg_of_pos ha (by linarith)
      have hac : A < A * (1 - B) / (A - B) :=
        (lt_div_iff_of_neg hd).2 (by nlinarith only [hm])
      exact hEnd ⟨hac, hC⟩
    have hAB : A < B := by
      by_contra! hle
      have hba : B < A := lt_of_le_of_ne hle (Ne.symm hAB0)
      have hnum : 0 < A * (1 - B) := mul_pos hA (by linarith)
      have hc' : 0 < A * (1 - B) / (A - B) := div_pos hnum (by linarith)
      exact (lt_asymm hc' hC)
    have hd : A - B < 0 := by linarith
    have hnum : 0 < A * (1 - B) := by
      have h := (div_lt_iff_of_neg hd).1 hC
      simpa using h
    have hB1 : B < 1 := by
      by_contra! hle
      have hh : A * (1 - B) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le (by linarith)
      exact (not_lt_of_ge hh) hnum
    refine ⟨A, B, hA, hAB, hB1, hAu, hvB, ?_⟩
    have hh := (div_lt_iff_of_neg hd).1 hZ
    nlinarith only [hh]
  · rintro ⟨A, B, hA, hAB, _, hAu, hvB, h⟩
    have hZ : A * (1 - B) / (A - B) < -s :=
      (div_lt_iff_of_neg (by linarith)).2 (by nlinarith only [h])
    refine ⟨A, B, hA.ne', hAB.ne, hAu, hvB, hZ, ?_⟩
    intro h'
    linarith only [hA, hs, hZ, h'.1]

open scoped BigOperators in
theorem cyclicSignParity {ι : Type*} [Fintype ι]
    (next backTwo : Equiv.Perm ι) (δ a b : ι → ℝ)
    (hδ : ∀ i, δ i ≠ 0) (hSame : ∀ i, 0 < a i * b (backTwo i))
    (hRec : ∀ i, δ (next i) * b i = - (a i * δ i)) :
    ¬ Odd (Fintype.card ι) := by
  classical
  intro odd
  have hp : 0 < (∏ i, a i) * (∏ i, b i) := by
    simpa only [Finset.prod_mul_distrib, Equiv.prod_comp backTwo b] using
      (Finset.prod_pos (s := Finset.univ) fun i _ => hSame i)
  have hc : (∏ i, δ (next i) * b i) = (∏ i, (-1 : ℝ) * (a i * δ i)) :=
    Finset.prod_congr rfl (fun i _ => by simpa using hRec i)
  simp only [Finset.prod_mul_distrib, Equiv.prod_comp next δ, Finset.prod_const,
    Finset.card_univ, odd.neg_one_pow] at hc
  have hd : (∏ i, δ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hδ i
  have he : (∏ i, b i) = -(∏ i, a i) := by
    apply mul_left_cancel₀ hd
    linear_combination hc
  rw [he] at hp
  nlinarith only [hp, sq_nonneg (∏ i, a i)]

theorem cyclicTurnDeterminants (e g : Point) (a b : ℝ) :
    let f : Point := (a * e.1 - b * g.1, a * e.2 - b * g.2)
    det f g * b = -(a * det e f) := by
  simp [det]
  ring

theorem oddCycleSquareSignsInfeasible {ι : Type*} [Fintype ι]
    (next : Equiv.Perm ι) (e : ι → Point) (a b : ι → ℝ)
    (hturn : ∀ i, det (e i) (e (next i)) ≠ 0)
    (hshift : ∀ i, e (next i) =
      (a i * (e i).1 - b i * (e (next (next i))).1,
       a i * (e i).2 - b i * (e (next (next i))).2))
    (hm : ∀ i,
      let d := b (next.symm (next.symm i))
      (0 < a i ∧ 1 < d) ∨ (a i < -1 ∧ d < 0)) :
    ¬ Odd (Fintype.card ι) := by
  let backTwo := next.symm.trans next.symm
  let δ i := det (e i) (e (next i))
  apply cyclicSignParity next backTwo δ a b hturn
  · intro i
    change 0 < a i * b (next.symm (next.symm i))
    rcases hm i with hp | hn
    · exact mul_pos hp.1 (by linarith [hp.2])
    · exact mul_pos_of_neg_of_neg (by linarith [hn.1]) hn.2
  · intro i
    dsimp [δ]
    generalize hh : e (next i) = v
    rw [hshift i] at hh
    rw [← hh]
    exact cyclicTurnDeterminants _ _ _ _

#print axioms twoPoleAffineAlignment
#print axioms threshold_equiv
#print axioms strictProbeFeasibility
#print axioms completeProbeThreshold
#print axioms oddCycleSquareSignsInfeasible

end RankFourSeparator
