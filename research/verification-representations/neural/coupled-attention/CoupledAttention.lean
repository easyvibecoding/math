import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic

open scoped BigOperators

namespace CoupledAttention

theorem affine_margin (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ((9 / 16 : ℝ) * (x ^ 2 + y ^ 2 + (x * y) ^ 2 + 1) + x * y / 4) /
        (x ^ 2 + y ^ 2 + (x * y) ^ 2 + 1 + x * y) - 1 / 2 =
      ((x - y) ^ 2 + (x * y - 1) ^ 2) /
        (16 * (x ^ 2 + y ^ 2 + (x * y) ^ 2 + 1 + x * y)) := by
  have h : 0 < x ^ 2 + y ^ 2 + (x * y) ^ 2 + 1 + x * y := by positivity
  field_simp [ne_of_gt h]
  ring

noncomputable def firstLogit (x y : ℝ) := 2 * x * y
noncomputable def secondLogit (x y : ℝ) := x ^ 2 - y ^ 2
noncomputable def thirdLogit (x y coupling : ℝ) :=
  -firstLogit x y - secondLogit x y - coupling * (x ^ 2 + y ^ 2)

noncomputable def mass (x y coupling : ℝ) :=
  Real.exp (firstLogit x y) + Real.exp (secondLogit x y) +
    Real.exp (thirdLogit x y coupling)

noncomputable def qkReadout (x y coupling : ℝ) :=
  mass x y coupling / (1 + mass x y coupling)

private theorem mass_pos (x y coupling : ℝ) : 0 < mass x y coupling := by
  unfold mass
  positivity

theorem zero_sum_mass (a b c : ℝ) (h : a + b + c = 0) :
    3 ≤ Real.exp a + Real.exp b + Real.exp c ∧
      (Real.exp a + Real.exp b + Real.exp c = 3 ↔ a = 0 ∧ b = 0 ∧ c = 0) := by
  have ha := Real.add_one_le_exp a
  have hb := Real.add_one_le_exp b
  have hc := Real.add_one_le_exp c
  refine ⟨by linarith, ?_⟩
  constructor
  · intro hsum
    refine ⟨?_, ?_, ?_⟩
    · by_contra hn
      linarith [Real.add_one_lt_exp hn]
    · by_contra hn
      linarith [Real.add_one_lt_exp hn]
    · by_contra hn
      linarith [Real.add_one_lt_exp hn]
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

theorem balanced_qk_threshold (x y : ℝ) :
    3 / 4 ≤ qkReadout x y 0 ∧ (qkReadout x y 0 = 3 / 4 ↔ x = 0 ∧ y = 0) := by
  have hlog : firstLogit x y + secondLogit x y + thirdLogit x y 0 = 0 := by
    simp [thirdLogit]
  obtain ⟨hbound, hequal⟩ := zero_sum_mass _ _ _ hlog
  have hd : 0 < 1 + mass x y 0 := by linarith [mass_pos x y 0]
  unfold qkReadout
  refine ⟨(le_div_iff₀ hd).2 (by unfold mass; linarith), ?_⟩
  rw [div_eq_iff hd.ne']
  constructor
  · intro h
    have he : mass x y 0 = 3 := by linarith
    obtain ⟨hf, hs, _⟩ := hequal.mp he
    have hp : x * y = 0 := by unfold firstLogit at hf; linarith
    unfold secondLogit at hs
    rcases mul_eq_zero.mp hp with hx | hy
    · rw [hx] at hs
      norm_num at hs
      exact ⟨hx, hs⟩
    · refine ⟨?_, hy⟩
      have : x ^ 2 = 0 := by rw [hy] at hs; simpa using hs
      exact pow_eq_zero this
  · rintro ⟨rfl, rfl⟩
    norm_num [mass, firstLogit, secondLogit, thirdLogit]

theorem exp_le_quadratic {z : ℝ} (hz : |z| ≤ 1) :
    Real.exp z ≤ 1 + z + z ^ 2 := by
  linarith [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hz)).2]

theorem perturbed_qk_counterexample :
    qkReadout (1 / 16) 0 (1 / 64) < 3 / 4 := by
  have ha := exp_le_quadratic (z := 1 / 256) (by rw [abs_le]; constructor <;> norm_num)
  have hb := exp_le_quadratic (z := -65 / 16384) (by rw [abs_le]; constructor <;> norm_num)
  have hd : 0 < 1 + mass (1 / 16) 0 (1 / 64) := by
    linarith [mass_pos (1 / 16) 0 (1 / 64)]
  have hm : mass (1 / 16) 0 (1 / 64) < 3 := by
    have h₁ : firstLogit (1 / 16) 0 = 0 := by norm_num [firstLogit]
    have h₂ : secondLogit (1 / 16) 0 = 1 / 256 := by norm_num [secondLogit]
    have h₃ : thirdLogit (1 / 16) 0 (1 / 64) = -65 / 16384 := by
      norm_num [thirdLogit, firstLogit, secondLogit]
    rw [mass, h₁, h₂, h₃, Real.exp_zero]
    linarith
  unfold qkReadout
  exact (div_lt_iff₀ hd).2 (by linarith)

theorem exp_three_mean (a b c : ℝ) :
    3 * Real.exp ((a + b + c) / 3) ≤ Real.exp a + Real.exp b + Real.exp c := by
  let mean := (a + b + c) / 3
  have term (z : ℝ) : (z - mean + 1) * Real.exp mean ≤ Real.exp z := by
    calc
      _ ≤ Real.exp (z - mean) * Real.exp mean :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = Real.exp z := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = (a - mean + 1) * Real.exp mean + (b - mean + 1) * Real.exp mean +
        (c - mean + 1) * Real.exp mean := by dsimp [mean]; ring
    _ ≤ _ := add_le_add (add_le_add (term a) (term b)) (term c)

theorem perturbed_qk_box (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    (187 / 250 : ℝ) < qkReadout x y (1 / 64) := by
  obtain ⟨hx₀, hx₁⟩ := abs_le.mp hx
  obtain ⟨hy₀, hy₁⟩ := abs_le.mp hy
  have hx₂ : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (show 0 ≤ 1 + x by linarith)]
  have hy₂ : y ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hy₁) (show 0 ≤ 1 + y by linarith)]
  have hmean : (-1 / 96 : ℝ) ≤
      (firstLogit x y + secondLogit x y + thirdLogit x y (1 / 64)) / 3 := by
    unfold thirdLogit
    linarith
  have hm : (95 / 32 : ℝ) ≤ mass x y (1 / 64) := by
    have he : (95 / 96 : ℝ) ≤ Real.exp (-1 / 96) := by
      linarith [Real.add_one_le_exp (-1 / 96 : ℝ)]
    have he' := he.trans (Real.exp_le_exp.mpr hmean)
    unfold mass
    linarith [exp_three_mean (firstLogit x y) (secondLogit x y) (thirdLogit x y (1 / 64))]
  unfold qkReadout
  exact (lt_div_iff₀ (by linarith)).2 (by linarith)

section Graph

variable {ι : Type*} [Fintype ι]

/-- Store all matrix entries. For an undirected edge its weight appears
in both ordered positions. -/
noncomputable def form (d : ι → ℝ) (w : ι → ι → ℝ) (x : ι → ℝ) :=
  (∑ i, d i * x i ^ 2) - ∑ i, ∑ j, w i j * (x i * x j)

theorem form_abs_le (d : ι → ℝ) (w : ι → ι → ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (x : ι → ℝ) : form d w (fun i => |x i|) ≤ form d w x := by
  unfold form
  simp only [sq_abs]
  apply sub_le_sub_left
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    exact mul_le_mul_of_nonneg_left (by rw [← abs_mul]; exact le_abs_self _) (hw i j)

theorem graph_exp_iff_nonnegative (d : ι → ℝ) (w : ι → ι → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) :
    (∀ t : ι → ℝ, 0 ≤ form d w (fun i => Real.exp (t i))) ↔
      ∀ x : ι → ℝ, 0 ≤ form d w x := by
  constructor
  · intro h x
    have hcontinuous : Continuous
        (fun r : ℝ => form d w (fun i => |x i| + r)) := by
      unfold form
      fun_prop
    have hclosed : IsClosed {r : ℝ | 0 ≤ form d w (fun i => |x i| + r)} :=
      isClosed_le continuous_const hcontinuous
    have hsubset : Set.Ioi (0 : ℝ) ⊆ {r | 0 ≤ form d w (fun i => |x i| + r)} := by
      intro r hr
      have hr' : 0 < r := hr
      simpa only [Real.exp_log (add_pos_of_nonneg_of_pos (abs_nonneg _) hr')] using
        h (fun i => Real.log (|x i| + r))
    have hz : (0 : ℝ) ∈ closure (Set.Ioi (0 : ℝ)) := by simp [closure_Ioi]
    have h0 := closure_minimal hsubset hclosed hz
    have ha : 0 ≤ form d w (fun i => |x i|) := by
      simpa only [Set.mem_setOf_eq, add_zero] using h0
    exact ha.trans (form_abs_le d w hw x)
  · exact fun h t => h (fun i => Real.exp (t i))

noncomputable def graphReadout (d : ι → ℝ) (w : ι → ι → ℝ) (t : ι → ℝ) :=
  let x i := Real.exp (t i)
  let foreground := ∑ i, d i * x i ^ 2
  foreground / (foreground + ∑ i, ∑ j, w i j * (x i * x j))

theorem global_graph_threshold [Nonempty ι] (d : ι → ℝ) (w : ι → ι → ℝ)
    (hd : ∀ i, 0 < d i) (hw : ∀ i j, 0 ≤ w i j) :
    (∀ t, (1 / 2 : ℝ) ≤ graphReadout d w t) ↔ ∀ x, 0 ≤ form d w x := by
  have clear (t : ι → ℝ) :
      (1 / 2 : ℝ) ≤ graphReadout d w t ↔ 0 ≤ form d w (fun i => Real.exp (t i)) := by
    have hf : 0 < ∑ i, d i * Real.exp (t i) ^ 2 :=
      Finset.sum_pos (fun i _ => mul_pos (hd i) (pow_pos (Real.exp_pos _) _))
        Finset.univ_nonempty
    have hb : 0 ≤ ∑ i, ∑ j, w i j * (Real.exp (t i) * Real.exp (t j)) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (hw i j) (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    unfold graphReadout form
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hf hb)]
    constructor <;> intro h <;> linarith
  simp_rw [clear]
  exact graph_exp_iff_nonnegative d w hw

theorem scaled_edge_identity (w a b x y : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    w * a * b * (x / a - y / b) ^ 2 =
      (w * b / a) * x ^ 2 + (w * a / b) * y ^ 2 - 2 * w * (x * y) := by
  field_simp
  ring

noncomputable def scaledDegree (w : ι → ι → ℝ) (a : ι → ℝ) (i : ι) :=
  (∑ j, w i j * a j) / a i

theorem scaled_graph_certificate (d : ι → ℝ) (w : ι → ι → ℝ) (a x : ι → ℝ)
    (hsym : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (ha : ∀ i, 0 < a i) (hload : ∀ i, scaledDegree w a i ≤ d i) :
    0 ≤ form d w x := by
  have pair (i j : ι) : 2 * (w i j * (x i * x j)) ≤
      (w i j * a j / a i) * x i ^ 2 + (w j i * a i / a j) * x j ^ 2 := by
    rw [← hsym i j]
    have h : 0 ≤ w i j * a i * a j * (x i / a i - x j / a j) ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (hw i j) (ha i).le) (ha j).le) (sq_nonneg _)
    rw [scaled_edge_identity _ _ _ _ _ (ha i).ne' (ha j).ne'] at h
    linarith
  have central := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset ι)) => pair i j))
  have firstSum : (∑ i, ∑ j, (w i j * a j / a i) * x i ^ 2) =
      ∑ i, scaledDegree w a i * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    simp only [scaledDegree, Finset.sum_div, Finset.sum_mul]
  have secondSum : (∑ i, ∑ j, (w j i * a i / a j) * x j ^ 2) =
      ∑ i, scaledDegree w a i * x i ^ 2 := by
    rw [Finset.sum_comm]
    exact firstSum
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at central
  rw [firstSum, secondSum] at central
  have hmajor : (∑ i, scaledDegree w a i * x i ^ 2) ≤ ∑ i, d i * x i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hload i) (sq_nonneg _)
  unfold form
  linarith

end Graph

theorem bounded_graph_polynomial (r : ℝ) (hr : r ≤ 8) :
    (12 / 5 : ℝ) ≤ r ^ 2 - (101 / 5) * r + 100 := by
  have h := mul_nonneg (sub_nonneg.mpr hr : 0 ≤ 8 - r)
    (show 0 ≤ (101 / 5 : ℝ) - 8 - r by linarith)
  nlinarith

theorem bounded_graph_global_witness :
    (10 : ℝ) ^ 2 - (101 / 5) * 10 + 100 = -2 := by
  norm_num

/-- Place the test point at the minimum of the affine part of the envelope. -/
theorem lower_from_affine_min (minimum affineAtPoint responseAtPoint lower
    radiusError roundingError : ℝ)
    (hmin : minimum ≤ responseAtPoint)
    (hremainder : responseAtPoint ≤ affineAtPoint + radiusError)
    (henclosure : affineAtPoint - radiusError - roundingError ≤ lower) :
    minimum - (2 * radiusError + roundingError) ≤ lower := by
  linarith

end CoupledAttention
