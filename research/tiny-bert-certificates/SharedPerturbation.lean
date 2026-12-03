import Mathlib

/-! Exact identities used by the shared-perturbation Tiny BERT experiment. -/

namespace SharedPerturbation

open scoped BigOperators

noncomputable section

variable {n : ℕ}

def average (x : Fin n.succ → ℝ) : ℝ :=
  (∑ i, x i) / (n.succ : ℝ)

def center (x : Fin n.succ → ℝ) (i : Fin n.succ) : ℝ :=
  x i - average x

theorem average_shift (x : Fin n.succ → ℝ) (a : ℝ) :
    average (fun i => x i + a) = average x + a := by
  unfold average
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.card_univ, Fintype.card_fin]
  have h : (n.succ : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem center_shift (x : Fin n.succ → ℝ) (a : ℝ) :
    center (fun i => x i + a) = center x := by
  funext i
  unfold center
  rw [average_shift]
  ring

theorem average_affine (x d : Fin n.succ → ℝ) (t : ℝ) :
    average (fun i => x i + t * d i) = average x + t * average d := by
  unfold average
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem center_affine (x d : Fin n.succ → ℝ) (t : ℝ) :
    center (fun i => x i + t * d i) = fun i => center x i + t * center d i := by
  funext i
  unfold center
  rw [average_affine]
  ring

def layerNorm (x γ β : Fin n.succ → ℝ) (eps : ℝ) (i : Fin n.succ) : ℝ :=
  γ i * center x i / Real.sqrt (average (fun j => (center x j)^2) + eps) + β i

theorem layerNorm_shift (x γ β : Fin n.succ → ℝ) (eps shift : ℝ) :
    layerNorm (fun i => x i + shift) γ β eps = layerNorm x γ β eps := by
  unfold layerNorm
  rw [center_shift]

theorem layerNorm_direction_shift (x d γ β : Fin n.succ → ℝ) (eps t a : ℝ) :
    layerNorm (fun i => x i + t * (d i + a)) γ β eps =
      layerNorm (fun i => x i + t * d i) γ β eps := by
  have h : (fun i => x i + t * (d i + a)) = fun i => (x i + t * d i) + t * a := by
    funext i
    ring
  rw [h, layerNorm_shift]

theorem margin_positive {margin c a t r : ℝ} (ht : |t| ≤ 1)
    (herr : |margin - (c + a * t)| ≤ r) (hc : 0 < c - |a| - r) :
    0 < margin := by
  have hm : |a * t| ≤ |a| := by
    rw [abs_mul]
    simpa using mul_le_mul_of_nonneg_left ht (abs_nonneg a)
  have hprod : -|a| ≤ a*t := le_trans (neg_le_neg hm) (neg_abs_le _)
  have hl : -r ≤ margin - (c + a*t) := le_trans (neg_le_neg herr) (neg_abs_le _)
  linarith

#print axioms SharedPerturbation.layerNorm_direction_shift
#print axioms SharedPerturbation.margin_positive

end

end SharedPerturbation
