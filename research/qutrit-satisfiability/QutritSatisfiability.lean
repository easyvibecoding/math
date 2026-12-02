import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic

/-! Rank forcing by finite basis constraints and the Hermitian scalar test. -/

namespace QutritSatisfiability

open Module Submodule
open scoped InnerProductSpace

section Subspaces

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Three subspaces in an orthogonal decomposition of the entire space. -/
def Context (P Q R : Submodule 𝕜 E) : Prop :=
  P ⟂ Q ∧ R = (P ⊔ Q)ᗮ

/-- One arm of the guard, with two auxiliary subspaces. -/
def Arm (A B N : Submodule 𝕜 E) : Prop :=
  ∃ S T, Context S T N ∧ A ⟂ S ∧ B ⟂ T

/-- Each step connects the normal subspaces of two private arms. -/
def Guard : ℕ → Submodule 𝕜 E → Submodule 𝕜 E → Prop
  | 0, A, B => A ⟂ B
  | k + 1, A, B => ∃ N₁ N₂, Arm A B N₁ ∧ Arm A B N₂ ∧ Guard k N₁ N₂

private theorem ortho_disjoint {A B : Submodule 𝕜 E} (h : A ⟂ B) :
    Disjoint A B :=
  B.orthogonal_disjoint.symm.mono_left h.le

theorem Arm.inf_le {A B N : Submodule 𝕜 E} (h : Arm A B N) : A ⊓ B ≤ N := by
  obtain ⟨S, T, ⟨_, rfl⟩, hAS, hBT⟩ := h
  rw [← inf_orthogonal]
  exact le_inf (inf_le_left.trans hAS.le) (inf_le_right.trans hBT.le)

theorem Guard.disjoint {A B : Submodule 𝕜 E} {k : ℕ} (h : Guard k A B) :
    Disjoint A B := by
  induction k generalizing A B with
  | zero => exact ortho_disjoint h
  | succ k ih =>
      obtain ⟨N₁, N₂, h₁, h₂, hr⟩ := h
      exact disjoint_iff_inf_le.mpr ((le_inf h₁.inf_le h₂.inf_le).trans
        (disjoint_iff_inf_le.mp (ih hr)))

variable [FiniteDimensional 𝕜 E]

theorem Context.rank_sum {A B C : Submodule 𝕜 E} (h : Context A B C) :
    finrank 𝕜 A + finrank 𝕜 B + finrank 𝕜 C = finrank 𝕜 E := by
  obtain ⟨hab, rfl⟩ := h
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [disjoint_iff.mp (ortho_disjoint hab), finrank_bot, add_zero] at hs
  rw [← hs]
  exact (A ⊔ B).finrank_add_finrank_orthogonal

omit [FiniteDimensional 𝕜 E] in
theorem Context.third_ortho_first {A B C : Submodule 𝕜 E} (h : Context A B C) :
    C ⟂ A := by
  rw [h.2]
  exact orthogonal_le le_sup_left

theorem rank_monotone {A B D Next : Submodule 𝕜 E}
    (hAB : A ⟂ B) (hAD : Guard 1 A D) (hBD : Context B D Next) :
    finrank 𝕜 A ≤ finrank 𝕜 Next := by
  have hle := Submodule.finrank_mono (sup_le hAB.le hBD.1.ge)
  have hs := Submodule.finrank_sup_add_finrank_inf_eq A D
  rw [disjoint_iff.mp hAD.disjoint, finrank_bot, add_zero] at hs
  have hcontext := hBD.rank_sum
  have hdim := B.finrank_add_finrank_orthogonal
  omega

/-- Four planar steps with one shared perpendicular and a closing guard. -/
def RankCap (A : Submodule 𝕜 E) : Prop :=
  ∃ (B : Submodule 𝕜 E) (path : Fin 5 → Submodule 𝕜 E) (side : Fin 4 → Submodule 𝕜 E),
    path 0 = A ∧ A ⟂ B ∧
      (∀ j, Context B (side j) (path j.succ) ∧ Guard 1 (path j.castSucc) (side j)) ∧
      Guard 1 A (path 4)

theorem RankCap.rank_le_one {A : Submodule 𝕜 E}
    (h : RankCap A) (hdim : finrank 𝕜 E = 3) : finrank 𝕜 A ≤ 1 := by
  obtain ⟨B, path, side, hstart, hAB, hstep, hclose⟩ := h
  have horth (j : Fin 4) : path j.castSucc ⟂ B := by
    fin_cases j
    · change path 0 ⟂ B
      rw [hstart]
      exact hAB
    · exact (hstep 0).1.third_ortho_first
    · exact (hstep 1).1.third_ortho_first
    · exact (hstep 2).1.third_ortho_first
  have step (j : Fin 4) : finrank 𝕜 (path j.castSucc) ≤ finrank 𝕜 (path j.succ) :=
    rank_monotone (horth j) (hstep j).2 (hstep j).1
  have hlast : finrank 𝕜 (path 0) ≤ finrank 𝕜 (path 4) :=
    (step 0).trans ((step 1).trans ((step 2).trans (step 3)))
  rw [hstart] at hlast
  have hbounds := finrank_add_finrank_le_of_disjoint hclose.disjoint
  omega

def RankOneTemplate (A : Submodule 𝕜 E) : Prop :=
  ∃ B C, Context A B C ∧ RankCap A ∧ RankCap B ∧ RankCap C

theorem RankOneTemplate.rank_one {A : Submodule 𝕜 E}
    (h : RankOneTemplate A) (hdim : finrank 𝕜 E = 3) : finrank 𝕜 A = 1 := by
  obtain ⟨B, C, hB, ha, hb, hc⟩ := h
  have hsum := hB.rank_sum
  have hla := ha.rank_le_one hdim
  have hlb := hb.rank_le_one hdim
  have hlc := hc.rank_le_one hdim
  omega

end Subspaces

section MatrixSemantics

variable {R : Type*} [Ring R]

/-- A meaningful negative two-literal clause is strongly satisfied exactly
when the two projections multiply to zero in both orders. -/
theorem negative_pair_iff (P Q : R) :
    Commute (1 - P) (1 - Q) ∧
      ((1 - P) + (1 - Q) - (1 - P) * (1 - Q) = 1) ↔ P * Q = 0 ∧ Q * P = 0 := by
  have hPQ : (1 - P) * (1 - Q) = 1 - P - Q + P * Q := by noncomm_ring
  have hQP : (1 - Q) * (1 - P) = 1 - P - Q + Q * P := by noncomm_ring
  have hjoin : (1 - P) + (1 - Q) - (1 - P) * (1 - Q) = 1 - P * Q := by
    noncomm_ring
  rw [hjoin, commute_iff_eq, hPQ, hQP, add_right_inj]
  constructor
  · rintro ⟨hcomm, hzero⟩
    have h : P * Q = 0 := by simpa using hzero
    exact ⟨h, hcomm.symm.trans h⟩
  · rintro ⟨h, h'⟩
    simp [h, h']

end MatrixSemantics

section ComplexScalars

/-- The inner product of (ux,0,1) and (uy,0,1). -/
def chartInner (u x y : ℂ) : ℂ := star (u * x) * (u * y) + 1

theorem unit_frame_of_opposite (u : ℂ) (h : chartInner u 1 (-1) = 0) :
    star u * u = 1 := by
  simp only [chartInner, mul_one, mul_neg] at h
  linear_combination -h

/-- Once the chart scale has unit modulus, inversion together with the
Hermitian orthogonality test forces the chart coordinate to be real. -/
theorem real_of_inversion_and_orthogonality {u t z : ℂ}
    (hframe : star u * u = 1)
    (hproduct : (t + 1) * z = -1)
    (hedge : chartInner u (t + 1) z = 0) : t.im = 0 := by
  have hz : z ≠ 0 := by
    intro e
    simp [e] at hproduct
  have hm : star (t + 1) * z = (t + 1) * z := by
    rw [hproduct]
    simp only [chartInner, star_mul, mul_comm (star (t + 1)) (star u)] at hedge
    have e : star u * star (t + 1) * (u * z) =
        (star u * u) * (star (t + 1) * z) := by ring
    rw [e, hframe, one_mul] at hedge
    linear_combination hedge
  have ht : star (t + 1) = t + 1 := mul_right_cancel₀ hz hm
  have hi := congrArg Complex.im ht
  simp at hi
  linarith

end ComplexScalars

end QutritSatisfiability
