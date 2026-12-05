import OrthogonalEmbeddability

namespace CGOpen15.FourCut

open Matrix OrthogonalEmbeddability
open scoped Matrix

variable {K : Type*} [Field K]

theorem exceptional_rank_iff (m n s₁ s₂ t₁ t₂ : K)
    (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hd : s₁ ≠ s₂) :
    ((m + t₁) / s₁ = (m + t₂) / s₂ ∧ n * s₁ - t₁ = n * s₂ - t₂) ↔
      (t₁ = n * s₁ - m ∧ t₂ = n * s₂ - m) := by
  constructor
  · rintro ⟨he, hf⟩
    have he' : (m + t₁) * s₂ = (m + t₂) * s₁ :=
      (div_eq_div_iff hs₁ hs₂).mp he
    have hz : (s₂ - s₁) * (n * s₁ - t₁ - m) = 0 := by
      linear_combination -he' - s₁ * hf
    have h₁ : t₁ = n * s₁ - m := by
      have := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hd.symm)
      linear_combination -this
    refine ⟨h₁, ?_⟩
    linear_combination hf + h₁
  · rintro ⟨rfl, rfl⟩
    constructor
    · apply (div_eq_div_iff hs₁ hs₂).mpr
      ring
    · ring

/-- The linear row of the last-column equation, evaluated as a functional. -/
def portRow (a X Y : VecOver K) (m₁ m₂ : K) (V : VecOver K) : K :=
  m₁ * (a ⬝ᵥ (Y ×₃ V)) + m₂ * (a ⬝ᵥ (V ×₃ X))

theorem evaluate_port_row (a X Y : VecOver K) (m₁ m₂ : K) :
    portRow a X Y m₁ m₂ X = -m₁ * (a ⬝ᵥ (X ×₃ Y)) ∧
    portRow a X Y m₁ m₂ Y = -m₂ * (a ⬝ᵥ (X ×₃ Y)) := by
  constructor <;> simp [portRow, vec3_dotProduct, cross_apply] <;> ring

/-- With both A ports off the carrier, compatible proportional rows imply
proportional B line coefficients. -/
theorem proportional_rows (d₁ d₂ l a b c x y z : K) (hd : d₂ ≠ 0)
    (hx : d₂ * x = l * (d₁ * a)) (hy : d₂ * y = l * (d₁ * b))
    (hz : d₂ * z = l * (d₁ * c)) :
    (![x, y, z] : VecOver K) = (l * d₁ / d₂) • (![a, b, c] : VecOver K) := by
  funext i
  fin_cases i <;> simp only [Pi.smul_apply, cons_val, smul_eq_mul]
  all_goals field_simp [hd]
  · linear_combination hx
  · linear_combination hy
  · linear_combination hz

theorem splice_identity (p q L M : VecOver K) :
    (L ×₃ M) ⬝ᵥ (p ×₃ q) =
      (L ⬝ᵥ p) * (M ⬝ᵥ q) - (L ⬝ᵥ q) * (M ⬝ᵥ p) := by
  simp [vec3_dotProduct, cross_apply]
  ring

/-- Closing the six paired intersections of the Anti-Pappian frame
forces the first three line normals to be dependent. -/
theorem anti_pappian_determinant (a b c a' b' c' u v w : K)
    (ha : a * a' = 1) (hb : b * b' = 1) (hc : c * c' = 1)
    (hu : (1 + a + b) * u = 1) (hv : (1 + a' + c) * v = 1)
    (hw : (1 + b' + c') * w = 1) (hs : u + v + w = 1) :
    ((![1, a, b] : VecOver K) ×₃ ![a', 1, c]) ⬝ᵥ ![b', c', 1] = 0 := by
  let A := 1 + a + b
  let B := 1 + a' + c
  let C := 1 + b' + c'
  have hclosure : A * B * C - A * B - A * C - B * C = 0 := by
    have hU : A * u = 1 := hu
    have hV : B * v = 1 := hv
    have hW : C * w = 1 := hw
    linear_combination B * C * hU + A * C * hV + A * B * hW - A * B * C * hs
  dsimp [A, B, C] at hclosure
  simp [vec3_dotProduct, cross_apply, cons_val]
  linear_combination hclosure - (1 + b' + c') * ha - (1 + a' + c) * hb -
    (1 + a + b) * hc

#print axioms exceptional_rank_iff
#print axioms evaluate_port_row
#print axioms proportional_rows
#print axioms splice_identity
#print axioms anti_pappian_determinant

end CGOpen15.FourCut
