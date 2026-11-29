import ProjectiveArithmetic
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

namespace ProjectiveArithmetic

open OrthogonalEmbeddability Matrix
open scoped Matrix

/-- Coordinates for points and for their dual line normals use reciprocal
scales. The same original axis vector can play either role. -/
structure Chart (axis : Fin 3 → Vec) (i j : Vec) where
  point : Vec → Vec
  normal : Vec → Vec
  value : Vec → ℝ
  point_ne : ∀ v, v ≠ 0 → point v ≠ 0
  normal_ne : ∀ v, v ≠ 0 → normal v ≠ 0
  preserves : ∀ p l, point p ⬝ᵥ normal l = p ⬝ᵥ l
  east_point : SameRay (point (axis 0)) east
  north_point : SameRay (point (axis 1)) north
  origin_line : SameRay (normal (axis 2)) origin
  east_line : SameRay (normal (axis 0)) east
  unitX : SameRay (point i) (number 1)
  unitY : SameRay (point j) height
  read : ∀ v, v ⬝ᵥ axis 1 = 0 → v ×₃ axis 0 ≠ 0 → SameRay (point v) (number (value v))

@[local simp] theorem chart_vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

theorem chart_exists (axis : Fin 3 → Vec) (i j : Vec)
    (rows : ∀ a b, axis a ⬝ᵥ axis b = if a = b then 1 else 0)
    (on_i : i ⬝ᵥ axis 1 = 0) (on_j : j ⬝ᵥ axis 0 = 0)
    (i_east : i ×₃ axis 0 ≠ 0) (i_origin : i ×₃ axis 2 ≠ 0)
    (j_north : j ×₃ axis 1 ≠ 0) (j_origin : j ×₃ axis 2 ≠ 0) :
    Nonempty (Chart axis i j) := by
  let R : Matrix (Fin 3) (Fin 3) ℝ := axis
  have right : R * Rᵀ = 1 := by
    ext a b
    change axis a ⬝ᵥ axis b = _
    rw [rows, Matrix.one_apply]
  have left : Rᵀ * R = 1 := Matrix.mul_eq_one_comm.mp right
  let rot (v : Vec) := R *ᵥ v
  have back (v : Vec) : Rᵀ *ᵥ rot v = v := by simp [rot, left]
  have recover : Function.Injective rot := by
    intro v w same
    rw [← back v, ← back w, same]
  have rot_row (k l : Fin 3) : rot (axis k) l = if l = k then 1 else 0 := rows l k
  have on {v : Vec} {k : Fin 3} (h : v ⬝ᵥ axis k = 0) : rot v k = 0 :=
    (dotProduct_comm ..).trans h
  have overlap (p q : Vec) : rot p ⬝ᵥ rot q = p ⬝ᵥ q := by
    change (R *ᵥ p) ⬝ᵥ (R *ᵥ q) = p ⬝ᵥ q
    rw [← vecMul_transpose R p, dotProduct_mulVec, vecMul_vecMul, left, vecMul_one]
  have parallel {v : Vec} {k : Fin 3} (h : ∀ l, l ≠ k → rot v l = 0) :
      v ×₃ axis k = 0 := by
    have ray : v = rot v k • axis k := by
      apply recover
      rw [show rot (rot v k • axis k) = rot v k • rot (axis k) from mulVec_smul ..]
      funext l
      rw [Pi.smul_apply, rot_row]
      by_cases same : l = k
      · subst l
        simp
      · simp [same, h l same]
    rw [ray]
    simp [LinearMap.map_smul]
  have finiteX {v : Vec} (h : v ⬝ᵥ axis 1 = 0) (nv : v ×₃ axis 0 ≠ 0) : rot v 2 ≠ 0 := by
    intro zero
    apply nv (parallel ?_)
    intro l hl
    fin_cases l
    · exact (hl rfl).elim
    · exact on h
    · exact zero
  have finiteY : rot j 2 ≠ 0 := by
    intro zero
    apply j_north (parallel ?_)
    intro l hl
    fin_cases l
    · exact on on_j
    · exact (hl rfl).elim
    · exact zero
  have x_nonzero : rot i 0 ≠ 0 := by
    intro zero
    apply i_origin (parallel ?_)
    intro l hl
    fin_cases l
    · exact zero
    · exact on on_i
    · exact (hl rfl).elim
  have y_nonzero : rot j 1 ≠ 0 := by
    intro zero
    apply j_origin (parallel ?_)
    intro l hl
    fin_cases l
    · exact on on_j
    · exact zero
    · exact (hl rfl).elim
  let sx := rot i 2 / rot i 0
  let sy := rot j 2 / rot j 1
  have sx_ne : sx ≠ 0 := div_ne_zero (finiteX on_i i_east) x_nonzero
  have sy_ne : sy ≠ 0 := div_ne_zero finiteY y_nonzero
  let P (v : Vec) : Vec := ![sx * rot v 0, sy * rot v 1, rot v 2]
  let N (v : Vec) : Vec := ![rot v 0 / sx, rot v 1 / sy, rot v 2]
  let read (v : Vec) := sx * rot v 0 / rot v 2
  have P_ne (v : Vec) (hv : v ≠ 0) : P v ≠ 0 := by
    intro zero
    apply hv
    apply recover
    have z (k : Fin 3) := congrFun zero k
    have z0 : sx * rot v 0 = 0 := z 0
    have z1 : sy * rot v 1 = 0 := z 1
    have z2 : rot v 2 = 0 := z 2
    have all : rot v = 0 := by
      funext k
      fin_cases k
      · exact (mul_eq_zero.mp z0).resolve_left sx_ne
      · exact (mul_eq_zero.mp z1).resolve_left sy_ne
      · exact z2
    simpa [rot] using all
  have N_ne (v : Vec) (hv : v ≠ 0) : N v ≠ 0 := by
    intro zero
    apply hv
    apply recover
    have z (k : Fin 3) := congrFun zero k
    have z0 : rot v 0 / sx = 0 := z 0
    have z1 : rot v 1 / sy = 0 := z 1
    have z2 : rot v 2 = 0 := z 2
    have all : rot v = 0 := by
      funext k
      fin_cases k
      · exact (div_eq_zero_iff.mp z0).resolve_right sx_ne
      · exact (div_eq_zero_iff.mp z1).resolve_right sy_ne
      · exact z2
    simpa [rot] using all
  refine ⟨⟨P, N, read, P_ne, N_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p l
    rw [← overlap p l]
    simp [P, N, vec3_dotProduct]
    field_simp [sx_ne, sy_ne]
    ring
  · refine ⟨sx, sx_ne, ?_⟩
    funext k
    fin_cases k <;> simp [P, east, rot_row, Pi.smul_apply, cons_val]
  · refine ⟨sy, sy_ne, ?_⟩
    funext k
    fin_cases k <;> simp [P, north, rot_row, Pi.smul_apply, cons_val]
  · refine ⟨1, one_ne_zero, ?_⟩
    funext k
    fin_cases k <;> simp [N, origin, rot_row, Pi.smul_apply, cons_val]
  · refine ⟨sx⁻¹, inv_ne_zero sx_ne, ?_⟩
    funext k
    fin_cases k <;> simp [N, east, rot_row, Pi.smul_apply, cons_val, one_div]
  · refine ⟨rot i 2, finiteX on_i i_east, ?_⟩
    funext k
    fin_cases k <;> simp [P, number, Pi.smul_apply, cons_val, on on_i, sx, div_mul_cancel₀, x_nonzero]
  · refine ⟨rot j 2, finiteY, ?_⟩
    funext k
    fin_cases k <;> simp [P, height, Pi.smul_apply, cons_val, on on_j, sy, div_mul_cancel₀, y_nonzero]
  · intro v h distinct
    have hv := finiteX h distinct
    refine ⟨rot v 2, hv, ?_⟩
    funext k
    fin_cases k <;> simp [P, read, number, Pi.smul_apply, cons_val, on h]
    rw [mul_comm (rot v 2), div_mul_cancel₀ _ hv]

end ProjectiveArithmetic
