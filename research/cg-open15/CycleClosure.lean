import OrthogonalEmbeddability

namespace CGOpen15

open Matrix OrthogonalEmbeddability
open scoped Matrix

variable {K : Type*} [Field K]

/-- Central projection via the given center onto the line with normal `target`,
represented without dividing by any projective coordinate. -/
def step (target center p : VecOver K) : VecOver K := target ×₃ (center ×₃ p)

theorem step_preserves_target (target center p : VecOver K) :
    target ⬝ᵥ step target center p = 0 :=
  dot_self_cross _ _

theorem step_back (source target center p : VecOver K) (hp : source ⬝ᵥ p = 0) :
    step source center (step target center p) =
      ((source ⬝ᵥ center) * (target ⬝ᵥ center)) • p := by
  unfold step
  rw [cross_triple source center, cross_triple target center]
  have orthogonal :
      source ⬝ᵥ ((target ⬝ᵥ p) • center - (target ⬝ᵥ center) • p) =
        (target ⬝ᵥ p) * (source ⬝ᵥ center) := by
    simp [dotProduct_sub, dotProduct_smul, hp]
  rw [orthogonal]
  funext i
  simp [Pi.smul_apply, Pi.sub_apply]
  ring

theorem step_nonzero {source target center p : VecOver K}
    (hp : source ⬝ᵥ p = 0) (hn : p ≠ 0)
    (ha : source ⬝ᵥ center ≠ 0) (hb : target ⬝ᵥ center ≠ 0) :
    step target center p ≠ 0 := by
  intro hz
  have back := step_back source target center p hp
  rw [hz] at back
  have h : ((source ⬝ᵥ center) * (target ⬝ᵥ center)) • p = 0 := by
    simpa [step] using back.symm
  exact hn ((smul_eq_zero.mp h).resolve_left (mul_ne_zero ha hb))

theorem fixed_direction_polynomial (a b c d x y : K) :
    x * (c * x + d * y) - y * (a * x + b * y) =
      c * x^2 + (d - a) * x * y - b * y^2 := by ring

theorem collinear_port_scaling (a b c d : K) (u v : VecOver K) :
    a • ((c * b) • u) + b • ((d * a) • v) = (a * b) • (c • u + d • v) := by
  funext i
  simp [Pi.smul_apply, Pi.add_apply]
  ring

def fanoReturn (x y : K) : VecOver K :=
  step ![-1, 0, 1] ![0, 0, 1] (step ![0, 0, 1] ![1, 0, 1]
    (step ![1, 0, 0] ![1, 0, 0] ![x, y, x]))

theorem fano_return (x y : ℝ) : fanoReturn x y = ![x, -y, x] := by
  funext i
  fin_cases i <;> simp [fanoReturn, step, cross_apply, cons_val]

theorem fano_fixed_parameter {x y : ℝ}
    (h : (![x, y, x] : VecOver ℝ) ×₃ fanoReturn x y = 0) :
    x = 0 ∨ y = 0 := by
  have hxy : x * -y - y * x = 0 := by
    simpa [fano_return, cross_apply, cons_val] using congrFun h (2 : Fin 3)
  have prod_zero : x * y = 0 := by linarith
  exact mul_eq_zero.mp prod_zero

theorem fano_fixed_coincides {x y : ℝ}
    (h : (![x, y, x] : VecOver ℝ) ×₃ fanoReturn x y = 0) :
    (![x, y, x] : VecOver ℝ) ×₃ ![0, 1, 0] = 0 ∨
    (![x, y, x] : VecOver ℝ) ×₃ ![1, 0, 1] = 0 := by
  rcases fano_fixed_parameter h with rfl | rfl
  · left
    funext i
    fin_cases i <;> simp [cross_apply, cons_val]
  · right
    funext i
    fin_cases i <;> simp [cross_apply, cons_val]

def mkReturn (x y : K) : VecOver K :=
  step ![1, 0, 0] ![1, 1, 1] (step ![0, 0, 1] ![1, 0, 1]
    (step ![-1, 1, 0] ![1, 0, 0] ![0, x, y]))

theorem mk_return (x y : ℝ) : mkReturn x y = ![0, y, y-x] := by
  funext i
  fin_cases i <;> simp [mkReturn, step, cross_apply, cons_val]

theorem mk_no_fixed_ray {x y : ℝ}
    (h : (![0, x, y] : VecOver ℝ) ×₃ mkReturn x y = 0) :
    x = 0 ∧ y = 0 := by
  have hxy : x * (y-x) - y * y = 0 := by
    simpa [mk_return, cross_apply, cons_val] using congrFun h (0 : Fin 3)
  have hx2 : x ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg (x-y), sq_nonneg x]
  have hy2 : y ^ 2 = 0 := by nlinarith [sq_nonneg y, sq_nonneg (x-y), sq_nonneg x]
  exact ⟨pow_eq_zero hx2, pow_eq_zero hy2⟩

def nineReturn (x y : K) : VecOver K :=
  step ![1, 2, 1] ![0, 1, -1] (step ![1, -2, 0] ![1, 0, 0]
    (step ![1, 1, 1] ![2, 1, -2] ![2*x, y-x, -2*y]))

theorem fixed_exterior_nine (x y : ℝ) :
    (![2*x, y-x, -2*y] : VecOver ℝ) ×₃ nineReturn x y =
      (x^2 + x*y - y^2) • ![-4, -8, -4] := by
  funext i
  fin_cases i <;> simp [nineReturn, step, cross_apply, cons_val, Pi.smul_apply] <;> ring

namespace FanoHole

@[local simp] private theorem vec3_at_two {R : Type*} (a b c : R) :
    (![a, b, c] : Fin 3 → R) 2 = c := rfl

def points : Fin 7 → VecOver ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0], ![0, 0, 1], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1]]

def normals : Fin 7 → VecOver ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![1, -1, 0], ![0, 0, 1], ![1, 0, -1], ![0, 1, -1], ![1, -1, -1]]

def incidence (p l : Fin 7) : Prop :=
  (points p ⬝ᵥ points l) % 2 = 0 ∧ ¬(p = 5 ∧ l = 6)

instance (p l : Fin 7) : Decidable (incidence p l) := by
  unfold incidence
  infer_instance

theorem integer_table : IsIncidenceRealization incidence points normals where
  point_nonzero p := by
    fin_cases p <;> intro h
    all_goals
      have h0 := congrFun h (0 : Fin 3)
      have h1 := congrFun h (1 : Fin 3)
      have h2 := congrFun h (2 : Fin 3)
      norm_num [points, cons_val] at h0 h1 h2
  normal_nonzero l := by
    fin_cases l <;> intro h
    all_goals
      have h0 := congrFun h (0 : Fin 3)
      have h1 := congrFun h (1 : Fin 3)
      have h2 := congrFun h (2 : Fin 3)
      norm_num [normals, cons_val] at h0 h1 h2
  point_distinct p q h := by
    fin_cases p <;> fin_cases q <;> try contradiction
    all_goals
      intro hz
      have h0 := congrFun hz (0 : Fin 3)
      have h1 := congrFun hz (1 : Fin 3)
      have h2 := congrFun hz (2 : Fin 3)
      norm_num [points, cross_apply, cons_val] at h0 h1 h2
  normal_distinct l m h := by
    fin_cases l <;> fin_cases m <;> try contradiction
    all_goals
      intro hz
      have h0 := congrFun hz (0 : Fin 3)
      have h1 := congrFun hz (1 : Fin 3)
      have h2 := congrFun hz (2 : Fin 3)
      norm_num [normals, cross_apply, cons_val] at h0 h1 h2
  exact_incidence p l := by fin_cases p <;> fin_cases l <;> decide

theorem missing_pair : points 5 ⬝ᵥ normals 6 = -2 := by decide

#print axioms integer_table

end FanoHole

#print axioms step_back
#print axioms step_nonzero
#print axioms fixed_direction_polynomial
#print axioms collinear_port_scaling
#print axioms fano_fixed_coincides
#print axioms mk_no_fixed_ray
#print axioms fixed_exterior_nine

end CGOpen15
