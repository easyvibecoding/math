import NonSymmetricSparseEdits

namespace SparseRealizationComplexity

open Matrix
open scoped BigOperators Matrix

/-- The residual two-by-two determinant is affine in the reciprocal
port diagonal. This is the equation used by the order-two algorithm. -/
theorem residual_determinant (a b g h j x : ℝ) :
    (g-a^2*x)*(h-b^2*x)-(j-a*b*x)^2 =
      g*h-j^2-x*(g*b^2+h*a^2-2*j*a*b) := by ring

theorem scalar_residual_iff (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x y : ℝ, x^2 = a ∧ y^2 = b ∧ x*y = c) ↔ a*b=c^2 := by
  constructor
  · rintro ⟨x,y,rfl,rfl,rfl⟩
    ring
  · intro h
    by_cases az : a = 0
    · have cz : c = 0 := by rw [az,zero_mul] at h; nlinarith
      exact ⟨0,Real.sqrt b,by simp [az],Real.sq_sqrt hb,by simp [cz]⟩
    · have pos : 0 < Real.sqrt a := Real.sqrt_pos.2 (lt_of_le_of_ne ha (Ne.symm az))
      refine ⟨Real.sqrt a,c/Real.sqrt a,Real.sq_sqrt ha,?_,?_⟩
      · rw [div_pow, Real.sq_sqrt ha, ← h, mul_comm a b, mul_div_cancel_right₀ _ az]
      · field_simp

/-- The center edit fixes an extra direction; its residual Gram is the
Schur complement of the center entry. -/
theorem pinned_inner_products {P : Type*} [Fintype P] (p u v : P → ℝ)
    (a b t : ℝ) (ht : t ≠ 0) (hp : p ⬝ᵥ p = t) (hu : p ⬝ᵥ u = a) (hv : p ⬝ᵥ v = b) :
    p ⬝ᵥ (u-(a/t) • p) = 0 ∧
      (u-(a/t) • p) ⬝ᵥ (v-(b/t) • p) = u ⬝ᵥ v-a*b/t := by
  have up : u ⬝ᵥ p = a := (dotProduct_comm u p).trans hu
  simp only [dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,hu,hv,hp,up]
  constructor <;> field_simp

/-- Reattaching a center coordinate to any residual factorization
adds one coordinate and recovers the prescribed port moments. -/
theorem lift_pinned {P : Type*} [Fintype P] (u v : P → ℝ) (a b t : ℝ) (ht : 0 < t) :
    let p : Option P → ℝ := fun i => i.elim (Real.sqrt t) (fun _ => 0)
    let x : Option P → ℝ := fun i => i.elim (a/Real.sqrt t) u
    let y : Option P → ℝ := fun i => i.elim (b/Real.sqrt t) v
    p ⬝ᵥ p = t ∧ p ⬝ᵥ x = a ∧ p ⬝ᵥ y = b ∧ x ⬝ᵥ y = u ⬝ᵥ v + a*b/t := by
  dsimp only
  have ht' := (Real.sqrt_pos.2 ht).ne'
  simp only [dotProduct,Fintype.sum_option,Option.elim,zero_mul,Finset.sum_const_zero,add_zero]
  constructor
  · nlinarith [Real.sq_sqrt ht.le]
  constructor
  · field_simp
  constructor
  · field_simp
  rw [div_mul_div_comm, ← pow_two, Real.sq_sqrt ht.le, add_comm]

noncomputable def doubled {I : Type*} (E O : Matrix I I ℝ) : Matrix (Bool × I) (Bool × I) ℝ :=
  fun i j => if i.1 = j.1 then (E i.2 j.2 + O i.2 j.2)/2 else (E i.2 j.2 - O i.2 j.2)/2

def odd {I : Type*} (x : I → ℝ) (i : Bool × I) : ℝ :=
  if i.1 then x i.2 else -x i.2

theorem doubled_odd_action {I : Type*} [Fintype I] (E O : Matrix I I ℝ) (x : I → ℝ) :
    doubled E O *ᵥ odd x = odd (O *ᵥ x) := by
  funext i
  rcases i with ⟨b,i⟩
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,doubled,odd]
  cases b <;> simp only [Bool.false_eq_true,Bool.true_eq_false,if_true,if_false] <;>
    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

theorem odd_dot {I : Type*} [Fintype I] (x y : I → ℝ) :
    odd x ⬝ᵥ odd y = 2*(x ⬝ᵥ y) := by
  simp only [odd,dotProduct,Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,
    if_false,if_true,neg_mul_neg]
  ring

/-- Products of integer powers collect into a single exponent. -/
private theorem collect_phase {G U : Type*} [CommGroup U] (u : U) (a : G → ℤ) (s : Finset G) :
    (∏ i ∈ s, u ^ a i) = u ^ (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,_root_.zpow_add]

/-- Orthogonal sign characters isolate each quadratic phase from a
product that is one under all automorphisms. The characters need not
be linearly independent. -/
theorem isolate_cycle_phase {G J U : Type*} [Fintype G] [Fintype J] [CommGroup U]
    (phase : J → U) (sign : J → G → ℤ)
    (conjugates : ∀ g, (∏ j, phase j ^ sign j g) = 1)
    (diagonal : ∀ j, (∑ g, sign j g * sign j g) = Fintype.card G)
    (orth : ∀ i j, i ≠ j → (∑ g, sign i g * sign j g) = 0) (a : J) :
    phase a ^ (Fintype.card G : ℤ) = 1 := by
  classical
  have eq : (∏ g, (∏ j, phase j ^ sign j g) ^ sign a g) = 1 := by simp [conjugates]
  simp only [← Finset.prod_zpow,← _root_.zpow_mul] at eq
  rw [Finset.prod_comm] at eq
  simp only [collect_phase] at eq
  rw [Finset.prod_eq_single a] at eq
  · simpa only [diagonal] using eq
  · intro j _ ne
    rw [orth j a ne,zpow_zero]
  · simp

theorem distinct_sign_characters {G : Type*} [Fintype G] [Group G]
    (a b : G →* ℤ) (different : a ≠ b)
    (sa : ∀ g, a g = 1 ∨ a g = -1) (sb : ∀ g, b g = 1 ∨ b g = -1) :
    (∑ g, a g * b g) = 0 := by
  obtain ⟨h, hne⟩ : ∃ h, a h ≠ b h := by
    by_contra! eq
    exact different (MonoidHom.ext eq)
  have neg : a h * b h = -1 := by
    rcases sa h with h₁ | h₁ <;> rcases sb h with h₂ | h₂ <;> simp_all
  have shift : (∑ g : G, a (h*g) * b (h*g)) = ∑ g, a g * b g :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun g => a g * b g)
  have product (g : G) : a (h*g) * b (h*g) = -(a g * b g) := by
    rw [map_mul,map_mul]
    calc
      _ = (a h * b h)*(a g * b g) := by ring
      _ = _ := by rw [neg,neg_one_mul]
  simp only [product,Finset.sum_neg_distrib] at shift
  linarith

end SparseRealizationComplexity
