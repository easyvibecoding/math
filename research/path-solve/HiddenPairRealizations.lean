import SparseEditReduction

namespace HiddenPairRealizations

open Matrix SparseEditReduction
open scoped Matrix BigOperators

variable {P : Type*} [Fintype P]

private theorem adjoint_action (A : Matrix P P ℝ) (symm : Aᵀ = A) (x y : P → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, symm]

/-- A norm condition on a symmetric edit certifies its two-point
spectral split on an observed vector, with no ambient rank assumption. -/
theorem two_point_split (A : Matrix P P ℝ) (symm : Aᵀ = A) (v : P → ℝ) {l : ℝ} (hl : l ≠ 0)
    (moments : let x := A *ᵥ v; let y := A *ᵥ x
      y ⬝ᵥ y - 2*l*(x ⬝ᵥ y) + l^2*(x ⬝ᵥ x) = 0) :
    let p := l⁻¹ • (A *ᵥ v)
    A *ᵥ p = l • p ∧ A *ᵥ (v-p) = 0 ∧ p ⬝ᵥ p = (v ⬝ᵥ (A *ᵥ v))/l := by
  let x := A *ᵥ v
  let y := A *ᵥ x
  change y ⬝ᵥ y - 2*l*(x ⬝ᵥ y) + l^2*(x ⬝ᵥ x) = 0 at moments
  have zero : (y-l • x) ⬝ᵥ (y-l • x) = 0 := by
    simp only [dotProduct_sub,sub_dotProduct,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm y x]
    linarith [moments,show l*(l*(x ⬝ᵥ x)) = l^2*(x ⬝ᵥ x) by ring]
  have relation : y = l • x := sub_eq_zero.mp (dotProduct_self_eq_zero.mp zero)
  have rescale : l • (l⁻¹ • x) = x := by simp [smul_smul,hl]
  have eigen : A *ᵥ (l⁻¹ • x) = x := by
    rw [mulVec_smul, ← show y = A *ᵥ x from rfl, relation, smul_smul, inv_mul_cancel₀ hl,one_smul]
  have inner : x ⬝ᵥ x = l*(v ⬝ᵥ x) := by
    calc
      x ⬝ᵥ x = v ⬝ᵥ y := (adjoint_action A symm v x).symm
      _ = _ := by rw [relation,dotProduct_smul,smul_eq_mul]
  change A *ᵥ (l⁻¹ • x) = l • (l⁻¹ • x) ∧
    A *ᵥ (v-l⁻¹ • x) = 0 ∧ (l⁻¹ • x) ⬝ᵥ (l⁻¹ • x) = (v ⬝ᵥ x)/l
  refine ⟨eigen.trans rescale.symm,?_,?_⟩
  · rw [mulVec_sub,eigen,show A *ᵥ v = x from rfl,sub_self]
  · rw [dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,inner]
    field_simp

theorem projection_energy (A : Matrix P P ℝ) (symm : Aᵀ = A) (idem : A*A=A)
    (v : P → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) ∧
      (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ v ⬝ᵥ v := by
  have id : A *ᵥ (A *ᵥ v) = A *ᵥ v := by rw [mulVec_mulVec,idem]
  have adj : (A *ᵥ v) ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ v) := by
    rw [← adjoint_action A symm,id]
  refine ⟨adj,?_⟩
  have nn : 0 ≤ (v-A *ᵥ v) ⬝ᵥ (v-A *ᵥ v) := by
    unfold dotProduct
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  simp only [dotProduct_sub,sub_dotProduct,dotProduct_comm (A *ᵥ v) v,adj] at nn
  linarith

/-- A rank-one projection cannot reproduce the four mixed energies in
the rational order-four example. Coordinates are taken in the anchored
port's orthogonal complement. -/
theorem hidden_rank_one_obstruction (x y z : ℝ) (unit : x^2+y^2+z^2=1)
    (xp : (z+(3/5)*x)^2=(3/5)^2) (xm : (z-(3/5)*x)^2=(3/5)^2)
    (yp : (z+(3/5)*y)^2=(3/5)^2) (ym : (z-(3/5)*y)^2=(3/5)^2) : False := by
  by_cases zz : z = 0
  · rw [zz] at unit xp yp
    nlinarith
  · have zx : z*x = 0 := by nlinarith [xp,xm]
    have zy : z*y = 0 := by nlinarith [yp,ym]
    have xz := (mul_eq_zero.mp zx).resolve_left zz
    have yz := (mul_eq_zero.mp zy).resolve_left zz
    rw [xz,yz] at unit
    rw [xz] at xp
    nlinarith only [unit,xp]

private theorem norm_nonneg (x : P → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

variable [DecidableEq P]

/-- The mixed response depends on a hidden edit only through the
squared length of the projection of the visible edit. The strength
parameter s already includes the hidden eigenvalue. -/
theorem mixed_projection_correction (A : Matrix P P ℝ) (symm : Aᵀ = A) (idem : A*A=A)
    (c v : P → ℝ) (hidden : A *ᵥ c = 0) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let B : Matrix P P ℝ := 1 + t • vecMulVec v v + s • A
    let beta := s/(1+s)
    let lever := v ⬝ᵥ v - beta*((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    IsUnit B.det ∧ correction B c = -(t*(c ⬝ᵥ v)^2/(1+t*lever)) := by
  intro B beta lever
  let H : Matrix P P ℝ := 1+s • A
  let u := v-beta • (A *ᵥ v)
  let r := t*(v ⬝ᵥ c)/(1+t*lever)
  let y := c-r • u
  have haction (x : P → ℝ) : H *ᵥ x = x+s • (A *ᵥ x) := by
    simp [H,Matrix.add_mulVec,Matrix.smul_mulVec_assoc]
  have outer (x : P → ℝ) : vecMulVec v v *ᵥ x = (v ⬝ᵥ x) • v := by
    funext i
    simp only [Matrix.mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have baction (x : P → ℝ) : B *ᵥ x = H *ᵥ x+(t*(v ⬝ᵥ x)) • v := by
    simp only [B,haction,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,outer,smul_smul]
    abel
  have ip (x : P → ℝ) := projection_energy A symm idem x
  have energy (x : P → ℝ) : x ⬝ᵥ (B *ᵥ x) =
      x ⬝ᵥ x+s*((A *ᵥ x) ⬝ᵥ (A *ᵥ x))+t*(v ⬝ᵥ x)^2 := by
    rw [baction,haction]
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm x v,← (ip x).1]
    ring
  have ker (x : P → ℝ) (hx : B *ᵥ x = 0) : x = 0 := by
    have eq := energy x
    rw [hx,dotProduct_zero] at eq
    apply dotProduct_self_eq_zero.mp
    linarith [norm_nonneg x,mul_nonneg hs (norm_nonneg (A *ᵥ x)),mul_nonneg ht (sq_nonneg (v ⬝ᵥ x))]
  have inj : Function.Injective B.mulVec := by
    intro a b eq
    apply sub_eq_zero.mp (ker (a-b) ?_)
    rw [Matrix.mulVec_sub,eq,sub_self]
  have reg : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp inj)
  have ob : beta ≤ 1 := (div_le_one (show 0 < 1+s by linarith)).2 (by linarith)
  have ll : 0 ≤ lever := by
    change 0 ≤ v ⬝ᵥ v - beta*((A *ᵥ v) ⬝ᵥ (A *ᵥ v))
    linarith [(mul_le_mul_of_nonneg_right ob (norm_nonneg (A *ᵥ v))), (ip v).2]
  have denom : 0 < 1+t*lever := by linarith [mul_nonneg ht ll]
  have hv : v ⬝ᵥ u = lever := by
    simp only [u,lever,dotProduct_sub,dotProduct_smul,smul_eq_mul,← (ip v).1]
  have hc : H *ᵥ c = c := by simp [haction,hidden]
  have hx : H *ᵥ u = v := by
    have aa : A *ᵥ (A *ᵥ v) = A *ᵥ v := by rw [mulVec_mulVec,idem]
    have eq : s - beta - s*beta = 0 := by
      dsimp only [beta]
      field_simp [show 1+s ≠ 0 by linarith]
      ring
    calc
      H *ᵥ u = v+(s-beta-s*beta) • (A *ᵥ v) := by
        simp only [haction,u,Matrix.mulVec_sub,Matrix.mulVec_smul,aa,smul_sub,smul_smul,sub_smul]
        abel
      _ = v := by simp [eq]
  have ratio : t*(v ⬝ᵥ y) = r := by
    have term : (v ⬝ᵥ c) - (t*(v ⬝ᵥ c)/(1+t*lever))*lever =
        (v ⬝ᵥ c)/(1+t*lever) := by
      field_simp [denom.ne']
      ring
    simp only [y,dotProduct_sub,dotProduct_smul,smul_eq_mul,hv,r,term]
    rw [mul_div_assoc]
  have solves : B *ᵥ y = c := by
    rw [baction,ratio]
    change H *ᵥ (c-r • u)+r • v = c
    rw [mulVec_sub,mulVec_smul,hc,hx,sub_add_cancel]
  have inv_y : B⁻¹ *ᵥ c = y := by rw [← solves,mulVec_mulVec,B.nonsing_inv_mul reg,one_mulVec]
  refine ⟨reg,?_⟩
  have cv : c ⬝ᵥ u = c ⬝ᵥ v := by
    simp only [u,dotProduct_sub,dotProduct_smul,smul_eq_mul,adjoint_action A symm c v,
      hidden,zero_dotProduct,mul_zero,sub_zero]
  rw [correction,inv_y]
  change c ⬝ᵥ (c-r • u-c) = _
  rw [show c-r • u-c = -(r • u) by abel,dotProduct_neg,dotProduct_smul,smul_eq_mul,cv]
  dsimp only [r]
  rw [dotProduct_comm v c]
  ring

end HiddenPairRealizations
