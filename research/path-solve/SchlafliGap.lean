import NonSymmetricSparseEdits
import Mathlib.Data.Real.StarOrdered

namespace SchlafliGap

open Matrix NonSymmetricSparseEdits
open scoped Matrix BigOperators

variable {I X Y P Q : Type*}

def tensor (x : X → ℝ) (y : Y → ℝ) (i : X × Y) : ℝ := x i.1*y i.2

theorem tensor_dot [Fintype X] [Fintype Y] (x x' : X → ℝ) (y y' : Y → ℝ) :
    tensor x y ⬝ᵥ tensor x' y' = (x ⬝ᵥ x')*(y ⬝ᵥ y') := by
  simp only [dotProduct,Fintype.sum_prod_type,tensor]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem dot_sum [Fintype X] (x : X → ℝ) (s : Finset I) (f : I → X → ℝ) :
    x ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, x ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_dot [Fintype X] (x : X → ℝ) (s : Finset I) (f : I → X → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ x = ∑ i ∈ s, f i ⬝ᵥ x := by
  simp only [dotProduct_comm _ x, dot_sum]

/-- The trace map on the tensor square contracts by the square root of
the coordinate count. Orthogonality makes the tensor cross terms vanish. -/
theorem orthogonality_certificate [Fintype I] [Fintype X] [Fintype P]
    (w : I → X → ℝ) (u : I → P → ℝ) (tr : P × P → ℝ)
    (unit : ∀ i, u i ⬝ᵥ u i = 1) (trace_unit : ∀ i, tr ⬝ᵥ tensor (u i) (u i) = 1)
    (orth : ∀ i j, i ≠ j → w i ⬝ᵥ w j = 0 ∨ u i ⬝ᵥ u j = 0) :
    (∑ i, ∑ j, w i ⬝ᵥ w j) ≤ (tr ⬝ᵥ tr) * ∑ i, w i ⬝ᵥ w i := by
  classical
  let f i := tensor (w i) (tensor (u i) (u i))
  let z := ∑ i, f i
  let wsum := ∑ i, w i
  have lhs : wsum ⬝ᵥ wsum = ∑ i, ∑ j, w i ⬝ᵥ w j := by
    unfold wsum
    rw [sum_dot]
    exact Finset.sum_congr rfl fun i _ => dot_sum (w i) _ w
  have norm : z ⬝ᵥ z = ∑ i, w i ⬝ᵥ w i := by
    simp only [z,sum_dot,dot_sum,f,tensor_dot]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp [unit]
    · intro j _ ne
      rcases orth j i ne with h | h <;> simp [h]
    · simp
  have trace (k : X) : wsum k = tr ⬝ᵥ (fun a : P × P => z (k,a)) := by
    rw [show (fun a : P × P => z (k,a)) = ∑ i, (w i k) • tensor (u i) (u i) from by
      funext a
      simp only [z,f,tensor,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]]
    simp only [wsum,Finset.sum_apply,dot_sum,dotProduct_smul,smul_eq_mul,trace_unit,mul_one]
  have bound (k : X) : (wsum k)^2 ≤
      (tr ⬝ᵥ tr) * ∑ a : P × P, (z (k,a))^2 := by
    rw [trace]
    simpa only [dotProduct,pow_two] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ tr (fun a : P × P => z (k,a))
  rw [← lhs,← norm]
  calc
    wsum ⬝ᵥ wsum = ∑ k, (wsum k)^2 := by simp only [dotProduct,pow_two]
    _ ≤ ∑ k, (tr ⬝ᵥ tr) * ∑ a : P × P, (z (k,a))^2 := Finset.sum_le_sum (fun k _ => bound k)
    _ = (tr ⬝ᵥ tr) * (z ⬝ᵥ z) := by
      rw [← Finset.mul_sum]
      simp only [dotProduct,pow_two,Fintype.sum_prod_type]

def traceCoordinates {P : Type*} [DecidableEq P] (a : P × P) : ℝ :=
  if a.1 = a.2 then 1 else 0

private theorem trace_tensor [Fintype P] [DecidableEq P] (u v : P → ℝ) :
    traceCoordinates ⬝ᵥ tensor u v = u ⬝ᵥ v := by
  simp only [dotProduct,Fintype.sum_prod_type,traceCoordinates,tensor,ite_mul,zero_mul,one_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]

private theorem trace_norm [Fintype P] [DecidableEq P] :
    traceCoordinates (P := P) ⬝ᵥ traceCoordinates = (Fintype.card P : ℝ) := by
  simp only [traceCoordinates,dotProduct,Fintype.sum_prod_type]
  have s (a b : P) : (if a=b then (1:ℝ) else 0)*(if a=b then 1 else 0) =
      if a=b then 1 else 0 := by split <;> simp
  simp only [s,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,mul_one]

structure Certificate (I X Y : Type*) [Fintype X] [Fintype Y] [Fintype I] (mass : ℝ) where
  left : I → X → ℝ
  right : I → X → ℝ
  witness : I → Y → ℝ
  symmetric : ∀ i j, right i ⬝ᵥ left j = right j ⬝ᵥ left i
  diagonal : ∀ i, right i ⬝ᵥ left i = 1
  witness_unit : ∀ i, witness i ⬝ᵥ witness i = 1
  off : ∀ i j, i ≠ j → right i ⬝ᵥ left j ≠ 0 → witness i ⬝ᵥ witness j = 0
  row : ∀ i, (∑ j, witness i ⬝ᵥ witness j) = mass

def Certificate.graph [Fintype I] [Fintype X] [Fintype Y] {mass : ℝ}
    (c : Certificate I X Y mass) : SimpleGraph I where
  Adj i j := c.right i ⬝ᵥ c.left j = 0
  symm := fun i j h => (c.symmetric j i).trans h
  loopless := fun i h => one_ne_zero ((c.diagonal i).symm.trans h)

theorem Certificate.symmetric_lower [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P] {mass : ℝ}
    (c : Certificate I X Y mass)
    (h : SparseEditReduction.HasRealization starColumns port (allowsPair c.graph) P) :
    mass + 1 ≤ Fintype.card P := by
  obtain ⟨u,p,p_unit,u_perp,unit,orth⟩ := symmetric_residuals _ h
  let tr := traceCoordinates - tensor p p
  have tp : tr ⬝ᵥ tr = (Fintype.card P : ℝ)-1 := by
    simp only [tr,sub_dotProduct,dotProduct_sub,dotProduct_comm (tensor p p) traceCoordinates,
      trace_norm,trace_tensor,tensor_dot,p_unit,mul_one]
    ring
  have tu (i : I) : tr ⬝ᵥ tensor (u i) (u i) = 1 := by
    simp [tr,sub_dotProduct,trace_tensor,tensor_dot,unit i,u_perp i]
  have bound := orthogonality_certificate c.witness u tr unit tu (fun i j ne => by
    by_cases eq : c.right i ⬝ᵥ c.left j = 0
    · exact Or.inr (orth i j eq)
    · exact Or.inl (c.off i j ne eq))
  simp only [c.row,c.witness_unit,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,tp] at bound
  rw [mul_comm (Fintype.card I : ℝ)] at bound
  have lower := le_of_mul_le_mul_right bound (Nat.cast_pos.mpr (Fintype.card_pos : 0 < Fintype.card I))
  linarith

def Certificate.product {J W Z : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
    [Fintype W] [Fintype Z] {m n : ℝ}
    (a : Certificate I X Y m) (b : Certificate J W Z n) :
    Certificate (I × J) (X × W) (Y × Z) (m*n) where
  left := fun i => tensor (a.left i.1) (b.left i.2)
  right := fun i => tensor (a.right i.1) (b.right i.2)
  witness := fun i => tensor (a.witness i.1) (b.witness i.2)
  symmetric := fun i j => by simp only [tensor_dot,a.symmetric i.1 j.1,b.symmetric i.2 j.2]
  diagonal := fun i => by simp [tensor_dot,a.diagonal,b.diagonal]
  witness_unit := fun i => by simp [tensor_dot,a.witness_unit,b.witness_unit]
  off := by
    intro i j ne fit
    simp only [tensor_dot] at fit ⊢
    have nonzero := mul_ne_zero_iff.mp fit
    by_cases x : i.1 = j.1
    · have y : i.2 ≠ j.2 := fun h => ne (Prod.ext x h)
      rw [b.off i.2 j.2 y nonzero.2,mul_zero]
    · rw [a.off i.1 j.1 x nonzero.1,zero_mul]
  row := by
    intro i
    simp only [tensor_dot,Fintype.sum_prod_type,← Finset.mul_sum,b.row,← Finset.sum_mul,a.row]

/-- Rows are the six exceptional, six conic, and fifteen line classes
in the standard coordinates of the complement of the Schläfli graph. -/
def integralRows : Fin 27 → Fin 7 → ℤ :=
  ![![0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 1],
    ![2, 0, -1, -1, -1, -1, -1],
    ![2, -1, 0, -1, -1, -1, -1],
    ![2, -1, -1, 0, -1, -1, -1],
    ![2, -1, -1, -1, 0, -1, -1],
    ![2, -1, -1, -1, -1, 0, -1],
    ![2, -1, -1, -1, -1, -1, 0],
    ![1, -1, -1, 0, 0, 0, 0],
    ![1, -1, 0, -1, 0, 0, 0],
    ![1, -1, 0, 0, -1, 0, 0],
    ![1, -1, 0, 0, 0, -1, 0],
    ![1, -1, 0, 0, 0, 0, -1],
    ![1, 0, -1, -1, 0, 0, 0],
    ![1, 0, -1, 0, -1, 0, 0],
    ![1, 0, -1, 0, 0, -1, 0],
    ![1, 0, -1, 0, 0, 0, -1],
    ![1, 0, 0, -1, -1, 0, 0],
    ![1, 0, 0, -1, 0, -1, 0],
    ![1, 0, 0, -1, 0, 0, -1],
    ![1, 0, 0, 0, -1, -1, 0],
    ![1, 0, 0, 0, -1, 0, -1],
    ![1, 0, 0, 0, 0, -1, -1]]

def integralEntry (i j : Fin 27) : ℤ :=
  -(integralRows i 0 * integralRows j 0) +
    ∑ k : Fin 6, integralRows i k.succ * integralRows j k.succ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem integral_diagonal : ∀ i, integralEntry i i = 1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem integral_off : ∀ i j, i ≠ j → integralEntry i j = 0 ∨ integralEntry i j = -1 := by decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
theorem integral_row : ∀ i, (∑ j, integralEntry i j) = -9 := by decide

set_option maxRecDepth 4096 in
theorem affine_plane : ∀ i, 3 * integralRows i 0 + (∑ k : Fin 6, integralRows i k.succ) = 1 := by decide

private def u (i : Fin 27) (k : Fin 7) : ℝ := integralRows i k
private def v (i : Fin 27) : Fin 7 → ℝ :=
  Fin.cons (-u i 0) (fun k : Fin 6 => u i k.succ)

private theorem factor_entry (i j : Fin 27) : v i ⬝ᵥ u j = integralEntry i j := by
  simp [dotProduct,Fin.sum_univ_succ,u,v,integralEntry]

private def z (i : Fin 27) : Fin 7 → ℝ := Fin.cons 1 (fun k : Fin 6 => u i k.succ)
private def ell : Fin 7 → ℝ := Fin.cons 1 (fun _ : Fin 6 => -1)

private theorem ell_norm : ell ⬝ᵥ ell = 7 := by norm_num [ell,dotProduct,Fin.sum_univ_succ]
private theorem ell_z (i : Fin 27) : ell ⬝ᵥ z i = 3*u i 0 := by
  have h : 3*u i 0 + (∑ k : Fin 6, u i k.succ) = 1 := by
    unfold u
    exact_mod_cast affine_plane i
  have formula : ell ⬝ᵥ z i = 1 - ∑ k : Fin 6, u i k.succ := by
    unfold dotProduct ell z
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,one_mul,neg_one_mul,Finset.sum_neg_distrib,sub_eq_add_neg]
  rw [formula]
  linarith

private noncomputable def certificateVector (i : Fin 27) :
    ((Fin 4 × Fin 7) ⊕ (Fin 7 × Fin 7)) → ℝ :=
  (1/6 : ℝ) • Sum.elim (tensor (fun _ : Fin 4 => 1) (z i))
    (tensor ell (z i) - tensor (z i) ell)

private theorem certificate_dot (i j : Fin 27) :
    certificateVector i ⬝ᵥ certificateVector j = (1 + (integralEntry i j : ℝ))/2 := by
  have hs : z i ⬝ᵥ z j = 1 + (integralEntry i j : ℝ) + u i 0*u j 0 := by
    simp [z,dotProduct,Fin.sum_univ_succ,integralEntry,u]
    ring
  simp only [certificateVector,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  change (1/6:ℝ)*((1/6:ℝ)*(_ ⬝ᵥ _)) = _
  rw [show (Sum.elim (tensor (fun _ : Fin 4 => (1:ℝ)) (z i))
        (tensor ell (z i)-tensor (z i) ell) ⬝ᵥ
      Sum.elim (tensor (fun _ : Fin 4 => (1:ℝ)) (z j))
        (tensor ell (z j)-tensor (z j) ell)) =
      (tensor (fun _ : Fin 4 => (1:ℝ)) (z i) ⬝ᵥ tensor (fun _ : Fin 4 => (1:ℝ)) (z j)) +
      ((tensor ell (z i)-tensor (z i) ell) ⬝ᵥ (tensor ell (z j)-tensor (z j) ell)) from
    by simp [dotProduct,Fintype.sum_sum_type]]
  simp only [sub_dotProduct,dotProduct_sub,tensor_dot,ell_norm,ell_z,
    dotProduct_comm (z i) ell,dotProduct_comm (z j) ell,hs]
  have four : (fun _ : Fin 4 => (1:ℝ)) ⬝ᵥ (fun _ : Fin 4 => (1:ℝ)) = 4 := by
    norm_num [dotProduct]
  rw [four]
  ring

noncomputable def base : Certificate (Fin 27) (Fin 7) ((Fin 4 × Fin 7) ⊕ (Fin 7 × Fin 7)) 9 where
  left := u
  right := v
  witness := certificateVector
  symmetric i j := by
    rw [factor_entry,factor_entry]
    simp only [integralEntry,mul_comm]
  diagonal i := by rw [factor_entry,integral_diagonal i]; norm_num
  witness_unit i := by rw [certificate_dot,integral_diagonal i]; norm_num
  off i j ne nz := by
    rw [factor_entry] at nz
    rcases integral_off i j ne with h | h
    · exact (nz (by simp [h])).elim
    · rw [certificate_dot,h]; norm_num
  row i := by
    simp only [certificate_dot,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    have hs : (∑ j, (integralEntry i j : ℝ)) = -9 := by exact_mod_cast integral_row i
    rw [hs]
    norm_num

/-- Concrete finite powers preserve the fitting factorization and the
symmetric lower-bound certificate with multiplicative parameters. -/
def Labels : ℕ → Type
  | 0 => PUnit
  | k+1 => Fin 27 × Labels k

def Factors : ℕ → Type
  | 0 => PUnit
  | k+1 => Fin 7 × Factors k

def Witnesses : ℕ → Type
  | 0 => PUnit
  | k+1 => ((Fin 4 × Fin 7) ⊕ (Fin 7 × Fin 7)) × Witnesses k

instance (k : ℕ) : Fintype (Labels k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ k ih => letI := ih; exact inferInstanceAs (Fintype (Fin 27 × Labels k))
instance (k : ℕ) : Nonempty (Labels k) := by
  induction k with
  | zero => exact inferInstanceAs (Nonempty PUnit)
  | succ k ih => letI := ih; exact inferInstanceAs (Nonempty (Fin 27 × Labels k))
instance (k : ℕ) : DecidableEq (Labels k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ k ih => letI := ih; exact inferInstanceAs (DecidableEq (Fin 27 × Labels k))
instance (k : ℕ) : Fintype (Factors k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ k ih => letI := ih; exact inferInstanceAs (Fintype (Fin 7 × Factors k))
instance (k : ℕ) : DecidableEq (Factors k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ k ih => letI := ih; exact inferInstanceAs (DecidableEq (Fin 7 × Factors k))
instance (k : ℕ) : Fintype (Witnesses k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (((Fin 4 × Fin 7) ⊕ (Fin 7 × Fin 7)) × Witnesses k))

theorem factor_count (k : ℕ) : Fintype.card (Factors k) = 7^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Fintype.card (Fin 7 × Factors k) = _
    rw [Fintype.card_prod,Fintype.card_fin,ih,pow_succ']

noncomputable def powers (k : ℕ) : Certificate (Labels k) (Factors k) (Witnesses k) ((9:ℝ)^k) := by
  induction k with
  | zero =>
    change Certificate PUnit PUnit PUnit ((9:ℝ)^0)
    rw [pow_zero]
    exact ⟨fun _ _ => 1,fun _ _ => 1,fun _ _ => 1,fun _ _ => rfl,
      fun _ => by simp [dotProduct],fun _ => by simp [dotProduct],
      fun i j ne _ => (ne (Subsingleton.elim i j)).elim,fun _ => by simp [dotProduct]⟩
  | succ k ih =>
    change Certificate (Fin 27 × Labels k) (Fin 7 × Factors k)
      (((Fin 4 × Fin 7) ⊕ (Fin 7 × Fin 7)) × Witnesses k) _
    rw [pow_succ']
    exact base.product ih

theorem nonsymmetric_power (k : ℕ) :
    HasGeneralRealization (P := Option (Factors k))
      starColumns port (allowsPair (powers k).graph) :=
  rank_one_upper (powers k).graph (powers k).left (powers k).right
    (powers k).diagonal (fun _ _ h => h)

theorem nonsymmetric_power_order (k : ℕ) : Fintype.card (Option (Factors k)) = 7^k+1 := by
  simp [factor_count, Nat.add_comm]

theorem symmetric_power (k d : ℕ)
    (h : SparseEditReduction.HasRealization starColumns port (allowsPair (powers k).graph) (Fin d)) :
    9^k+1 ≤ d := by
  have bound := (powers k).symmetric_lower h
  exact_mod_cast (show (9:ℝ)^k+1 ≤ (d : ℝ) by simpa using bound)

end SchlafliGap
