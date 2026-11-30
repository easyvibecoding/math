import SparseEditReduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.VecNotation

namespace NonSymmetricSparseEdits

open Matrix SparseEditReduction
open scoped Matrix BigOperators

/-- The source and the reduced model each inject and read at one port.
The reduced edit matrices may be nonsymmetric. -/
def HasGeneralRealization {I N P : Type*} [Fintype N] [DecidableEq N]
    [Fintype P] [DecidableEq P] (w : I → N → ℝ) (h : N → ℝ) (allows : Finset I → Prop) : Prop :=
  ∃ (A : I → Matrix P P ℝ) (c : P → ℝ),
    ∀ s, allows s → ∀ z, (∀ i ∈ s, 0 ≤ z i) →
      IsUnit (pencil A s z).det ∧
      correction (pencil A s z) c = correction (pencil (editMatrices w) s z) h

private theorem dot_sum {I N : Type*} [Fintype N] (x : N → ℝ) (s : Finset I) (f : I → N → ℝ) :
    x ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, x ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_dot {I N : Type*} [Fintype N] (x : N → ℝ) (s : Finset I) (f : I → N → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ x = ∑ i ∈ s, f i ⬝ᵥ x := by
  simp only [dotProduct_comm _ x, dot_sum]

private theorem outer_mulVec {P : Type*} [Fintype P] (u v x : P → ℝ) :
    vecMulVec u v *ᵥ x = (v ⬝ᵥ x) • u := by
  funext i
  simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm _ (u i)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pencil_action {I P : Type*} [Fintype P] [DecidableEq P]
    (u v : I → P → ℝ) (s : Finset I) (z : I → ℝ) (x : P → ℝ) :
    pencil (fun i => vecMulVec (u i) (v i)) s z *ᵥ x =
      x + ∑ i ∈ s, (z i * (v i ⬝ᵥ x)) • u i := by
  classical
  simp only [pencil, Matrix.add_mulVec, Matrix.one_mulVec, add_right_inj]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Matrix.add_mulVec,Matrix.smul_mulVec_assoc,
      ih,outer_mulVec,smul_smul]

/-- A bilateral factorization of the prescribed inner products is
sufficient for a regular exact rank-one pencil on every allowed support. -/
theorem bilateral_gram_realization {I N P : Type*} [Fintype N] [DecidableEq N]
    [Fintype P] [DecidableEq P] (w : I → N → ℝ) (h : N → ℝ)
    (allows : Finset I → Prop) (u v : I → P → ℝ) (c : P → ℝ)
    (left : ∀ i, c ⬝ᵥ u i = w i ⬝ᵥ h) (right : ∀ i, v i ⬝ᵥ c = w i ⬝ᵥ h)
    (entries : ∀ s, allows s → ∀ i ∈ s, ∀ j ∈ s, v i ⬝ᵥ u j = w i ⬝ᵥ w j) :
    HasGeneralRealization (P := P) w h allows := by
  refine ⟨fun i => vecMulVec (u i) (v i), c, ?_⟩
  intro s hs z nonneg
  let B := pencil (editMatrices w) s z
  let C := pencil (fun i => vecMulVec (u i) (v i)) s z
  have regB : IsUnit B.det := positive_pencil w s z nonneg
  have injectB : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr regB)
  have injectC : Function.Injective C.mulVec := by
    have ker (x : P → ℝ) (hx : C *ᵥ x = 0) : x = 0 := by
      rw [show C = pencil (fun i => vecMulVec (u i) (v i)) s z from rfl,pencil_action] at hx
      let y : N → ℝ := -(∑ j ∈ s, (z j*(v j ⬝ᵥ x)) • w j)
      have eq (i : I) (hi : i ∈ s) : w i ⬝ᵥ y = v i ⬝ᵥ x := by
        have eq0 := congrArg (dotProduct (v i)) hx
        simp only [dotProduct_add,dot_sum,dotProduct_smul,smul_eq_mul,dotProduct_zero] at eq0
        have es : (∑ j ∈ s, (z j * v j ⬝ᵥ x) * (v i ⬝ᵥ u j)) =
            ∑ j ∈ s, (z j * v j ⬝ᵥ x) * (w i ⬝ᵥ w j) :=
          Finset.sum_congr rfl fun j hj => by rw [entries s hs i hi j hj]
        rw [es] at eq0
        simp only [y,dotProduct_neg,dot_sum,dotProduct_smul,smul_eq_mul]
        linarith
      have zero : B *ᵥ y = 0 := by
        rw [show B = pencil (editMatrices w) s z from rfl,pencil_mulVec]
        simp only [PatchTemplates.shifted]
        rw [Finset.sum_congr rfl (fun j hj => by rw [eq j hj])]
        exact neg_add_cancel _
      have yz : y = 0 := injectB (zero.trans (Matrix.mulVec_zero B).symm)
      have ys : ∀ i ∈ s, v i ⬝ᵥ x = 0 := fun i hi => by rw [← eq i hi,yz,dotProduct_zero]
      rw [Finset.sum_eq_zero (fun i hi => by rw [ys i hi,mul_zero,zero_smul]),add_zero] at hx
      exact hx
    intro a b eq
    have diff : C *ᵥ (a-b) = 0 := by rw [Matrix.mulVec_sub,eq,sub_self]
    exact sub_eq_zero.mp (ker _ diff)
  have regC : IsUnit C.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp injectC)
  let x := B⁻¹ *ᵥ h
  have bx : B *ᵥ x = h := by
    dsimp only [x]
    rw [mulVec_mulVec,B.mul_nonsing_inv regB,one_mulVec]
  let y := c - ∑ j ∈ s, (z j*(w j ⬝ᵥ x)) • u j
  have overlap (i : I) (hi : i ∈ s) : v i ⬝ᵥ y = w i ⬝ᵥ x := by
    have e := congrArg (dotProduct (w i)) bx
    rw [show B = pencil (editMatrices w) s z from rfl,pencil_mulVec] at e
    simp only [PatchTemplates.shifted,dotProduct_add,dot_sum,dotProduct_smul,smul_eq_mul] at e
    simp only [y,dotProduct_sub,dot_sum,dotProduct_smul,smul_eq_mul,right]
    rw [Finset.sum_congr rfl (fun j hj => by rw [entries s hs i hi j hj]), ← e]
    ring
  have cy : C *ᵥ y = c := by
    rw [show C = pencil (fun i => vecMulVec (u i) (v i)) s z from rfl,pencil_action]
    rw [Finset.sum_congr rfl (fun j hj => by rw [overlap j hj])]
    exact sub_add_cancel _ _
  have y_eq : C⁻¹ *ᵥ c = y := by
    rw [← cy,mulVec_mulVec,C.nonsing_inv_mul regC,one_mulVec]
  have dx : x - h = -(∑ i ∈ s, (z i*(w i ⬝ᵥ x)) • w i) := by
    rw [show B = pencil (editMatrices w) s z from rfl,pencil_mulVec,PatchTemplates.shifted] at bx
    rw [← bx]
    abel
  have dy : y - c = -(∑ i ∈ s, (z i*(w i ⬝ᵥ x)) • u i) := by dsimp [y]; abel
  refine ⟨regC,?_⟩
  change c ⬝ᵥ (C⁻¹ *ᵥ c-c) = h ⬝ᵥ (x-h)
  rw [y_eq,dy,dx]
  conv_rhs => rw [dotProduct_comm h]
  simp only [dotProduct_neg,neg_dotProduct,dot_sum,sum_dot,dotProduct_smul,
    smul_dotProduct,smul_eq_mul,left]

section Star

variable {I N P : Type*} [Fintype I] [DecidableEq I]
  [Fintype N] [Fintype P] [DecidableEq P]

/-- The center shunt can be queried together with every leaf. -/
def withCenter (G : SimpleGraph I) : SimpleGraph (Option I) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => G.Adj i j
  symm := by
    intro i j e
    cases i <;> cases j
    · exact e
    · trivial
    · trivial
    · exact G.symm e
  loopless := by
    intro i e
    cases i
    · exact e
    · exact G.loopless _ e

def allowsPair (G : SimpleGraph I) (s : Finset (Option I)) : Prop :=
  s.card ≤ 2 ∧ (withCenter G).IsClique (s : Set (Option I))

omit [Fintype I] [DecidableEq I] in
private theorem allows_sub (G : SimpleGraph I) {t s : Finset (Option I)}
    (sub : t ⊆ s) (hs : allowsPair G s) : allowsPair G t :=
  ⟨(Finset.card_le_card sub).trans hs.1, hs.2.subset sub⟩

omit [Fintype I] [DecidableEq I] in
private theorem permits_single (G : SimpleGraph I) (i : Option I) : allowsPair G {i} :=
  ⟨by simp,by simp⟩

omit [Fintype I] in
private theorem permits_pair (G : SimpleGraph I) {i j : Option I}
    (e : (withCenter G).Adj i j) : allowsPair G {i,j} :=
  ⟨Finset.card_le_two, by simpa only [Finset.coe_insert, Finset.coe_singleton] using
    SimpleGraph.isClique_pair.mpr (fun _ => e)⟩

def lift (u : I → N → ℝ) (i : Option I) : Option N → ℝ
  | none => 1
  | some k => i.elim 0 (fun j => u j k)

omit [Fintype I] [DecidableEq I] in
theorem lift_dot (u v : I → N → ℝ) (i j : Option I) :
    lift u i ⬝ᵥ lift v j = 1 + match i,j with
      | some a,some b => u a ⬝ᵥ v b
      | _,_ => 0 := by
  rcases i with a | _ <;> rcases j with b | _ <;>
    simp [lift,dotProduct,Fintype.sum_option]

def port : Option I → ℝ := lift (fun _ _ => 0 : I → I → ℝ) none

/-- With unit ground shunts, a branch column is the center basis vector
minus its leaf basis vector. -/
def starColumns : Option I → Option I → ℝ := lift (fun i => -(Pi.single i 1))

private theorem source_overlap (i : Option I) : starColumns i ⬝ᵥ port = 1 := by
  cases i <;> simp [starColumns,port,lift_dot]

private theorem source_gram (i j : Option I) :
    starColumns i ⬝ᵥ starColumns j = 1 + match i,j with
      | some a,some b => if a = b then 1 else 0
      | _,_ => 0 := by
  cases i <;> cases j <;> simp [starColumns,lift_dot,dotProduct_single,Pi.single_apply,eq_comm]

theorem rank_one_upper (G : SimpleGraph I)
    (u v : I → P → ℝ)
    (diag : ∀ i, v i ⬝ᵥ u i = 1) (edge : ∀ i j, G.Adj i j → v i ⬝ᵥ u j = 0) :
    HasGeneralRealization (P := Option P) starColumns port (allowsPair G) := by
  let c := lift u none
  apply bilateral_gram_realization starColumns port (allowsPair G) (lift u) (lift v) c
  · intro i
    cases i <;> simp [c,lift_dot,source_overlap]
  · intro i
    cases i <;> simp [c,lift_dot,source_overlap]
  · intro s hs i hi j hj
    rw [lift_dot,source_gram]
    cases i with
    | none => cases j <;> rfl
    | some a =>
      cases j with
      | none => rfl
      | some b =>
        by_cases eq : a = b
        · simp [eq,diag]
        · have e : G.Adj a b := hs.2 hi hj (fun h => eq (Option.some.inj h))
          simp [eq,edge a b e]

theorem symmetric_residuals (G : SimpleGraph I)
    (h : HasRealization starColumns port (allowsPair G) P) :
    ∃ (r : I → P → ℝ) (p : P → ℝ), p ⬝ᵥ p = 1 ∧ (∀ i, p ⬝ᵥ r i = 0) ∧
      (∀ i, r i ⬝ᵥ r i = 1) ∧ (∀ i j, G.Adj i j → r i ⬝ᵥ r j = 0) := by
  obtain ⟨v,_,_,entries⟩ := (realization_iff_gram starColumns port (allowsPair G)
    (fun _ _ => allows_sub G) (permits_single G)
    (fun i => by rw [source_overlap]; exact one_ne_zero)).mp h
  have anchor : v none ⬝ᵥ v none = 1 := by
    simpa [source_gram] using entries {none} (permits_single G none) none (by simp) none (by simp)
  have from_none (i : I) : v none ⬝ᵥ v (some i) = 1 := by
    have e : (withCenter G).Adj none (some i) := trivial
    simpa [source_gram] using entries {none,some i} (permits_pair G e) none (by simp) (some i) (by simp)
  refine ⟨fun i => v (some i) - v none, v none, anchor, ?_, ?_, ?_⟩
  · intro i
    simp [dotProduct_sub,from_none i,anchor]
  · intro i
    have norm : v (some i) ⬝ᵥ v (some i) = 2 := by
      simpa [source_gram,one_add_one_eq_two] using
        entries {some i} (permits_single G (some i)) (some i) (by simp) (some i) (by simp)
    norm_num [sub_dotProduct,dotProduct_sub,anchor,from_none,dotProduct_comm (v (some i)) (v none),norm]
  · intro i j e
    have adj : (withCenter G).Adj (some i) (some j) := e
    have cross : v (some i) ⬝ᵥ v (some j) = 1 := by
      simpa [source_gram,e.ne] using
        entries {some i,some j} (permits_pair G adj) (some i) (by simp) (some j) (by simp)
    simp [sub_dotProduct,dotProduct_sub,anchor,from_none,dotProduct_comm (v (some i)) (v none),cross]

end Star
end NonSymmetricSparseEdits
