import OrthogonalEmbeddability
import Mathlib

/-!
An obstruction to direction-injective orthogonal realization in real three-space.
The finite cycles below require orthogonality only on edges.
-/

open Matrix OrthogonalEmbeddability
open scoped BigOperators Matrix

namespace OrthogonalCycleObstructions

private theorem dot_self_pos {v : Vec} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  rw [vec3_dotProduct]
  have one_ne_zero : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
    by_contra! zero
    apply hv
    funext i
    fin_cases i
    · exact zero.1
    · exact zero.2.1
    · exact zero.2.2
  rcases one_ne_zero with h | h | h <;> nlinarith only [sq_pos_of_ne_zero h,
    sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

private theorem unit_ne_zero {v : Vec} (hv : v ⬝ᵥ v = 1) : v ≠ 0 := by
  intro heq
  simp [heq] at hv

private theorem unit_cross_ne {u v : Vec} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (huv : u ⬝ᵥ v = 0) : u ×₃ v ≠ 0 := by
  intro h
  have hn := cross_dot_cross u v u v
  simp [h, hu, hv, huv, show v ⬝ᵥ u = 0 from (dotProduct_comm _ _).trans huv] at hn

/-- A unit orthogonal pair spans its common normal's perpendicular plane. -/
private theorem plane_expand {a c p x : Vec}
    (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hp : p ⬝ᵥ p = 1)
    (hac : a ⬝ᵥ c = 0) (hap : a ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (hpx : p ⬝ᵥ x = 0) :
    x = (a ⬝ᵥ x) • a + (c ⬝ᵥ x) • c := by
  have hca : c ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans hac
  have hpa : p ⬝ᵥ a = 0 := (dotProduct_comm _ _).trans hap
  have hpc : p ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hcp
  let rem : Vec := x - ((a ⬝ᵥ x) • a + (c ⬝ᵥ x) • c)
  have hra : a ⬝ᵥ rem = 0 := by simp [rem, dotProduct_sub, dotProduct_add,
    dotProduct_smul, ha, hac]
  have hrc : c ⬝ᵥ rem = 0 := by simp [rem, dotProduct_sub, dotProduct_add,
    dotProduct_smul, hc, hca]
  have hrp : p ⬝ᵥ rem = 0 := by simp [rem, dotProduct_sub, dotProduct_add,
    dotProduct_smul, hpx, hpa, hpc]
  have hcross := common_normals_parallel (unit_cross_ne ha hc hac) hap hra hcp hrc
  obtain ⟨w, hw⟩ := (cross_zero_iff_multiple (unit_ne_zero hp)).mp hcross
  have hw0 : w = 0 := by simpa [hw, dotProduct_smul, hp] using hrp
  have hr0 : rem = 0 := by simp [hw, hw0]
  exact sub_eq_zero.mp hr0

private theorem plane_energy {a c p x : Vec}
    (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hp : p ⬝ᵥ p = 1)
    (hac : a ⬝ᵥ c = 0) (hap : a ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (hpx : p ⬝ᵥ x = 0) : x ⬝ᵥ x = (a ⬝ᵥ x)^2 + (c ⬝ᵥ x)^2 := by
  have h := congrArg (fun v : Vec => v ⬝ᵥ x) (plane_expand ha hc hp hac hap hcp hpx)
  simpa [add_dotProduct, smul_dotProduct, pow_two] using h

/-- Squared overlap changes by the squared cosine in a two-dimensional plane. -/
theorem overlap_transfer {a c p b d : Vec}
    (ha : a ⬝ᵥ a = 1) (hc : c ⬝ᵥ c = 1) (hp : p ⬝ᵥ p = 1)
    (hb : b ⬝ᵥ b = 1) (hd : d ⬝ᵥ d = 1)
    (hac : a ⬝ᵥ c = 0) (hap : a ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (hpb : p ⬝ᵥ b = 0) (hbd : b ⬝ᵥ d = 0) :
    (c ⬝ᵥ d)^2 = (a ⬝ᵥ b)^2 * (1 - (p ⬝ᵥ d)^2) := by
  let t : Vec := b ×₃ p
  have hbp : b ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans hpb
  have ht : t ⬝ᵥ t = 1 := by simp [t, cross_dot_cross, hb, hp, hbp, hpb]
  have hbt : b ⬝ᵥ t = 0 := dot_self_cross b p
  have hpt : p ⬝ᵥ t = 0 := dot_cross_self b p
  have htb : t ⬝ᵥ b = 0 := (dotProduct_comm _ _).trans hbt
  have htp : t ⬝ᵥ p = 0 := (dotProduct_comm _ _).trans hpt
  have hpc : p ⬝ᵥ c = 0 := (dotProduct_comm _ _).trans hcp
  have hbE := plane_energy ha hc hp hac hap hcp hpb
  have hcE := plane_energy hb ht hp hbt hbp htp hpc
  have htdE := plane_energy ht hp hb htp htb hpb hbd
  have htc_sq : (t ⬝ᵥ c)^2 = (a ⬝ᵥ b)^2 := by
    rw [hb] at hbE
    rw [hc, dotProduct_comm b c] at hcE
    linarith
  have htd_sq : (t ⬝ᵥ d)^2 = 1 - (p ⬝ᵥ d)^2 := by
    rw [hd] at htdE
    linarith
  have h := congrArg (fun v : Vec => v ⬝ᵥ d)
    (plane_expand hb ht hp hbt hbp htp hpc)
  have hcd : c ⬝ᵥ d = (t ⬝ᵥ c) * (t ⬝ᵥ d) := by
    simpa [add_dotProduct, smul_dotProduct, hbd] using h
  rw [hcd, mul_pow, htc_sq, htd_sq]

private noncomputable def unitRep (v : Vec) : Vec :=
  (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

private theorem unitRep_unit {v : Vec} (hv : v ≠ 0) :
    unitRep v ⬝ᵥ unitRep v = 1 := by
  have pos := dot_self_pos hv
  have root_ne := (Real.sqrt_pos.2 pos).ne'
  have sq_eq := Real.sq_sqrt pos.le
  rw [unitRep, smul_dotProduct, dotProduct_smul]
  field_simp

private theorem unitRep_orthogonal {u v : Vec} (h : u ⬝ᵥ v = 0) :
    unitRep u ⬝ᵥ unitRep v = 0 := by
  simp [unitRep, smul_dotProduct, dotProduct_smul, h]

private theorem unitRep_distinct {u v : Vec} (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : u ×₃ v ≠ 0) : unitRep u ×₃ unitRep v ≠ 0 := by
  have hroot_u := (Real.sqrt_pos.2 (dot_self_pos hu)).ne'
  have hroot_v := (Real.sqrt_pos.2 (dot_self_pos hv)).ne'
  simpa [unitRep, LinearMap.map_smul, LinearMap.smul_apply, hroot_u, hroot_v] using hd

inductive Vertex (n : ℕ)
  | outer (i : Fin n)
  | inner (i : Fin n)
  | triangle (i : Fin n)
  deriving DecidableEq

/-- Edges with a chosen orientation. -/
def Arc {n : ℕ} [NeZero n] : Vertex n → Vertex n → Prop
  | .outer i, .outer j => j = i + 1
  | .inner i, .inner j => j = i + 1
  | .triangle i, .outer j => j = i ∨ j = i + 1
  | .triangle i, .inner j => j = i
  | _, _ => False

private theorem next_ne {n : ℕ} [NeZero n] (hn : 1 < n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have hone : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hv := congrArg Fin.val hone
  change 1 % n = 0 at hv
  rw [Nat.mod_eq_of_lt hn] at hv
  exact Nat.one_ne_zero hv

/-- Two cyclic rows, with a triangle over each edge of the outer row. -/
def cycleGraph (n : ℕ) [NeZero n] (hn : 1 < n) : SimpleGraph (Vertex n) where
  Adj u v := Arc u v ∨ Arc v u
  symm _ _ := Or.symm
  loopless := by
    intro u h
    have a := h.elim id id
    cases u with
    | outer i => exact next_ne hn i a.symm
    | inner i => exact next_ne hn i a.symm
    | triangle i => exact a

private theorem cyclic_equal {n : ℕ} [NeZero n] {f : Fin n → ℝ}
    (h : ∀ i, f (i + 1) ≤ f i) : ∀ i, f (i + 1) = f i := by
  classical
  intro i
  by_contra ne
  have some_strict : ∑ j : Fin n, f (j + 1) < ∑ j : Fin n, f j :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (h i) ne⟩
  have equal : ∑ j : Fin n, f (j + 1) = ∑ j : Fin n, f j :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin n)) f
  exact (ne_of_lt some_strict) equal

/-- Any direction-injective assignment of rays would force two distinct vertices
to coincide in direction. This holds even if nonedges may be orthogonal. -/
theorem cycleGraph_not_embeddable (n : ℕ) [NeZero n] (hn : 1 < n)
    (v : Vertex n → Vec) : ¬ IsEmbedding (cycleGraph n hn) v := by
  intro emb
  let w := fun x => unitRep (v x)
  have un (x : Vertex n) : w x ⬝ᵥ w x = 1 := unitRep_unit (emb.nonzero x)
  have distinct {x y : Vertex n} (h : x ≠ y) : w x ×₃ w y ≠ 0 :=
    unitRep_distinct (emb.nonzero x) (emb.nonzero y) (emb.distinct x y h)
  have orth {x y : Vertex n} (h : Arc x y ∨ Arc y x) : w x ⬝ᵥ w y = 0 :=
    unitRep_orthogonal (emb.orthogonal x y h)
  let a := fun i => w (.outer i)
  let b := fun i => w (.inner i)
  let p := fun i => w (.triangle i)
  have haa (i : Fin n) : a i ⬝ᵥ a (i + 1) = 0 :=
    orth (Or.inl rfl)
  have hpa (i : Fin n) : p i ⬝ᵥ a i = 0 :=
    orth (Or.inl (Or.inl rfl))
  have hpa' (i : Fin n) : p i ⬝ᵥ a (i + 1) = 0 :=
    orth (Or.inl (Or.inr rfl))
  have hpb (i : Fin n) : p i ⬝ᵥ b i = 0 := orth (Or.inl rfl)
  have hbb (i : Fin n) : b i ⬝ᵥ b (i + 1) = 0 := orth (Or.inl rfl)
  let f := fun i : Fin n => (a i ⬝ᵥ b i)^2
  have transfer (i : Fin n) : f (i + 1) = f i * (1 - (p i ⬝ᵥ b (i + 1))^2) := by
    exact overlap_transfer (un _) (un _) (un _) (un _) (un _) (haa i)
      ((dotProduct_comm _ _).trans (hpa i)) ((dotProduct_comm _ _).trans (hpa' i))
      (hpb i) (hbb i)
  have mono (i : Fin n) : f (i + 1) ≤ f i := by
    rw [transfer]
    have hnonneg : 0 ≤ f i := sq_nonneg _
    exact mul_le_of_le_one_right hnonneg (sub_le_self _ (sq_nonneg _))
  let i : Fin n := 0
  have ha_p_ne : a i ×₃ p i ≠ 0 := distinct (by simp)
  have hc_b_ne : a (i + 1) ×₃ b i ≠ 0 := distinct (by simp)
  have hab_ne : a i ⬝ᵥ b i ≠ 0 := by
    intro zero
    exact hc_b_ne (common_normals_parallel ha_p_ne (haa i) zero (hpa' i) (hpb i))
  have fact : f i ≠ 0 := pow_ne_zero _ hab_ne
  have prod_eq : f i * (p i ⬝ᵥ b (i + 1))^2 = 0 := by
    have h := transfer i
    rw [cyclic_equal mono i] at h
    linarith only [sub_mul (1 : ℝ) ((p i ⬝ᵥ b (i + 1))^2) (f i),
      show (1 - (p i ⬝ᵥ b (i + 1))^2) * f i = f i * (1 - (p i ⬝ᵥ b (i + 1))^2)
        from mul_comm _ _, h]
  have hpb' : p i ⬝ᵥ b (i + 1) = 0 :=
    pow_eq_zero (Or.resolve_left (mul_eq_zero.mp prod_eq) fact)
  have hp_pair : p i ×₃ p (i + 1) ≠ 0 := distinct (by
    exact fun h => next_ne hn i (Vertex.triangle.inj h).symm)
  have hc_d : a (i + 1) ×₃ b (i + 1) ≠ 0 := distinct (by simp)
  exact hc_d (common_normals_parallel hp_pair (hpa' i) hpb' (hpa (i + 1)) (hpb (i + 1)))

/-- One open-chain step is projectively injective if the old and new normals
have nonzero inner product. All identities apply over the rationals. -/
theorem cross_step_injective {K : Type*} [Field K] {p q x y : VecOver K}
    (hp : p ⬝ᵥ q ≠ 0) (hpx : p ⬝ᵥ x = 0) (hpy : p ⬝ᵥ y = 0)
    {k : K} (heq : q ×₃ x = k • (q ×₃ y)) : x = k • y := by
  have hq : q ≠ 0 := by
    intro h
    exact hp (by simp [h])
  have hcross : q ×₃ (x - k • y) = 0 := by
    rw [LinearMap.map_sub, LinearMap.map_smul, heq, sub_self]
  obtain ⟨u, hu⟩ := (cross_zero_iff_multiple hq).mp hcross
  have hh := congrArg (fun v : VecOver K => p ⬝ᵥ v) hu
  have hz : u * (p ⬝ᵥ q) = 0 := by
    simpa [dotProduct_sub, dotProduct_smul, hpx, hpy, eq_comm] using hh
  have hu0 : u = 0 := Or.resolve_right (mul_eq_zero.mp hz) hp
  exact sub_eq_zero.mp (by simpa [hu0] using hu)

#print axioms overlap_transfer
#print axioms cycleGraph_not_embeddable
#print axioms cross_step_injective

end OrthogonalCycleObstructions
