import MatroidOrthogonality
import Mathlib.Data.Real.Irrational
import Mathlib.NumberTheory.Zsqrtd.Basic

namespace OrthogonalRealizationSpaces

open OrthogonalEmbeddability Matrix
open scoped Matrix

@[local simp] private theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

/-- On the open chart where the third cross-product coordinate is a unit,
the common line normal is fixed even over rings with nilpotents.
The other charts are obtained by permuting coordinates. -/
theorem normal_eq_on_chart {R : Type*} [CommRing R] (p q n : VecOver R) (u : R)
    (hu : u * (p ×₃ q) 2 = 1) (hp : p ⬝ᵥ n = 0) (hq : q ⬝ᵥ n = 0) :
    n = (u * n 2) • (p ×₃ q) := by
  have h0 : (p ×₃ q) 2 * n 0 = (p ×₃ q) 0 * n 2 := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, vec3_at_two] at hp hq ⊢
    linear_combination q 1 * hp - p 1 * hq
  have h1 : (p ×₃ q) 2 * n 1 = (p ×₃ q) 1 * n 2 := by
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, vec3_at_two] at hp hq ⊢
    linear_combination p 0 * hq - q 0 * hp
  have h (i : Fin 3) : (p ×₃ q) 2 * n i = (p ×₃ q) i * n 2 := by
    fin_cases i
    · exact h0
    · exact h1
    · rfl
  funext i
  calc
    n i = (u * (p ×₃ q) 2) * n i := by rw [hu, one_mul]
    _ = (u * n 2) * (p ×₃ q) i := by rw [mul_assoc, h i]; ring
    _ = ((u * n 2) • (p ×₃ q)) i := rfl

/-- The four incidence equations on the normalized affine chart are equivalent
to the square-root equation, over any commutative ring. -/
theorem normalized_square_chart {R : Type*} [CommRing R] (x y z b : R) :
    ((![1, 1, 1] ×₃ ![1, -1, 0]) ⬝ᵥ ![b, 0, 1] = 0 ∧
     (![x, 0, 1] ×₃ ![1, -1, 0]) ⬝ᵥ ![0, y, 1] = 0 ∧
     (![0, 1, 1] ×₃ ![x, 0, 1]) ⬝ᵥ ![z, -1, 0] = 0 ∧
     (![b, 0, 1] ×₃ ![0, y, 1]) ⬝ᵥ ![z, -1, 0] = 0) ↔
      b = 2 ∧ y = x ∧ z = x ∧ x ^ 2 = 2 := by
  simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, vec3_at_two]
  constructor
  · rintro ⟨hb, hy, hz, hsq⟩
    have hb' : b = 2 := by linear_combination hb
    have hy' : y = x := by linear_combination hy
    have hz' : z = x := by linear_combination hz
    refine ⟨hb', hy', hz', ?_⟩
    rw [hb', hy', hz'] at hsq
    linear_combination -hsq
  · rintro ⟨rfl, rfl, rfl, hx⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · linear_combination -hx

/-- The rational obstruction needs no bounds on the vector coordinates. -/
theorem no_rational_square_root_two : ¬ ∃ x : ℚ, x ^ 2 = 2 := by
  rintro ⟨x, hx⟩
  have hsq : (x : ℝ) ^ 2 = 2 := by exact_mod_cast hx
  have ha : Real.sqrt 2 = |(x : ℝ)| := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|x|, by simpa using ha.symm⟩

namespace QuadraticGraph

inductive Point
  | o | e | n | t | i | j | d | b | x | y | z
  deriving DecidableEq, Fintype

inductive Line
  | oe | on | en | et | nt | td | ij | jx | dx | bz
  deriving DecidableEq, Fintype

def pointsOn : Line → List Point
  | .oe => [.o, .e, .i, .b, .x]
  | .on => [.o, .n, .j, .y]
  | .en => [.e, .n, .d, .z]
  | .et => [.e, .t, .j]
  | .nt => [.n, .t, .i]
  | .td => [.t, .d, .b]
  | .ij => [.i, .j, .d]
  | .jx => [.j, .x, .z]
  | .dx => [.d, .x, .y]
  | .bz => [.b, .y, .z]

def incident (p : Point) (l : Line) : Prop := p ∈ pointsOn l

instance (p : Point) (l : Line) : Decidable (incident p l) :=
  inferInstanceAs (Decidable (p ∈ pointsOn l))

def graph : SimpleGraph (Point ⊕ Line) := incidenceGraph incident

open Zsqrtd

private def point : Point → VecOver (Zsqrtd 2)
  | .o => ![0, 0, 1]
  | .e => ![1, 0, 0]
  | .n => ![0, 1, 0]
  | .t => ![1, 1, 1]
  | .i => ![1, 0, 1]
  | .j => ![0, 1, 1]
  | .d => ![1, -1, 0]
  | .b => ![2, 0, 1]
  | .x => ![sqrtd, 0, 1]
  | .y => ![0, sqrtd, 1]
  | .z => ![sqrtd, -1, 0]

private def normal : Line → VecOver (Zsqrtd 2)
  | .oe => ![0, 1, 0]
  | .on => ![1, 0, 0]
  | .en => ![0, 0, 1]
  | .et => ![0, 1, -1]
  | .nt => ![1, 0, -1]
  | .td => ![1, 1, -2]
  | .ij => ![1, 1, -1]
  | .jx => ![1, sqrtd, -sqrtd]
  | .dx => ![1, 1, -sqrtd]
  | .bz => ![1, sqrtd, -2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Kernel-checked incidence table in the integer quadratic ring. -/
private theorem quadratic_incidence : IsIncidenceRealization incident point normal := by
  constructor
  · intro p
    cases p <;> decide
  · intro l
    cases l <;> decide
  · intro p q
    cases p <;> cases q <;> decide
  · intro l m
    cases l <;> cases m <;> decide
  · intro p l
    cases p <;> cases l <;> decide

private theorem dot_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (v w : VecOver R) : (f ∘ v) ⬝ᵥ (f ∘ w) = f (v ⬝ᵥ w) := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem cross_map {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (v w : VecOver R) : (f ∘ v) ×₃ (f ∘ w) = f ∘ (v ×₃ w) := by
  funext i
  fin_cases i <;> simp [cross_apply]

private theorem vector_map_nonzero {R K : Type*} [CommRing R] [CommRing K]
    {f : R →+* K} (hf : Function.Injective f) {v : VecOver R} (hv : v ≠ 0) :
    f ∘ v ≠ 0 := by
  intro eq
  apply hv
  funext i
  apply hf
  simpa using congrFun eq i

theorem embeds_faithfully_of_root {K : Type} [Field K] [CharZero K] {x : K}
    (hx : x ^ 2 = 2) :
    ∃ w : Point ⊕ Line → VecOver K, IsEmbedding graph w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ graph.Adj a b) := by
  let r : {r : K // r * r = ((2 : ℤ) : K)} := ⟨x, by simpa [pow_two] using hx⟩
  let f : Zsqrtd 2 →+* K := Zsqrtd.lift r
  have hf : Function.Injective f := Zsqrtd.lift_injective r fun n hn => by
    apply no_rational_square_root_two
    refine ⟨(n : ℚ), ?_⟩
    exact_mod_cast (show n ^ 2 = 2 by simpa [pow_two] using hn.symm)
  have realization : IsIncidenceRealization incident (fun p => f ∘ point p)
      (fun l => f ∘ normal l) := by
    refine ⟨fun p => vector_map_nonzero hf (quadratic_incidence.point_nonzero p),
      fun l => vector_map_nonzero hf (quadratic_incidence.normal_nonzero l), ?_, ?_, ?_⟩
    · intro p q hpq
      rw [cross_map]
      exact vector_map_nonzero hf (quadratic_incidence.point_distinct p q hpq)
    · intro l m hlm
      rw [cross_map]
      exact vector_map_nonzero hf (quadratic_incidence.normal_distinct l m hlm)
    · intro p l
      rw [dot_map, ← f.map_zero, hf.eq_iff]
      exact quadratic_incidence.exact_incidence p l
  exact incidence_gives_faithful_embedding realization

variable {K : Type*} [Field K]

private theorem collinear_of_incident {u v w n : VecOver K} (hn : n ≠ 0)
    (hu : u ⬝ᵥ n = 0) (hv : v ⬝ᵥ n = 0) (hw : w ⬝ᵥ n = 0) :
    (u ×₃ v) ⬝ᵥ w = 0 := by
  rw [dotProduct_comm]
  by_cases h : u ×₃ v = 0
  · simp [h]
  · obtain ⟨a, ha⟩ := (cross_zero_iff_multiple h).mp
      (common_normals_parallel h (dot_self_cross u v) hu (dot_cross_self u v) hv)
    have ha_ne : a ≠ 0 := fun zero => hn (by simp [ha, zero])
    simpa [ha, dotProduct_smul, ha_ne] using hw

private theorem collinear_of_scaled {u v w : VecOver K} {a b c : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : ((a • u) ×₃ (b • v)) ⬝ᵥ (c • w) = 0) : (u ×₃ v) ⬝ᵥ w = 0 := by
  simpa [LinearMap.map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul,
    ha, hb, hc] using h

/-- The incidence constraints of the 21-vertex graph force a root, even when
orthogonality is required only on edges. -/
theorem root_of_embedding {w : Point ⊕ Line → VecOver K} (hw : IsEmbedding graph w) :
    ∃ x : K, x ^ 2 = 2 := by
  let p (pt : Point) := w (.inl pt)
  let n (ln : Line) := w (.inr ln)
  have edge (pt : Point) (ln : Line) (h : incident pt ln) : p pt ⬝ᵥ n ln = 0 :=
    hw.orthogonal (.inl pt) (.inr ln) h
  have off (first second : Point) (l m : Line) (distinct : first ≠ second) (lm : l ≠ m)
      (sl : incident second l) (fm : incident first m) (sm : incident second m) :
      p first ⬝ᵥ n l ≠ 0 := by
    intro h
    exact hw.distinct (.inr l) (.inr m) (by simpa using lm)
      (common_normals_parallel (hw.distinct (.inl first) (.inl second) (by simpa using distinct))
        h (edge first m fm) (edge second l sl) (edge second m sm))
  have e0 := off .e .o .on .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have n1 := off .n .o .oe .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have t0 := off .t .n .on .nt (by decide) (by decide) (by decide) (by decide) (by decide)
  have t1 := off .t .e .oe .et (by decide) (by decide) (by decide) (by decide) (by decide)
  have t2 := off .t .e .en .et (by decide) (by decide) (by decide) (by decide) (by decide)
  have i2 := off .i .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have j2 := off .j .n .en .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have d0 := off .d .n .on .en (by decide) (by decide) (by decide) (by decide) (by decide)
  have b2 := off .b .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have x2 := off .x .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have y2 := off .y .n .en .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have z1 := off .z .e .oe .en (by decide) (by decide) (by decide) (by decide) (by decide)
  let axis : Fin 3 → Line := ![.on, .oe, .en]
  let A : Matrix (Fin 3) (Fin 3) K :=
    fun i j => n (axis j) i / (p .t ⬝ᵥ n (axis j))
  let c (pt : Point) := p pt ᵥ* A
  have coord (pt : Point) (j : Fin 3) :
      c pt j = (p pt ⬝ᵥ n (axis j)) / (p .t ⬝ᵥ n (axis j)) := by
    change (∑ k : Fin 3, p pt k * (n (axis j) k / (p .t ⬝ᵥ n (axis j)))) = _
    simp only [dotProduct, Fin.sum_univ_three, mul_div_assoc, add_div]
  have c0 (pt : Point) : c pt 0 = (p pt ⬝ᵥ n .on) / (p .t ⬝ᵥ n .on) := coord pt 0
  have c1 (pt : Point) : c pt 1 = (p pt ⬝ᵥ n .oe) / (p .t ⬝ᵥ n .oe) := coord pt 1
  have c2 (pt : Point) : c pt 2 = (p pt ⬝ᵥ n .en) / (p .t ⬝ᵥ n .en) := coord pt 2
  have col (first second third : Point) (l : Line) (hf : incident first l)
      (hs : incident second l) (ht : incident third l) :
      (c first ×₃ c second) ⬝ᵥ c third = 0 := by
    have h : Matrix.of ![c third, c first, c second] =
        Matrix.of ![p third, p first, p second] * A := by
      ext a b
      fin_cases a <;> rfl
    have hdet : (Matrix.of ![p third, p first, p second]).det = 0 := by
      change Matrix.det ![p third, p first, p second] = 0
      rw [← triple_product_eq_det, dotProduct_comm (p third)]
      exact collinear_of_incident (hw.nonzero (.inr l))
        (edge first l hf) (edge second l hs) (edge third l ht)
    rw [dotProduct_comm, triple_product_eq_det]
    change (Matrix.of ![c third, c first, c second]).det = 0
    rw [h, det_mul, hdet, zero_mul]
  have colOf (first second third : Point) (l : Line) (hf : incident first l)
      (hs : incident second l) (ht : incident third l) {u v w : VecOver K} {a b s : K}
      (hu : c first = a • u) (hv : c second = b • v) (hw : c third = s • w)
      (ha : a ≠ 0) (hb : b ≠ 0) (hn : s ≠ 0) : (u ×₃ v) ⬝ᵥ w = 0 := by
    have h := col first second third l hf hs ht
    rw [hu, hv, hw] at h
    exact collinear_of_scaled ha hb hn h
  have raw (pt : Point) : c pt = (1 : K) • c pt := by simp
  have from_oe (pt : Point) (h : incident pt .oe) : c pt 1 = 0 := by
    simp [c1, edge pt .oe h]
  have from_on (pt : Point) (h : incident pt .on) : c pt 0 = 0 := by
    simp [c0, edge pt .on h]
  have from_en (pt : Point) (h : incident pt .en) : c pt 2 = 0 := by
    simp [c2, edge pt .en h]
  have he0 : c .e 0 ≠ 0 := by rw [c0]; exact div_ne_zero e0 t0
  have hn1 : c .n 1 ≠ 0 := by rw [c1]; exact div_ne_zero n1 t1
  have hi2 : c .i 2 ≠ 0 := by rw [c2]; exact div_ne_zero i2 t2
  have hj2 : c .j 2 ≠ 0 := by rw [c2]; exact div_ne_zero j2 t2
  have hd0 : c .d 0 ≠ 0 := by rw [c0]; exact div_ne_zero d0 t0
  have hb2 : c .b 2 ≠ 0 := by rw [c2]; exact div_ne_zero b2 t2
  have hx2 : c .x 2 ≠ 0 := by rw [c2]; exact div_ne_zero x2 t2
  have hy2 : c .y 2 ≠ 0 := by rw [c2]; exact div_ne_zero y2 t2
  have hz1 : c .z 1 ≠ 0 := by rw [c1]; exact div_ne_zero z1 t1
  have ht : c .t = (1 : K) • ![1, 1, 1] := by
    funext j
    fin_cases j <;> simp [c0, c1, c2, t0, t1, t2]
  have he : c .e = c .e 0 • ![1, 0, 0] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, from_oe .e (by decide), from_en .e (by decide)]
  have hn : c .n = c .n 1 • ![0, 1, 0] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, from_on .n (by decide), from_en .n (by decide)]
  have hi : c .i = c .i 2 • ![1, 0, 1] := by
    have h := colOf .n .t .i .nt (by decide) (by decide) (by decide)
      hn ht (raw _) hn1 one_ne_zero one_ne_zero
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      vec3_at_two] at h
    have hi0 : c .i 0 = c .i 2 := by linear_combination h
    funext j
    fin_cases j <;> simp [Pi.smul_apply, hi0, from_oe .i (by decide)]
  have hj : c .j = c .j 2 • ![0, 1, 1] := by
    have h := colOf .e .t .j .et (by decide) (by decide) (by decide)
      he ht (raw _) he0 one_ne_zero one_ne_zero
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      vec3_at_two] at h
    have hj1 : c .j 1 = c .j 2 := by linear_combination -h
    funext j
    fin_cases j <;> simp [Pi.smul_apply, hj1, from_on .j (by decide)]
  have hd : c .d = c .d 0 • ![1, -1, 0] := by
    have h := colOf .i .j .d .ij (by decide) (by decide) (by decide)
      hi hj (raw _) hi2 hj2 one_ne_zero
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      vec3_at_two, from_en .d (by decide)] at h
    have hd1 : c .d 1 = -c .d 0 := by linear_combination -h
    funext j
    fin_cases j <;> simp [Pi.smul_apply, hd1, from_en .d (by decide)]
  have hb : c .b = c .b 2 • ![2, 0, 1] := by
    have h := colOf .t .d .b .td (by decide) (by decide) (by decide)
      ht hd (raw _) one_ne_zero hd0 one_ne_zero
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
      vec3_at_two, from_oe .b (by decide)] at h
    have hb0 : c .b 0 = c .b 2 * 2 := by linear_combination h
    funext j
    fin_cases j <;> simp [Pi.smul_apply, hb0, from_oe .b (by decide)]
  let x := c .x 0 / c .x 2
  let y := c .y 1 / c .y 2
  let z := c .z 0 / -c .z 1
  have hx : c .x = c .x 2 • ![x, 0, 1] := by
    funext j
    fin_cases j
    · exact (mul_div_cancel₀ _ hx2).symm
    · simp [Pi.smul_apply, from_oe .x (by decide)]
    · simp [Pi.smul_apply]
  have hy : c .y = c .y 2 • ![0, y, 1] := by
    funext j
    fin_cases j
    · simp [Pi.smul_apply, from_on .y (by decide)]
    · exact (mul_div_cancel₀ _ hy2).symm
    · simp [Pi.smul_apply]
  have hz : c .z = (-c .z 1) • ![z, -1, 0] := by
    funext j
    fin_cases j
    · exact (mul_div_cancel₀ _ (neg_ne_zero.mpr hz1)).symm
    · simp [Pi.smul_apply]
    · simp [Pi.smul_apply, from_en .z (by decide)]
  exact ⟨x, ((normalized_square_chart x y z 2).mp
    ⟨colOf .t .d .b .td (by decide) (by decide) (by decide)
        ht hd hb one_ne_zero hd0 hb2,
     colOf .x .d .y .dx (by decide) (by decide) (by decide)
        hx hd hy hx2 hd0 hy2,
     colOf .j .x .z .jx (by decide) (by decide) (by decide)
        hj hx hz hj2 hx2 (neg_ne_zero.mpr hz1),
     colOf .b .y .z .bz (by decide) (by decide) (by decide)
        hb hy hz hb2 hy2 (neg_ne_zero.mpr hz1)⟩).2.2.2⟩

theorem field_iff_square_root {K : Type} [Field K] [CharZero K] :
    (∃ w : Point ⊕ Line → VecOver K, IsEmbedding graph w) ↔ ∃ x : K, x ^ 2 = 2 := by
  exact ⟨fun ⟨_, hw⟩ => root_of_embedding hw, fun ⟨_, hx⟩ => by
    obtain ⟨w, hw, _⟩ := embeds_faithfully_of_root hx
    exact ⟨w, hw⟩⟩

theorem faithful_field_iff_square_root {K : Type} [Field K] [CharZero K] :
    (∃ w : Point ⊕ Line → VecOver K, IsEmbedding graph w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ graph.Adj a b)) ↔ ∃ x : K, x ^ 2 = 2 :=
  ⟨fun ⟨_, hw, _⟩ => root_of_embedding hw, fun ⟨_, hx⟩ => embeds_faithfully_of_root hx⟩

theorem embeds_over_real : ∃ w : Point ⊕ Line → Vec, IsEmbedding graph w :=
  field_iff_square_root.mpr ⟨Real.sqrt 2, Real.sq_sqrt (by norm_num)⟩

theorem no_embedding_over_rational :
    ¬ ∃ w : Point ⊕ Line → VecOver ℚ, IsEmbedding graph w :=
  fun h => no_rational_square_root_two (field_iff_square_root.mp h)

/-- This real embedding with no integer embedding refutes the cubic-grid conjecture. -/
theorem cubic_grid_counterexample :
    (∃ w : Point ⊕ Line → Vec, IsEmbedding graph w) ∧
      ¬ ∃ w : Point ⊕ Line → VecOver ℤ, IsEmbedding graph w := by
  refine ⟨embeds_over_real, ?_⟩
  rintro ⟨w, hw⟩
  let f : ℤ →+* ℚ := Int.castRingHom ℚ
  have hf : Function.Injective f := Int.cast_injective
  apply no_embedding_over_rational
  refine ⟨fun a => f ∘ w a, fun a => vector_map_nonzero hf (hw.nonzero a), ?_, ?_⟩
  · intro a b hab
    rw [cross_map]
    exact vector_map_nonzero hf (hw.distinct a b hab)
  · intro a b hab
    rw [dot_map, hw.orthogonal a b hab, map_zero]

end QuadraticGraph
end OrthogonalRealizationSpaces
