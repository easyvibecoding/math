import OrthogonalEmbeddability

namespace OrthogonalChain

open Matrix OrthogonalEmbeddability
open scoped Matrix

inductive Point
  | o | e | n | i | j | d | x | v | y | z | b
  deriving DecidableEq, Fintype, Repr

inductive Line
  | oe | on | en | inLine | ij | xd | jx | ve | yz
  deriving DecidableEq, Fintype, Repr

def pointsOn : Line → List Point
  | .oe => [.o, .e, .i, .x, .b]
  | .on => [.o, .n, .j, .v]
  | .en => [.e, .n, .d, .z]
  | .inLine => [.i, .n, .y]
  | .ij => [.i, .j, .d]
  | .xd => [.x, .d, .v]
  | .jx => [.j, .x, .z]
  | .ve => [.v, .e, .y]
  | .yz => [.y, .z, .b]

def incident (p : Point) (l : Line) : Prop := p ∈ pointsOn l

instance (p : Point) (l : Line) : Decidable (incident p l) :=
  inferInstanceAs (Decidable (p ∈ pointsOn l))

inductive Pin
  | zero | infinity | one | value
  deriving DecidableEq, Fintype

def Pin.source : Pin → Point
  | .zero => .o
  | .infinity => .e
  | .one => .i
  | .value => .x

def Pin.target : Pin → Point
  | .zero => .o
  | .infinity => .e
  | .one => .i
  | .value => .b

abbrev P := (ℕ × Point) ⊕ ℕ
abbrev L := (ℕ × Line) ⊕ (ℕ × Pin)
abbrev Vertex := P ⊕ L

/-- An infinite chain of arithmetic blocks. The four bridge lines run from
the four pins of block j to their matching pins of block j+1. -/
def chainIncidence : P → L → Prop
  | .inl (j, p), .inl (k, l) => j = k ∧ incident p l
  | .inl (j, p), .inr (k, a) => (j = k ∧ p = a.source) ∨ (j = k + 1 ∧ p = a.target)
  | .inr _, .inl _ => False
  | .inr j, .inr (k, _) => j = k

def chainGraph : SimpleGraph Vertex := incidenceGraph chainIncidence

def point {K : Type*} [Ring K] (s : K) : Point → VecOver K
  | .o => ![0, 0, 1]
  | .e => ![1, 0, 0]
  | .n => ![0, 1, 0]
  | .i => ![1, 0, 1]
  | .j => ![0, 1, 1]
  | .d => ![1, -1, 0]
  | .x => ![s, 0, 1]
  | .v => ![0, s, 1]
  | .y => ![1, s, 1]
  | .z => ![s, -1, 0]
  | .b => ![1 + s ^ 2, 0, 1]

def normal {K : Type*} [Ring K] (s : K) : Line → VecOver K
  | .oe => ![0, 1, 0]
  | .on => ![1, 0, 0]
  | .en => ![0, 0, 1]
  | .inLine => ![1, 0, -1]
  | .ij => ![1, 1, -1]
  | .xd => ![1, 1, -s]
  | .jx => ![1, s, -s]
  | .ve => ![0, 1, -s]
  | .yz => ![1, s, -(1 + s ^ 2)]

@[local simp] private theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

private theorem vec_eq_zero_iff {K : Type*} [Zero K] (x : VecOver K) :
    x = 0 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · intro h
    simp [h]
  · rintro ⟨h0, h1, h2⟩
    funext i
    fin_cases i <;> assumption

set_option maxHeartbeats 1800000 in
/-- The block is an exact point-line system above the threshold 2. -/
theorem tile_realization {s : ℝ} (hs : 2 ≤ s) :
    IsIncidenceRealization incident (point s) (normal s) := by
  have growth : s + s < s ^ 2 + 1 := by nlinarith [sq_nonneg (s - 1)]
  have ss : s * s = s ^ 2 := by ring
  constructor
  · intro p
    cases p <;> simp [vec_eq_zero_iff, point]
  · intro l
    cases l <;> simp [vec_eq_zero_iff, normal]
  · intro p q ne
    cases p <;> cases q <;>
      simp_all [vec_eq_zero_iff, point, cross_apply, cons_val, ss] <;>
      nlinarith [sq_nonneg s]
  · intro l m ne h
    cases l <;> cases m <;>
      simp_all [vec_eq_zero_iff, normal, cross_apply, cons_val, ss] <;>
      nlinarith [sq_nonneg s, sq_nonneg (s - 1)]
  · intro p l
    cases p <;> cases l <;>
      simp [point, normal, incident, pointsOn, dotProduct, Fin.sum_univ_three, ss] <;>
      nlinarith [sq_nonneg s, sq_nonneg (s - 1)]

/-- A real chain satisfying the enforced recurrence cannot be infinite. -/
theorem no_real_recurrence (x : ℕ → ℝ) (h : ∀ j, x j = 1 + (x (j + 1)) ^ 2) : False := by
  have gap (j : ℕ) : x (j + 1) + 3 / 4 ≤ x j := by
    rw [h j]
    nlinarith [sq_nonneg (x (j + 1) - 1 / 2)]
  have lower (j : ℕ) : (1 : ℝ) ≤ x j := by rw [h j]; nlinarith [sq_nonneg (x (j + 1))]
  have bound (j : ℕ) : x j + 3 / 4 * j ≤ x 0 := by
    induction j with
    | zero => simp
    | succ j =>
      push_cast
      linarith [gap j]
  obtain ⟨j, hj⟩ := exists_nat_gt ((4 / 3 : ℝ) * x 0)
  linarith [bound j, lower j]

/-- Determinant of the three row vectors in cyclic order. -/
private def triple (u v w : Vec) : ℝ := (u ×₃ v) ⬝ᵥ w

private theorem triple_vecMul (u v w : Vec) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    triple (u ᵥ* A) (v ᵥ* A) (w ᵥ* A) = triple u v w * A.det := by
  simp only [triple, dotProduct_comm (crossProduct _ _), triple_product_eq_det]
  change (Matrix.of ![w ᵥ* A, u ᵥ* A, v ᵥ* A]).det =
    (Matrix.of ![w, u, v]).det * A.det
  rw [← det_mul]
  congr 1
  ext i j
  fin_cases i <;> rfl

private theorem triple_scale (u v w : Vec) (a b c : ℝ) :
    triple (a • u) (b • v) (c • w) = a * b * c * triple u v w := by
  simp [triple, LinearMap.map_smul, LinearMap.smul_apply, smul_dotProduct, dotProduct_smul]
  ring

private theorem from_incidence {u v w n : Vec} (hn : n ≠ 0)
    (hu : u ⬝ᵥ n = 0) (hv : v ⬝ᵥ n = 0) (hw : w ⬝ᵥ n = 0) :
    triple u v w = 0 :=
  collinear_of_incident hn hu hv hw

private theorem frame_scale {u : Vec} (h0 : u 0 = 0) (h1 : u 1 = 0) :
    u = u 2 • ![0, 0, 1] := by
  funext i
  fin_cases i <;> simp [Pi.smul_apply, h0, h1]

private theorem affine_scale {u : Vec} (h : u 2 ≠ 0) :
    u = u 2 • ![u 0 / u 2, u 1 / u 2, 1] := by
  funext i
  fin_cases i <;> simp [Pi.smul_apply, mul_div_cancel₀, smul_eq_mul, h]

private abbrev Scaled (u v : Vec) : Prop := ∃ s : ℝ, s ≠ 0 ∧ u = s • v

set_option maxHeartbeats 750000 in
/-- Every direction-injective placement of a block has a calibrated affine
chart in which the source and output have coordinates s and 1+s^2. -/
theorem chart_of_tile {w : Point ⊕ Line → Vec} (h : IsEmbedding (incidenceGraph incident) w) :
    ∃ (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), A.det ≠ 0 ∧
      (∀ a, Scaled (w (.inl a) ᵥ* A) (point s a)) := by
  let p (a : Point) := w (.inl a)
  let n (l : Line) := w (.inr l)
  have edge (a : Point) (l : Line) (ha : incident a l) : p a ⬝ᵥ n l = 0 :=
    h.orthogonal (.inl a) (.inr l) ha
  have off (a other : Point) (l m : Line) (hab : a ≠ other) (hlm : l ≠ m)
      (bl : incident other l) (am : incident a m) (bm : incident other m) : p a ⬝ᵥ n l ≠ 0 := by
    intro al
    exact h.distinct (.inr l) (.inr m) (by simpa using hlm)
      (common_normals_parallel (h.distinct (.inl a) (.inl other) (by simpa using hab))
        al (edge a m am) (edge other l bl) (edge other m bm))
  have neE := off .e .o .on .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have neN := off .n .o .oe .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have neO := off .o .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have neI₀ := off .i .o .on .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have neI₂ := off .i .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have neJ₁ := off .j .o .oe .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have neJ₂ := off .j .n .en .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have neD := off .d .n .on .en (by decide) (by decide) (by decide) (by decide) (by decide)
  have neX := off .x .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  have neV := off .v .n .en .on (by decide) (by decide) (by decide) (by decide) (by decide)
  have neY := off .y .n .en .inLine (by decide) (by decide) (by decide) (by decide) (by decide)
  have neZ := off .z .e .oe .en (by decide) (by decide) (by decide) (by decide) (by decide)
  have neB := off .b .e .en .oe (by decide) (by decide) (by decide) (by decide) (by decide)
  let ai := (p .i ⬝ᵥ n .en) / (p .i ⬝ᵥ n .on)
  let aj := (p .j ⬝ᵥ n .en) / (p .j ⬝ᵥ n .oe)
  have ai_ne : ai ≠ 0 := div_ne_zero neI₂ neI₀
  have aj_ne : aj ≠ 0 := div_ne_zero neJ₂ neJ₁
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    fun k i => ![ai * n .on k, aj * n .oe k, n .en k] i
  let c (a : Point) := p a ᵥ* A
  have c0 (a : Point) : c a 0 = ai * (p a ⬝ᵥ n .on) := by
    change (∑ k : Fin 3, p a k * (ai * n .on k)) = _
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have c1 (a : Point) : c a 1 = aj * (p a ⬝ᵥ n .oe) := by
    change (∑ k : Fin 3, p a k * (aj * n .oe k)) = _
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have c2 (a : Point) : c a 2 = p a ⬝ᵥ n .en := rfl
  have on (a : Point) (ha : incident a .on) : c a 0 = 0 := by rw [c0, edge a .on ha, mul_zero]
  have oe (a : Point) (ha : incident a .oe) : c a 1 = 0 := by rw [c1, edge a .oe ha, mul_zero]
  have en (a : Point) (ha : incident a .en) : c a 2 = 0 := edge a .en ha
  have e0 : c .e 0 ≠ 0 := (c0 .e).symm ▸ mul_ne_zero ai_ne neE
  have n1 : c .n 1 ≠ 0 := (c1 .n).symm ▸ mul_ne_zero aj_ne neN
  have o2 : c .o 2 ≠ 0 := neO
  have i2 : c .i 2 ≠ 0 := neI₂
  have j2 : c .j 2 ≠ 0 := neJ₂
  have d0 : c .d 0 ≠ 0 := (c0 .d).symm ▸ mul_ne_zero ai_ne neD
  have z1 : c .z 1 ≠ 0 := (c1 .z).symm ▸ mul_ne_zero aj_ne neZ
  have co : c .o = c .o 2 • ![0, 0, 1] := frame_scale (on .o (by decide)) (oe .o (by decide))
  have ce : c .e = c .e 0 • ![1, 0, 0] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, oe .e (by decide), en .e (by decide)]
  have cn : c .n = c .n 1 • ![0, 1, 0] := by
    funext j
    fin_cases j <;> simp [Pi.smul_apply, on .n (by decide), en .n (by decide)]
  have ci : c .i = c .i 2 • ![1, 0, 1] := by
    have h0 : c .i 0 = c .i 2 := by rw [c0, c2]; exact div_mul_cancel₀ _ neI₀
    funext j
    fin_cases j <;> simp [Pi.smul_apply, h0, oe .i (by decide)]
  have cj : c .j = c .j 2 • ![0, 1, 1] := by
    have h1 : c .j 1 = c .j 2 := by rw [c1, c2]; exact div_mul_cancel₀ _ neJ₁
    funext j
    fin_cases j <;> simp [Pi.smul_apply, h1, on .j (by decide)]
  have product_ne : triple (c .e) (c .n) (c .o) ≠ 0 := by
    rw [ce, cn, co, triple_scale]
    have unit : triple (![1, 0, 0]) (![0, 1, 0]) (![0, 0, 1]) = 1 := by
      norm_num [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
    rw [unit, mul_one]
    exact mul_ne_zero (mul_ne_zero e0 n1) o2
  have det_ne : A.det ≠ 0 := by
    intro he
    apply product_ne
    change triple (p .e ᵥ* A) (p .n ᵥ* A) (p .o ᵥ* A) = 0
    rw [triple_vecMul, he, mul_zero]
  have col (a other q : Point) (l : Line) (ha : incident a l) (hb : incident other l)
      (hq : incident q l)
      {u v t : Vec} {α β γ : ℝ}
      (au : c a = α • u) (bv : c other = β • v) (qt : c q = γ • t)
      (hne₁ : α ≠ 0) (hne₂ : β ≠ 0) (hne₃ : γ ≠ 0) : triple u v t = 0 := by
    have collinear : triple (c a) (c other) (c q) = 0 := by
      change triple (p a ᵥ* A) (p other ᵥ* A) (p q ᵥ* A) = 0
      rw [triple_vecMul, from_incidence (h.nonzero (.inr l)) (edge a l ha) (edge other l hb)
        (edge q l hq), zero_mul]
    rw [au, bv, qt] at collinear
    exact collinear_of_scaled hne₁ hne₂ hne₃ collinear
  have raw (a : Point) : c a = (1 : ℝ) • c a := by simp
  have cd : c .d = c .d 0 • ![1, -1, 0] := by
    have col := col .i .j .d .ij (by decide) (by decide) (by decide)
      ci cj (raw _) i2 j2 one_ne_zero
    have equation : c .d 1 = -c .d 0 := by
      simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, en .d (by decide)] at col
      linear_combination -col
    funext i
    fin_cases i <;> simp [Pi.smul_apply, equation, en .d (by decide)]
  let s := c .x 0 / c .x 2
  have cx : c .x = c .x 2 • ![s, 0, 1] := by
    simpa [s, oe .x (by decide)] using affine_scale (u := c .x) neX
  have cv : c .v = c .v 2 • ![0, s, 1] := by
    have h0 := on .v (by decide)
    have hv := col .x .d .v .xd (by decide) (by decide) (by decide)
      cx cd (raw _) neX d0 one_ne_zero
    have equation : c .v 1 = s * c .v 2 := by
      simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, h0] at hv
      linear_combination hv
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, h0, equation, mul_comm]
  have cy : c .y = c .y 2 • ![1, s, 1] := by
    have hv := col .v .e .y .ve (by decide) (by decide) (by decide)
      cv ce (raw _) neV e0 one_ne_zero
    have hi := col .i .n .y .inLine (by decide) (by decide) (by decide)
      ci cn (raw _) i2 n1 one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at hv hi
    have left : c .y 0 = c .y 2 := by linear_combination -hi
    have right : c .y 1 = s * c .y 2 := by linear_combination hv
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, left, right, mul_comm]
  have cz : c .z = (-c .z 1) • ![s, -1, 0] := by
    have hz := col .j .x .z .jx (by decide) (by decide) (by decide)
      cj cx (raw _) j2 neX one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, en .z (by decide)] at hz
    have equation : c .z 0 = (-c .z 1) * s := by linear_combination hz
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, equation, en .z (by decide)]
  have cb : c .b = c .b 2 • ![1 + s ^ 2, 0, 1] := by
    have hb := col .y .z .b .yz (by decide) (by decide) (by decide)
      cy cz (raw _) neY (neg_ne_zero.mpr z1) one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, oe .b (by decide)] at hb
    have equation : c .b 0 = c .b 2 * (1 + s ^ 2) := by linear_combination hb
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, equation, oe .b (by decide)]
  refine ⟨s, A, det_ne, ?_⟩
  intro a
  change Scaled (c a) (point s a)
  cases a
  · exact ⟨_, o2, co⟩
  · exact ⟨_, e0, ce⟩
  · exact ⟨_, n1, cn⟩
  · exact ⟨_, i2, ci⟩
  · exact ⟨_, j2, cj⟩
  · exact ⟨_, d0, cd⟩
  · exact ⟨_, neX, cx⟩
  · exact ⟨_, neV, cv⟩
  · exact ⟨_, neY, cy⟩
  · exact ⟨_, neg_ne_zero.mpr z1, cz⟩
  · exact ⟨_, neB, cb⟩

private noncomputable def crossRatio (p : Pin → Vec) (c : Vec) : ℝ :=
  triple (p .value) (p .zero) c * triple (p .one) (p .infinity) c /
    (triple (p .value) (p .infinity) c * triple (p .one) (p .zero) c)

private theorem ratio_of_determinant_scales {p q : Pin → Vec} {c d : Vec}
    (f : Pin → ℝ) (g : ℝ) (hn : ∀ a, f a ≠ 0) (hg : g ≠ 0)
    (h : ∀ a b, triple (p a) (p b) c = (f a * f b * g) * triple (q a) (q b) d) :
    crossRatio p c = crossRatio q d := by
  let k := f .value * f .zero * f .one * f .infinity * g ^ 2
  have hk : k ≠ 0 := by
    dsimp [k]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)) (hn _))
      (pow_ne_zero _ hg)
  unfold crossRatio
  simp only [h]
  have numerator :
      f .value * f .zero * g * triple (q .value) (q .zero) d *
          (f .one * f .infinity * g * triple (q .one) (q .infinity) d) =
        k * (triple (q .value) (q .zero) d * triple (q .one) (q .infinity) d) := by
    dsimp [k]
    ring
  have denominator :
      f .value * f .infinity * g * triple (q .value) (q .infinity) d *
          (f .one * f .zero * g * triple (q .one) (q .zero) d) =
        k * (triple (q .value) (q .infinity) d * triple (q .one) (q .zero) d) := by
    dsimp [k]
    ring
  rw [numerator, denominator, mul_div_mul_left _ _ hk]

private def mark (s : ℝ) (a : Pin) : Vec := point s a.source

private theorem target_mark (s : ℝ) (a : Pin) : point s a.target = mark (1 + s ^ 2) a := by
  cases a <;> rfl

private theorem ratio_in_chart (s : ℝ) {p : Pin → Vec} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {c : Vec} (hd : A.det ≠ 0) (h : ∀ a, Scaled (p a ᵥ* A) (mark s a))
    (hc : triple (p .infinity) (p .zero) c ≠ 0) : crossRatio p c = s := by
  choose f hn hf using h
  let q (a : Pin) := p a ᵥ* A
  let d := c ᵥ* A
  have transform : crossRatio q d = crossRatio p c := by
    apply ratio_of_determinant_scales (fun _ => 1) A.det (fun _ => one_ne_zero) hd
    intro a b
    simpa [q, d, mul_comm] using triple_vecMul (p a) (p b) c A
  have triples (a b : Pin) : triple (q a) (q b) d =
      f a * f b * triple (mark s a) (mark s b) d := by
    have h := triple_scale (mark s a) (mark s b) d (f a) (f b) 1
    rw [one_smul, mul_one] at h
    simpa only [q, hf] using h
  have scaled : crossRatio q d = crossRatio (mark s) d := by
    apply ratio_of_determinant_scales f 1 hn one_ne_zero
    intro a b
    simpa only [mul_one] using triples a b
  have h1 : d 1 ≠ 0 := by
    intro zero
    have htr : triple (q .infinity) (q .zero) d ≠ 0 := by
      change triple (p .infinity ᵥ* A) (p .zero ᵥ* A) (c ᵥ* A) ≠ 0
      rw [triple_vecMul]
      exact mul_ne_zero hc hd
    have hzero : triple (mark s .infinity) (mark s .zero) d = 0 := by
      simp [mark, Pin.source, point, triple, cross_apply, dotProduct,
        Fin.sum_univ_three, cons_val, zero]
    exact htr (by rw [triples, hzero, mul_zero])
  rw [← transform, scaled]
  simp [crossRatio, mark, Pin.source, point, triple, cross_apply, dotProduct,
    Fin.sum_univ_three, cons_val]
  field_simp [h1]
  ring

private theorem triple_off {u v n c : Vec} (huv : u ×₃ v ≠ 0)
    (hu : u ⬝ᵥ n = 0) (hv : v ⬝ᵥ n = 0) (hc : c ⬝ᵥ n ≠ 0) :
    triple u v c ≠ 0 := by
  obtain ⟨a, ha⟩ := (cross_zero_iff_multiple huv).mp
    (common_normals_parallel huv (dot_self_cross u v) hu (dot_cross_self u v) hv)
  intro hzero
  apply hc
  rw [ha, dotProduct_smul, dotProduct_comm c, show (u ×₃ v) ⬝ᵥ c = 0 from hzero, smul_zero]

private theorem central_triple (u v c : Vec) (a b : ℝ) :
    triple (u - a • c) (v - b • c) c = triple u v c := by
  simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem bridge_preserves_ratio {p q : Pin → Vec} {c ns nt : Vec} {l : Pin → Vec}
    (hc : c ⬝ᵥ ns ≠ 0) (ht : c ⬝ᵥ nt ≠ 0)
    (nsep : ∀ a, nt ×₃ l a ≠ 0)
    (pne : ∀ a, p a ≠ 0) (qne : ∀ a, q a ≠ 0)
    (hp : ∀ a, p a ⬝ᵥ ns = 0) (hq : ∀ a, q a ⬝ᵥ nt = 0)
    (hpl : ∀ a, p a ⬝ᵥ l a = 0) (hql : ∀ a, q a ⬝ᵥ l a = 0)
    (hcl : ∀ a, c ⬝ᵥ l a = 0) :
    crossRatio p c = crossRatio q c := by
  let move (a : Pin) := p a - ((p a ⬝ᵥ nt) / (c ⬝ᵥ nt)) • c
  have into (a : Pin) : move a ⬝ᵥ nt = 0 := by
    simp [move, sub_dotProduct, smul_dotProduct, div_mul_cancel₀ _ ht]
  have line (a : Pin) : move a ⬝ᵥ l a = 0 := by
    simp [move, sub_dotProduct, smul_dotProduct, hpl, hcl]
  have mne (a : Pin) : move a ≠ 0 := by
    intro hz
    have h := congrArg (fun v : Vec => v ⬝ᵥ ns) hz
    have hz' : (p a ⬝ᵥ nt) / (c ⬝ᵥ nt) = 0 := by
      simpa [move, sub_dotProduct, smul_dotProduct, hc, hp] using h
    exact pne a (by simpa [move, hz'] using hz)
  have related (a : Pin) : Scaled (q a) (move a) := by
    have parallel : move a ×₃ q a = 0 := common_normals_parallel (nsep a)
      (by rw [dotProduct_comm]; exact into a) (by rw [dotProduct_comm]; exact hq a)
      (by rw [dotProduct_comm]; exact line a) (by rw [dotProduct_comm]; exact hql a)
    obtain ⟨k, hk⟩ := (cross_zero_iff_multiple (mne a)).mp parallel
    exact ⟨k, fun eq => qne a (by simp [hk, eq]), hk⟩
  choose f hf fs using related
  symm
  apply ratio_of_determinant_scales f 1 hf one_ne_zero
  intro a b
  have he := triple_scale (move a) (move b) c (f a) (f b) 1
  rw [one_smul, mul_one] at he
  rw [fs a, fs b, he, mul_one]
  congr 1
  exact central_triple _ _ _ _ _

def tileVertex (j : ℕ) : Point ⊕ Line → Vertex
  | .inl a => .inl (.inl (j, a))
  | .inr l => .inr (.inl (j, l))

private theorem tileVertex_injective (j : ℕ) : Function.Injective (tileVertex j) := by
  intro a b h
  cases a <;> cases b <;> simp_all [tileVertex]

private theorem block_embedding {w : Vertex → Vec} (h : IsEmbedding chainGraph w)
    (j : ℕ) : IsEmbedding (incidenceGraph incident) (w ∘ tileVertex j) where
  nonzero := fun a => h.nonzero (tileVertex j a)
  distinct := fun a b hab => h.distinct _ _ (fun e => hab (tileVertex_injective j e))
  orthogonal := by
    intro a b hab
    apply h.orthogonal
    cases a <;> cases b <;> simp_all [chainGraph, incidenceGraph, chainIncidence, tileVertex]

set_option maxHeartbeats 750000 in
/-- The repeated degree-five incidence chain has no real direction-injective
orthogonal placement. Each bridge preserves the scalar encoded by its four pins. -/
theorem chain_not_embeddable : ¬ ∃ w : Vertex → Vec, IsEmbedding chainGraph w := by
  rintro ⟨w, h⟩
  have charts (j : ℕ) := chart_of_tile (block_embedding h j)
  choose s A hd hs using charts
  apply no_real_recurrence s
  intro j
  let p (a : Pin) := w (tileVertex j (.inl a.source))
  let q (a : Pin) := w (tileVertex (j + 1) (.inl a.target))
  let c := w (.inl (.inr j))
  let l (a : Pin) := w (.inr (.inr (j, a)))
  let ns := w (tileVertex j (.inr .oe))
  let nt := w (tileVertex (j + 1) (.inr .oe))
  have ep (a : Pin) : p a ⬝ᵥ ns = 0 := by
    apply h.orthogonal
    change j = j ∧ incident a.source .oe
    exact ⟨rfl, by cases a <;> decide⟩
  have eq (a : Pin) : q a ⬝ᵥ nt = 0 := by
    apply h.orthogonal
    change j + 1 = j + 1 ∧ incident a.target .oe
    exact ⟨rfl, by cases a <;> decide⟩
  have hp (a : Pin) : p a ⬝ᵥ l a = 0 := h.orthogonal _ _ (Or.inl ⟨rfl, rfl⟩)
  have hq (a : Pin) : q a ⬝ᵥ l a = 0 := h.orthogonal _ _ (Or.inr ⟨rfl, rfl⟩)
  have hcl (a : Pin) : c ⬝ᵥ l a = 0 := h.orthogonal _ _ rfl
  have nsOff : c ⬝ᵥ ns ≠ 0 := by
    intro hz
    exact h.distinct (tileVertex j (.inr .oe)) (.inr (.inr (j, .zero))) (by simp [tileVertex])
      (common_normals_parallel
        (h.distinct (.inl (.inr j)) (tileVertex j (.inl .o)) (by simp [tileVertex]))
        hz (hcl .zero) (ep .zero) (hp .zero))
  have ntOff : c ⬝ᵥ nt ≠ 0 := by
    intro hz
    exact h.distinct (tileVertex (j + 1) (.inr .oe)) (.inr (.inr (j, .zero))) (by simp [tileVertex])
      (common_normals_parallel
        (h.distinct (.inl (.inr j)) (tileVertex (j + 1) (.inl .o)) (by simp [tileVertex]))
        hz (hcl .zero) (eq .zero) (hq .zero))
  have bridge : crossRatio p c = crossRatio q c :=
    bridge_preserves_ratio nsOff ntOff
      (fun a => h.distinct (tileVertex (j + 1) (.inr .oe)) (.inr (.inr (j, a))) (by simp [tileVertex]))
      (fun a => h.nonzero (tileVertex j (.inl a.source)))
      (fun a => h.nonzero (tileVertex (j + 1) (.inl a.target))) ep eq hp hq hcl
  have pd : triple (p .infinity) (p .zero) c ≠ 0 :=
    triple_off (h.distinct (tileVertex j (.inl .e)) (tileVertex j (.inl .o))
      (by simp [tileVertex])) (ep .infinity) (ep .zero) nsOff
  have qd : triple (q .infinity) (q .zero) c ≠ 0 :=
    triple_off (h.distinct (tileVertex (j + 1) (.inl .e)) (tileVertex (j + 1) (.inl .o))
      (by simp [tileVertex])) (eq .infinity) (eq .zero) ntOff
  have xv : crossRatio p c = s j := ratio_in_chart _ (hd j) (fun a => hs j a.source) pd
  have yv : crossRatio q c = 1 + (s (j + 1)) ^ 2 := by
    apply ratio_in_chart _ (hd (j + 1)) ?_ qd
    intro a
    rw [← target_mark (s (j + 1))]
    exact hs (j + 1) a.target
  exact xv.symm.trans (bridge.trans yv)

private def allLines : List Line := [.oe, .on, .en, .inLine, .ij, .xd, .jx, .ve, .yz]

@[local simp] private theorem mem_allLines (l : Line) : l ∈ allLines := by cases l <;> decide

private def pointStar (a : Point) : List Line :=
  allLines.filter (fun l => decide (incident a l))

private def pins : List Pin := [.zero, .infinity, .one, .value]

@[local simp] private theorem mem_pins (p : Pin) : p ∈ pins := by cases p <;> decide

private def sourcePins (a : Point) : List Pin :=
  pins.filter (fun p => decide (p.source = a))

private def targetPins (a : Point) : List Pin :=
  pins.filter (fun p => decide (p.target = a))

private def pointNeighbors : P → List L
  | .inl (j, a) =>
      (pointStar a).map (fun l => .inl (j, l)) ++
      (sourcePins a).map (fun p => .inr (j, p)) ++
      (targetPins a).map (fun p => .inr (j - 1, p))
  | .inr j => pins.map (fun a => .inr (j, a))

private def lineNeighbors : L → List P
  | .inl (j, l) => (pointsOn l).map (fun p => .inl (j, p))
  | .inr (j, a) => [.inl (j, a.source), .inl (j + 1, a.target), .inr j]

private theorem mem_pointNeighbors {p : P} {l : L} (h : chainIncidence p l) :
    l ∈ pointNeighbors p := by
  rcases p with ⟨j, p⟩ | j <;> rcases l with ⟨k, l⟩ | ⟨k, a⟩
  · obtain ⟨rfl, hi⟩ := h
    simp [pointNeighbors, pointStar, hi]
  · rcases h with ⟨rfl, rfl⟩ | ⟨hj, rfl⟩
    · simp [pointNeighbors, sourcePins]
    · subst j
      simp [pointNeighbors, targetPins]
  · exact h.elim
  · have same : j = k := h
    subst j
    simp [pointNeighbors]

private theorem mem_lineNeighbors {p : P} {l : L} (h : chainIncidence p l) :
    p ∈ lineNeighbors l := by
  rcases p with ⟨j, p⟩ | j <;> rcases l with ⟨k, l⟩ | ⟨k, a⟩
  · obtain ⟨rfl, hi⟩ := h
    simp [lineNeighbors, incident] at hi ⊢
    exact hi
  · rcases h with ⟨rfl, rfl⟩ | ⟨hj, rfl⟩
    · simp [lineNeighbors]
    · subst j
      simp [lineNeighbors]
  · exact h.elim
  · have same : j = k := h
    subst j
    simp [lineNeighbors]

/-- Every vertex of the infinite graph has at most five neighbors. -/
theorem chain_degree_at_most_five (w : Vertex) :
    ∃ cover : List Vertex, cover.length ≤ 5 ∧ ∀ v, chainGraph.Adj w v → v ∈ cover := by
  cases w with
  | inl p =>
    refine ⟨(pointNeighbors p).map Sum.inr, ?_, ?_⟩
    · rw [List.length_map]
      rcases p with ⟨j, a⟩ | j
      · simp only [pointNeighbors, List.length_append, List.length_map]
        cases a <;> decide
      · simp only [pointNeighbors, List.length_map]
        decide
    · rintro (q | l) h
      · exact h.elim
      · exact List.mem_map.mpr ⟨l, mem_pointNeighbors h, rfl⟩
  | inr l =>
    refine ⟨(lineNeighbors l).map Sum.inl, ?_, ?_⟩
    · rw [List.length_map]
      rcases l with ⟨j, a⟩ | ⟨j, a⟩
      · simp only [lineNeighbors, List.length_map]
        cases a <;> decide
      · change 3 ≤ 5
        decide
    · rintro (p | m) h
      · exact List.mem_map.mpr ⟨p, mem_lineNeighbors h, rfl⟩
      · exact h.elim

/-- Every finite prefix of the scalar recurrence has rational solutions
with all entries at least two. -/
theorem finite_rational_recurrence (n : ℕ) :
    ∃ x : ℕ → ℚ, (∀ j, 2 ≤ x j) ∧ ∀ j < n, x j = 1 + (x (j + 1)) ^ 2 := by
  let u : ℕ → ℚ := fun j => Nat.rec 2 (fun _ a => 1 + a ^ 2) j
  have lower (j : ℕ) : 2 ≤ u j := by
    induction j with
    | zero => norm_num [u]
    | succ j ih =>
      change 2 ≤ 1 + (u j) ^ 2
      nlinarith [sq_nonneg (u j - 2)]
  refine ⟨fun j => u (n - j), fun j => lower (n - j), fun j hj => ?_⟩
  have eq : n - j = (n - (j + 1)) + 1 := by omega
  change u (n - j) = 1 + (u (n - (j + 1))) ^ 2
  rw [eq]

/-- A finite recurrence forces a doubly exponential value at its first port. -/
theorem finite_output_growth (n : ℕ) (hn : 2 ≤ n) (x : ℕ → ℝ)
    (h : ∀ j < n, x j = 1 + (x (j + 1)) ^ 2) : (2 : ℝ) ^ (2 ^ (n - 2) : ℕ) ≤ x 0 := by
  have base : (2 : ℝ) ≤ x (n - 2) := by
    have next : (1 : ℝ) ≤ x (n - 1) := by
      rw [h (n - 1) (by omega)]
      nlinarith [sq_nonneg (x (n - 1 + 1))]
    have step := h (n - 2) (by omega)
    rw [show n - 2 + 1 = n - 1 by omega] at step
    nlinarith [sq_nonneg (x (n - 1) - 1)]
  have grow (k : ℕ) (hk : k ≤ n - 2) : (2 : ℝ) ^ (2 ^ k : ℕ) ≤ x (n - 2 - k) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have prev := ih (by omega)
      let j := n - 2 - (k + 1)
      have index : j + 1 = n - 2 - k := by dsimp [j]; omega
      have step := h j (by dsimp [j]; omega)
      have monotone : ((2 : ℝ) ^ (2 ^ k : ℕ)) ^ 2 ≤ (x (j + 1)) ^ 2 := by
        rw [index]
        exact pow_le_pow_left₀ (by positivity) prev 2
      change (2 : ℝ) ^ (2 ^ (k + 1) : ℕ) ≤ x j
      rw [pow_succ 2 k, pow_mul]
      linarith
  simpa using grow (n - 2) le_rfl

end OrthogonalChain
