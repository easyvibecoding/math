import OrthogonalChain

namespace DegreeFourChain

open Matrix OrthogonalEmbeddability
open OrthogonalChain (Pin Scaled triple triple_vecMul triple_scale from_incidence affine_scale
  crossRatio mark ratio_in_chart triple_off bridge_preserves_ratio)
open scoped Matrix

inductive Point
  | e | n | k | m | x | j | l | b | d | t | y | z
  deriving DecidableEq, Fintype

inductive Line
  | src | dst | horizon | kl | je | tn | xd | tx | yz | mj
  deriving DecidableEq, Fintype

def pointsOn : Line → List Point
  | .src => [.e, .k, .m, .x]
  | .dst => [.n, .j, .l, .b]
  | .horizon => [.e, .n, .d, .z]
  | .kl => [.k, .l, .d, .t]
  | .je => [.j, .e, .t]
  | .tn => [.t, .n, .m, .y]
  | .xd => [.x, .d, .y]
  | .tx => [.t, .x, .z]
  | .yz => [.y, .z, .b]
  | .mj => [.m, .j, .d]

def incident (p : Point) (l : Line) : Prop := p ∈ pointsOn l

instance (p : Point) (l : Line) : Decidable (incident p l) :=
  inferInstanceAs (Decidable (p ∈ pointsOn l))

def sourcePin : Pin → Point
  | .zero => .m
  | .infinity => .e
  | .one => .k
  | .value => .x

def targetPin : Pin → Point
  | .zero => .l
  | .infinity => .n
  | .one => .j
  | .value => .b

abbrev P := (ℕ × Point) ⊕ ℕ
abbrev L := (ℕ × Line) ⊕ (ℕ × Pin)
abbrev Vertex := P ⊕ L

/-- The homogeneous incidence graph of the degree-four chain. -/
def chainIncidence : P → L → Prop
  | .inl (j, p), .inl (k, l) => j = k ∧ incident p l
  | .inl (j, p), .inr (k, a) => (j = k ∧ p = sourcePin a) ∨ (j = k + 1 ∧ p = targetPin a)
  | .inr _, .inl _ => False
  | .inr j, .inr (k, _) => j = k

def chainGraph : SimpleGraph Vertex := incidenceGraph chainIncidence

def point {K : Type*} [Field K] (s : K) : Point → VecOver K
  | .e => ![1, 0, 0]
  | .n => ![0, 1, 0]
  | .k => ![2, 0, 1]
  | .m => ![1, 0, 1]
  | .x => ![1 + s, 0, 1]
  | .j => ![0, 1, 1]
  | .l => ![0, 2, 1]
  | .b => ![0, s + 1 / s, 1]
  | .d => ![1, -1, 0]
  | .t => ![1, 1, 1]
  | .y => ![1, s, 1]
  | .z => ![s, -1, 0]

def normal {K : Type*} [Field K] (s : K) : Line → VecOver K
  | .src => ![0, 1, 0]
  | .dst => ![1, 0, 0]
  | .horizon => ![0, 0, 1]
  | .kl => ![1, 1, -2]
  | .je => ![0, 1, -1]
  | .tn => ![1, 0, -1]
  | .xd => ![1, 1, -(1 + s)]
  | .tx => ![1, s, -(1 + s)]
  | .yz => ![1, s, -(1 + s ^ 2)]
  | .mj => ![1, 1, -1]

@[local simp] private theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

private def rationalStep (s : ℚ) : ℚ := 2 - s - 1 / s

private theorem step_in_range {s : ℚ} (hs : s ≤ -2 ∨ 4 ≤ s) :
    rationalStep s ≤ -2 ∨ 4 ≤ rationalStep s := by
  rcases hs with h | h
  · right
    have inverse : 1 / s ≤ 0 := div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
    unfold rationalStep
    linarith
  · left
    have inverse : 0 ≤ 1 / s := div_nonneg zero_le_one (by linarith)
    unfold rationalStep
    linarith

/-- Every finite backward recurrence has rational values in the exact chart's range. -/
theorem finite_rational_recurrence (n : ℕ) :
    ∃ x : ℕ → ℚ, (∀ j, x j ≤ -2 ∨ 4 ≤ x j) ∧
      ∀ j < n, x j = 2 - x (j + 1) - 1 / x (j + 1) := by
  let u : ℕ → ℚ := fun j => Nat.rec (-2) (fun _ a => rationalStep a) j
  have range (j : ℕ) : u j ≤ -2 ∨ 4 ≤ u j := by
    induction j with
    | zero => exact Or.inl le_rfl
    | succ j ih => exact step_in_range ih
  refine ⟨fun j => u (n - j), fun j => range (n - j), fun j hj => ?_⟩
  change u (n - j) = rationalStep (u (n - (j + 1)))
  rw [show n - j = (n - (j + 1)) + 1 by omega]

set_option maxHeartbeats 2800000 in
private theorem chart_exact_incidence {s : ℚ} (hs : s ≤ -2 ∨ 4 ≤ s) (p : Point) (l : Line) :
    point s p ⬝ᵥ normal s l = 0 ↔ incident p l := by
  have sn : s ≠ 0 := by rcases hs with h | h <;> linarith
  have inverse_mul : s * (1 / s) = 1 := by field_simp
  have inverse_ne : 1 / s ≠ 1 := by
    intro h
    rw [h, mul_one] at inverse_mul
    rcases hs with h | h <;> linarith
  have finite_y : s * (s + 1 / s) = 1 + s ^ 2 := by linear_combination inverse_mul
  simp only [one_div] at inverse_mul inverse_ne finite_y
  cases p <;> cases l <;>
    simp [point, normal, incident, pointsOn, dotProduct, Fin.sum_univ_three, one_div, finite_y] <;>
    ring_nf
  all_goals
    rcases hs with h | h
    · have si : s⁻¹ < 0 := by
        rw [← one_div]
        exact div_neg_of_pos_of_neg zero_lt_one (by linarith)
      nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]
    · have si : 0 < s⁻¹ := by
        rw [← one_div]
        exact div_pos zero_lt_one (by linarith)
      nlinarith [sq_nonneg (s - 1), sq_nonneg (s + 1)]

/-- The rational chart realizes every specified incidence and excludes all extra ones. -/
theorem rational_tile_realization {s : ℚ} (hs : s ≤ -2 ∨ 4 ≤ s) :
    IsIncidenceRealization incident (point s) (normal s) := by
  have exacts := chart_exact_incidence hs
  have p0 (p : Point) : point s p ≠ 0 := by
    have witness : ∀ p, ∃ l, ¬ incident p l := by decide
    obtain ⟨l, hl⟩ := witness p
    intro h
    apply hl
    apply (exacts p l).mp
    simp [h]
  have l0 (l : Line) : normal s l ≠ 0 := by
    have witness : ∀ l, ∃ p, ¬ incident p l := by decide
    obtain ⟨p, hp⟩ := witness l
    intro h
    apply hp
    apply (exacts p l).mp
    simp [h]
  refine ⟨p0, l0, ?_, ?_, exacts⟩
  · intro p q ne para
    have witness : ∀ p q : Point, p ≠ q → ∃ l, incident p l ∧ ¬ incident q l := by decide
    obtain ⟨l, hp, hq⟩ := witness p q ne
    obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (p0 p)).mp para
    apply hq
    apply (exacts q l).mp
    rw [eq, smul_dotProduct, (exacts p l).mpr hp, smul_zero]
  · intro l m ne para
    have witness : ∀ l m : Line, l ≠ m → ∃ p, incident p l ∧ ¬ incident p m := by decide
    obtain ⟨p, hl, hm⟩ := witness l m ne
    obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (l0 l)).mp para
    apply hm
    apply (exacts p m).mp
    rw [eq, dotProduct_smul, (exacts p l).mpr hl, smul_zero]

noncomputable def recurrence (s : ℝ) : ℝ := 2 - s - 1 / s

/-- Any two consecutive steps increase the square of the magnitude by at least two. -/
theorem pair_growth {x y z : ℝ} (hz : z ≠ 0) (hy : y ≠ 0)
    (hyz : y = recurrence z) (hxy : x = recurrence y) : z ^ 2 + 2 ≤ x ^ 2 := by
  have udiv : z * (1 / z) = 1 := by field_simp
  have uv : y * z < 0 := by
    have prod : y * z = -(z - 1) ^ 2 := by
      rw [hyz, recurrence]
      linear_combination -udiv
    have nonzero : y * z ≠ 0 := mul_ne_zero hy hz
    rw [prod] at nonzero ⊢
    exact lt_of_le_of_ne (neg_nonpos.mpr (sq_nonneg _)) nonzero
  let d := 1 / z - 1 / y
  have hxd : x = z + d := by simp [d, hxy, hyz, recurrence]; ring
  have lower : 1 ≤ z * d := by
    have neg_div : z / y < 0 := by
      rw [mul_comm] at uv
      exact div_neg_iff.mpr (mul_neg_iff.mp uv)
    have eq : z * d = 1 - z / y := by
      rw [show d = 1 / z - 1 / y from rfl, mul_sub, udiv, mul_one_div]
    rw [eq]
    linarith
  rw [hxd]
  nlinarith [sq_nonneg d]

/-- A nonzero sign-flipping recurrence cannot extend indefinitely over the reals. -/
theorem no_real_recurrence (x : ℕ → ℝ) (hn : ∀ j, x j ≠ 0)
    (h : ∀ j, x j = recurrence (x (j + 1))) : False := by
  have bound (j : ℕ) : x (2 * j) ^ 2 + 2 * j ≤ x 0 ^ 2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have gap := pair_growth (hn (2 * j + 1 + 1)) (hn (2 * j + 1)) (h (2 * j + 1)) (h (2 * j))
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]
      push_cast
      linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (x 0 ^ 2)
  linarith [bound j, sq_nonneg (x (2 * j))]

set_option maxHeartbeats 850000 in
/-- Every direction-injective tile placement recovers the signed recurrence. -/
theorem chart_of_tile {w : Point ⊕ Line → Vec} (h : IsEmbedding (incidenceGraph incident) w) :
    ∃ (s : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ), s ≠ 0 ∧ A.det ≠ 0 ∧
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
  have neE := off .e .n .dst .horizon (by decide) (by decide) (by decide) (by decide) (by decide)
  have neN := off .n .e .src .horizon (by decide) (by decide) (by decide) (by decide) (by decide)
  have neM₀ := off .m .n .dst .tn (by decide) (by decide) (by decide) (by decide) (by decide)
  have neM₂ := off .m .e .horizon .src (by decide) (by decide) (by decide) (by decide) (by decide)
  have neJ₁ := off .j .e .src .je (by decide) (by decide) (by decide) (by decide) (by decide)
  have neJ₂ := off .j .n .horizon .dst (by decide) (by decide) (by decide) (by decide) (by decide)
  have neD := off .d .n .dst .horizon (by decide) (by decide) (by decide) (by decide) (by decide)
  have neZ := off .z .e .src .horizon (by decide) (by decide) (by decide) (by decide) (by decide)
  have neT := off .t .n .horizon .tn (by decide) (by decide) (by decide) (by decide) (by decide)
  have neK := off .k .e .horizon .src (by decide) (by decide) (by decide) (by decide) (by decide)
  have neL := off .l .n .horizon .dst (by decide) (by decide) (by decide) (by decide) (by decide)
  have neX := off .x .e .horizon .src (by decide) (by decide) (by decide) (by decide) (by decide)
  have neY := off .y .n .horizon .tn (by decide) (by decide) (by decide) (by decide) (by decide)
  have neB := off .b .n .horizon .dst (by decide) (by decide) (by decide) (by decide) (by decide)
  let ax := (p .m ⬝ᵥ n .horizon) / (p .m ⬝ᵥ n .dst)
  let ay := (p .j ⬝ᵥ n .horizon) / (p .j ⬝ᵥ n .src)
  have ax_ne : ax ≠ 0 := div_ne_zero neM₂ neM₀
  have ay_ne : ay ≠ 0 := div_ne_zero neJ₂ neJ₁
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    fun k i => ![ax * n .dst k, ay * n .src k, n .horizon k] i
  let c (a : Point) := p a ᵥ* A
  have c0 (a : Point) : c a 0 = ax * (p a ⬝ᵥ n .dst) := by
    change (∑ k : Fin 3, p a k * (ax * n .dst k)) = _
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have c1 (a : Point) : c a 1 = ay * (p a ⬝ᵥ n .src) := by
    change (∑ k : Fin 3, p a k * (ay * n .src k)) = _
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have c2 (a : Point) : c a 2 = p a ⬝ᵥ n .horizon := rfl
  have offX (a : Point) (ha : incident a .dst) : c a 0 = 0 := by rw [c0, edge a .dst ha, mul_zero]
  have offY (a : Point) (ha : incident a .src) : c a 1 = 0 := by rw [c1, edge a .src ha, mul_zero]
  have offZ (a : Point) (ha : incident a .horizon) : c a 2 = 0 := edge a .horizon ha
  have e0 : c .e 0 ≠ 0 := (c0 .e).symm ▸ mul_ne_zero ax_ne neE
  have n1 : c .n 1 ≠ 0 := (c1 .n).symm ▸ mul_ne_zero ay_ne neN
  have m2 : c .m 2 ≠ 0 := neM₂
  have j2 : c .j 2 ≠ 0 := neJ₂
  have d0 : c .d 0 ≠ 0 := (c0 .d).symm ▸ mul_ne_zero ax_ne neD
  have z1 : c .z 1 ≠ 0 := (c1 .z).symm ▸ mul_ne_zero ay_ne neZ
  have ce : c .e = c .e 0 • ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, offY .e (by decide), offZ .e (by decide)]
  have cn : c .n = c .n 1 • ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, offX .n (by decide), offZ .n (by decide)]
  have cm : c .m = c .m 2 • ![1, 0, 1] := by
    have hx : c .m 0 = c .m 2 := by rw [c0, c2]; exact div_mul_cancel₀ _ neM₀
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hx, offY .m (by decide)]
  have cj : c .j = c .j 2 • ![0, 1, 1] := by
    have hy : c .j 1 = c .j 2 := by rw [c1, c2]; exact div_mul_cancel₀ _ neJ₁
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hy, offX .j (by decide)]
  have prod : triple (c .e) (c .n) (c .m) ≠ 0 := by
    rw [ce, cn, cm, triple_scale]
    have unit : triple (![1, 0, 0]) (![0, 1, 0]) (![1, 0, 1]) = 1 := by
      norm_num [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
    rw [unit, mul_one]
    exact mul_ne_zero (mul_ne_zero e0 n1) m2
  have det_ne : A.det ≠ 0 := by
    intro hz
    apply prod
    change triple (p .e ᵥ* A) (p .n ᵥ* A) (p .m ᵥ* A) = 0
    rw [triple_vecMul, hz, mul_zero]
  have col (a q r : Point) (l : Line) (ha : incident a l) (hq : incident q l) (hr : incident r l)
      {u v z : Vec} {α β γ : ℝ}
      (au : c a = α • u) (qv : c q = β • v) (rz : c r = γ • z)
      (h₁ : α ≠ 0) (h₂ : β ≠ 0) (h₃ : γ ≠ 0) : triple u v z = 0 := by
    have he : triple (c a) (c q) (c r) = 0 := by
      change triple (p a ᵥ* A) (p q ᵥ* A) (p r ᵥ* A) = 0
      rw [triple_vecMul, from_incidence (h.nonzero (.inr l)) (edge a l ha)
        (edge q l hq) (edge r l hr), zero_mul]
    rw [au, qv, rz] at he
    exact collinear_of_scaled h₁ h₂ h₃ he
  have raw (p : Point) : c p = (1 : ℝ) • c p := by simp
  have cd : c .d = c .d 0 • ![1, -1, 0] := by
    have h := col .m .j .d .mj (by decide) (by decide) (by decide) cm cj (raw _) m2 j2 one_ne_zero
    have eq : c .d 1 = -c .d 0 := by
      simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, offZ .d (by decide)] at h
      linear_combination -h
    funext i
    fin_cases i <;> simp [Pi.smul_apply, eq, offZ .d (by decide)]
  have ct : c .t = c .t 2 • ![1, 1, 1] := by
    have ht := col .m .n .t .tn (by decide) (by decide) (by decide) cm cn (raw _) m2 n1 one_ne_zero
    have hj := col .j .e .t .je (by decide) (by decide) (by decide) cj ce (raw _) j2 e0 one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at ht hj
    have hx : c .t 0 = c .t 2 := by linear_combination -ht
    have hy : c .t 1 = c .t 2 := by linear_combination hj
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hx, hy]
  have ck : c .k = c .k 2 • ![2, 0, 1] := by
    have hk := col .t .d .k .kl (by decide) (by decide) (by decide) ct cd (raw _) neT d0 one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, offY .k (by decide)] at hk
    have hx : c .k 0 = c .k 2 * 2 := by linear_combination hk
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hx, offY .k (by decide)]
  have cl : c .l = c .l 2 • ![0, 2, 1] := by
    have hl := col .t .d .l .kl (by decide) (by decide) (by decide) ct cd (raw _) neT d0 one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, offX .l (by decide)] at hl
    have hy : c .l 1 = c .l 2 * 2 := by linear_combination hl
    funext i
    fin_cases i <;> simp [Pi.smul_apply, hy, offX .l (by decide)]
  let s := c .x 0 / c .x 2 - 1
  have sx : 1 + s = c .x 0 / c .x 2 := by dsimp [s]; ring
  have cx : c .x = c .x 2 • ![1 + s, 0, 1] := by
    simpa [sx, offY .x (by decide)] using affine_scale (u := c .x) neX
  have cy : c .y = c .y 2 • ![1, s, 1] := by
    have hd := col .x .d .y .xd (by decide) (by decide) (by decide) cx cd (raw _) neX d0 one_ne_zero
    have ht := col .m .n .y .tn (by decide) (by decide) (by decide) cm cn (raw _) m2 n1 one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at hd ht
    have hx : c .y 0 = c .y 2 := by linear_combination -ht
    have hy : c .y 1 = s * c .y 2 := by linear_combination hd + ht
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, hx, hy, mul_comm]
  have cz : c .z = (-c .z 1) • ![s, -1, 0] := by
    have hz := col .t .x .z .tx (by decide) (by decide) (by decide) ct cx (raw _) neT neX one_ne_zero
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val, offZ .z (by decide)] at hz
    have eq : c .z 0 = (-c .z 1) * s := by linear_combination hz
    funext i
    fin_cases i <;> simp [Pi.smul_apply, smul_eq_mul, eq, offZ .z (by decide)]
  let b := c .b 1 / c .b 2
  have cb : c .b = c .b 2 • ![0, b, 1] := by
    simpa [b, offX .b (by decide)] using affine_scale (u := c .b) neB
  have equation : s * b = 1 + s ^ 2 := by
    have hb := col .y .z .b .yz (by decide) (by decide) (by decide)
      cy cz cb neY (neg_ne_zero.mpr z1) neB
    simp [triple, cross_apply, dotProduct, Fin.sum_univ_three, cons_val] at hb
    linear_combination hb
  have sn : s ≠ 0 := by
    intro hs
    simp [hs] at equation
  have beq : b = s + 1 / s := by
    apply (mul_left_cancel₀ sn)
    rw [equation, mul_add, mul_one_div_cancel sn]
    ring
  refine ⟨s, A, sn, det_ne, fun a => ?_⟩
  change Scaled (c a) (point s a)
  cases a
  · exact ⟨_, e0, ce⟩
  · exact ⟨_, n1, cn⟩
  · exact ⟨_, neK, ck⟩
  · exact ⟨_, m2, cm⟩
  · exact ⟨_, neX, cx⟩
  · exact ⟨_, j2, cj⟩
  · exact ⟨_, neL, cl⟩
  · refine ⟨_, neB, ?_⟩
    simpa only [beq] using cb
  · exact ⟨_, d0, cd⟩
  · exact ⟨_, neT, ct⟩
  · exact ⟨_, neY, cy⟩
  · exact ⟨_, neg_ne_zero.mpr z1, cz⟩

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

private def allLines : List Line := [.src, .dst, .horizon, .kl, .je, .tn, .xd, .tx, .yz, .mj]

@[local simp] private theorem mem_allLines (l : Line) : l ∈ allLines := by cases l <;> decide

private def pointStar (a : Point) : List Line :=
  allLines.filter (fun l => decide (incident a l))

private def pins : List Pin := [.zero, .infinity, .one, .value]

@[local simp] private theorem mem_pins (p : Pin) : p ∈ pins := by cases p <;> decide

private def sourcePins (a : Point) : List Pin :=
  pins.filter (fun p => decide (sourcePin p = a))

private def targetPins (a : Point) : List Pin :=
  pins.filter (fun p => decide (targetPin p = a))

private def pointNeighbors : P → List L
  | .inl (j, a) =>
      (pointStar a).map (fun l => .inl (j, l)) ++
      (sourcePins a).map (fun p => .inr (j, p)) ++
      (targetPins a).map (fun p => .inr (j - 1, p))
  | .inr j => pins.map (fun a => .inr (j, a))

private def lineNeighbors : L → List P
  | .inl (j, l) => (pointsOn l).map (fun p => .inl (j, p))
  | .inr (j, a) => [.inl (j, sourcePin a), .inl (j + 1, targetPin a), .inr j]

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

/-- Every vertex of the infinite graph has at most four neighbors. -/
theorem chain_degree_at_most_four (w : Vertex) :
    ∃ cover : List Vertex, cover.length ≤ 4 ∧ ∀ v, chainGraph.Adj w v → v ∈ cover := by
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
      · change 3 ≤ 4
        decide
    · rintro (p | m) h
      · exact List.mem_map.mpr ⟨p, mem_lineNeighbors h, rfl⟩
      · exact h.elim

private def sourceChart : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1, 0, 0], ![0, 1, 0], ![-1, 0, 1]]

private def targetChart : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![0, 1, 0], ![-1, 0, 0], ![2, 0, 1]]

private theorem sourceChart_ne : sourceChart.det ≠ 0 := by
  norm_num [sourceChart, Matrix.det_fin_three, Matrix.cons_val]
  exact one_ne_zero

private theorem targetChart_ne : targetChart.det ≠ 0 := by
  norm_num [targetChart, Matrix.det_fin_three, Matrix.cons_val]
  exact one_ne_zero

private theorem source_mark (s : ℝ) (a : Pin) :
    Scaled (point s (sourcePin a) ᵥ* sourceChart) (mark s a) := by
  have h (q : Point) :
      point s q ᵥ* sourceChart = ![point s q 0 - point s q 2, point s q 1, point s q 2] := by
    funext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three, sourceChart, Matrix.cons_val, sub_eq_add_neg]
  rw [h (sourcePin a)]
  refine ⟨1, one_ne_zero, ?_⟩
  cases a <;> simp [mark, OrthogonalChain.point, Pin.source, sourcePin, point]
  ring_nf

private theorem target_mark (s : ℝ) (a : Pin) :
    Scaled (point s (targetPin a) ᵥ* targetChart) (mark (recurrence s) a) := by
  have h (q : Point) :
      point s q ᵥ* targetChart = ![2 * point s q 2 - point s q 1, point s q 0, point s q 2] := by
    funext i
    fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_three, targetChart, Matrix.cons_val]
    ring
  rw [h (targetPin a)]
  cases a
  · refine ⟨1, one_ne_zero, ?_⟩
    norm_num [mark, OrthogonalChain.point, Pin.source, targetPin, point]
  · refine ⟨-1, neg_ne_zero.mpr one_ne_zero, ?_⟩
    norm_num [mark, OrthogonalChain.point, Pin.source, targetPin, point, Pi.smul_def]
  · refine ⟨1, one_ne_zero, ?_⟩
    norm_num [mark, OrthogonalChain.point, Pin.source, targetPin, point]
  · refine ⟨1, one_ne_zero, ?_⟩
    simp [mark, OrthogonalChain.point, Pin.source, targetPin, point, recurrence]
    ring_nf

private theorem combine_charts {p q r : Vec} {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : Scaled (p ᵥ* A) q) (hq : Scaled (q ᵥ* B) r) :
    Scaled (p ᵥ* (A * B)) r := by
  obtain ⟨k, hk, eqp⟩ := hp
  obtain ⟨m, hm, eqq⟩ := hq
  refine ⟨k * m, mul_ne_zero hk hm, ?_⟩
  have scale : (k • q) ᵥ* B = k • (q ᵥ* B) := by
    funext i
    simp [vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  rw [← vecMul_vecMul, eqp, scale, eqq, smul_smul]

set_option maxHeartbeats 750000 in
/-- The repeated degree-four incidence chain has no real direction-injective
orthogonal placement. Each bridge preserves the scalar encoded by its four pins. -/
theorem chain_not_embeddable : ¬ ∃ w : Vertex → Vec, IsEmbedding chainGraph w := by
  rintro ⟨w, h⟩
  have charts (j : ℕ) := chart_of_tile (block_embedding h j)
  choose s A hn hd hs using charts
  apply no_real_recurrence s hn
  intro j
  let p (a : Pin) := w (tileVertex j (.inl (sourcePin a)))
  let q (a : Pin) := w (tileVertex (j + 1) (.inl (targetPin a)))
  let c := w (.inl (.inr j))
  let l (a : Pin) := w (.inr (.inr (j, a)))
  let ns := w (tileVertex j (.inr .src))
  let nt := w (tileVertex (j + 1) (.inr .dst))
  have ep (a : Pin) : p a ⬝ᵥ ns = 0 := by
    apply h.orthogonal
    change j = j ∧ incident (sourcePin a) .src
    exact ⟨rfl, by cases a <;> decide⟩
  have eq (a : Pin) : q a ⬝ᵥ nt = 0 := by
    apply h.orthogonal
    change j + 1 = j + 1 ∧ incident (targetPin a) .dst
    exact ⟨rfl, by cases a <;> decide⟩
  have hp (a : Pin) : p a ⬝ᵥ l a = 0 := h.orthogonal _ _ (Or.inl ⟨rfl, rfl⟩)
  have hq (a : Pin) : q a ⬝ᵥ l a = 0 := h.orthogonal _ _ (Or.inr ⟨rfl, rfl⟩)
  have hcl (a : Pin) : c ⬝ᵥ l a = 0 := h.orthogonal _ _ rfl
  have nsOff : c ⬝ᵥ ns ≠ 0 := by
    intro hz
    exact h.distinct (tileVertex j (.inr .src)) (.inr (.inr (j, .zero))) (by simp [tileVertex])
      (common_normals_parallel
        (h.distinct (.inl (.inr j)) (tileVertex j (.inl .m)) (by simp [tileVertex]))
        hz (hcl .zero) (ep .zero) (hp .zero))
  have ntOff : c ⬝ᵥ nt ≠ 0 := by
    intro hz
    exact h.distinct (tileVertex (j + 1) (.inr .dst)) (.inr (.inr (j, .zero))) (by simp [tileVertex])
      (common_normals_parallel
        (h.distinct (.inl (.inr j)) (tileVertex (j + 1) (.inl .l)) (by simp [tileVertex]))
        hz (hcl .zero) (eq .zero) (hq .zero))
  have bridge : crossRatio p c = crossRatio q c :=
    bridge_preserves_ratio nsOff ntOff
      (fun a => h.distinct (tileVertex (j + 1) (.inr .dst)) (.inr (.inr (j, a))) (by simp [tileVertex]))
      (fun a => h.nonzero (tileVertex j (.inl (sourcePin a))))
      (fun a => h.nonzero (tileVertex (j + 1) (.inl (targetPin a)))) ep eq hp hq hcl
  have pd : triple (p .infinity) (p .zero) c ≠ 0 :=
    triple_off (h.distinct (tileVertex j (.inl .e)) (tileVertex j (.inl .m))
      (by simp [tileVertex])) (ep .infinity) (ep .zero) nsOff
  have qd : triple (q .infinity) (q .zero) c ≠ 0 :=
    triple_off (h.distinct (tileVertex (j + 1) (.inl .n)) (tileVertex (j + 1) (.inl .l))
      (by simp [tileVertex])) (eq .infinity) (eq .zero) ntOff
  have sxdet : (A j * sourceChart).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (hd j) sourceChart_ne
  have tydet : (A (j + 1) * targetChart).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (hd (j + 1)) targetChart_ne
  have xv : crossRatio p c = s j :=
    ratio_in_chart _ sxdet
      (fun a => combine_charts (hs j (sourcePin a)) (source_mark (s j) a)) pd
  have yv : crossRatio q c = recurrence (s (j + 1)) :=
    ratio_in_chart _ tydet
      (fun a => combine_charts (hs (j + 1) (targetPin a)) (target_mark (s (j + 1)) a)) qd
  exact xv.symm.trans (bridge.trans yv)

end DegreeFourChain
