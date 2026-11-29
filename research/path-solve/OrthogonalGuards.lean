import OrthogonalEmbeddability
import Mathlib.Data.Real.Sqrt

namespace OrthogonalGuards

open OrthogonalEmbeddability Matrix
open scoped Matrix

def UnitVector (v : Vec) : Prop := v ⬝ᵥ v = 1

theorem UnitVector.ne_zero {v : Vec} (hv : UnitVector v) : v ≠ 0 := by
  intro eq
  simp [UnitVector, eq] at hv

noncomputable def normalize (v : Vec) : Vec := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

private theorem self_pos {v : Vec} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have h : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg (fun i _ => mul_self_nonneg (v i))
  exact lt_of_le_of_ne h (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))

theorem normalize_unit {v : Vec} (hv : v ≠ 0) : UnitVector (normalize v) := by
  have h := self_pos hv
  have hs := Real.sq_sqrt h.le
  have hr := (Real.sqrt_pos.2 h).ne'
  simp only [UnitVector, normalize, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← hs]
  field_simp

theorem normalize_dot {v w : Vec} (h : v ⬝ᵥ w = 0) : normalize v ⬝ᵥ normalize w = 0 := by
  simp [normalize, smul_dotProduct, dotProduct_smul, h]

theorem unit_orthogonal_cross {v w : Vec} (hv : UnitVector v) (hw : UnitVector w)
    (h : v ⬝ᵥ w = 0) : UnitVector (v ×₃ w) := by
  rw [UnitVector, cross_dot_cross, hv, hw, h, dotProduct_comm w v, h]
  norm_num

def Vertices : ℕ → Type
  | 0 => Bool
  | k + 1 => Bool ⊕ ((Bool × Bool) ⊕ Vertices k)

instance (k : ℕ) : Fintype (Vertices k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Bool ⊕ ((Bool × Bool) ⊕ Vertices k)))

instance (k : ℕ) : DecidableEq (Vertices k) := by
  induction k with
  | zero => exact inferInstanceAs (DecidableEq Bool)
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (Bool ⊕ ((Bool × Bool) ⊕ Vertices k)))

def terminal : (k : ℕ) → Bool → Vertices k
  | 0, b => b
  | _ + 1, b => .inl b

def side (k : ℕ) (i j : Bool) : Vertices (k + 1) := .inr (.inl (i, j))

def child (k : ℕ) (v : Vertices k) : Vertices (k + 1) := .inr (.inr v)

def triangleEdges (k : ℕ) (i : Bool) : List (Vertices (k + 1) × Vertices (k + 1)) :=
  let s := side k i false
  let t := side k i true
  let n := child k (terminal k i)
  [(s, t), (s, n), (t, n), (terminal (k + 1) false, s), (terminal (k + 1) true, t)]

def edges : (k : ℕ) → List (Vertices k × Vertices k)
  | 0 => [(false, true)]
  | k + 1 => triangleEdges k false ++ triangleEdges k true ++
      (edges k).map (fun (u, v) => (child k u, child k v))

theorem vertex_count (k : ℕ) : Fintype.card (Vertices k) = 6 * k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    change Fintype.card (Bool ⊕ ((Bool × Bool) ⊕ Vertices k)) = _
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, ih]
    omega

theorem edge_count (k : ℕ) : (edges k).length = 10 * k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [edges, List.length_append, List.length_map, triangleEdges, List.length_cons,
      List.length_nil, ih]
    omega

theorem edges_ne (k : ℕ) (u v : Vertices k) (h : (u, v) ∈ edges k) : u ≠ v := by
  induction k with
  | zero =>
    simp [edges] at h
    rcases h with ⟨rfl, rfl⟩
    exact Bool.false_ne_true
  | succ k ih =>
    simp only [edges, List.mem_append, List.mem_map] at h
    rcases h with (h | h) | ⟨⟨a,b⟩, h, eq⟩
    · simp [triangleEdges] at h
      rcases h with eq | eq | eq | eq | eq <;>
        (rcases eq with ⟨rfl, rfl⟩; simp [side, child, terminal, Vertices])
    · simp [triangleEdges] at h
      rcases h with eq | eq | eq | eq | eq <;>
        (rcases eq with ⟨rfl, rfl⟩; simp [side, child, terminal, Vertices])
    · cases eq
      exact fun eq => ih a b h (Sum.inr.inj (Sum.inr.inj eq))

structure Assignment (k : ℕ) (v : Vertices k → Vec) : Prop where
  unit : ∀ i, UnitVector (v i)
  orthogonal : ∀ i j, (i, j) ∈ edges k → v i ⬝ᵥ v j = 0

private theorem orientation {s t a b : Vec} (hs : UnitVector s) (ht : UnitVector t)
    (st : s ⬝ᵥ t = 0) (as : a ⬝ᵥ s = 0) (bt : b ⬝ᵥ t = 0)
    (ha : UnitVector a) (hb : UnitVector b) (ab : a ×₃ b = 0)
    (sn : s ⬝ᵥ n = 0) (tn : t ⬝ᵥ n = 0) : a ×₃ n = 0 := by
  obtain ⟨c, eq⟩ := (cross_zero_iff_multiple ha.ne_zero).mp ab
  have hc : c ≠ 0 := by
    intro h
    exact hb.ne_zero (by simp [eq, h])
  rw [eq, smul_dotProduct, smul_eq_mul, mul_eq_zero, or_iff_right hc] at bt
  exact common_normals_parallel (unit_orthogonal_cross hs ht st).ne_zero
    ((dotProduct_comm s a).trans as) sn ((dotProduct_comm t a).trans bt) tn

theorem terminals_distinct {k : ℕ} {v : Vertices k → Vec} (h : Assignment k v) :
    v (terminal k false) ×₃ v (terminal k true) ≠ 0 := by
  induction k with
  | zero =>
    exact (unit_orthogonal_cross (h.unit false) (h.unit true)
      (h.orthogonal false true (by simp [edges]))).ne_zero
  | succ k ih =>
    intro ab
    have inner : Assignment k (v ∘ child k) :=
      ⟨fun i => h.unit (child k i), fun i j hij => h.orthogonal _ _
        (by simp only [edges, List.mem_append, List.mem_map]; exact Or.inr ⟨(i,j), hij, rfl⟩)⟩
    have normal (i : Bool) : v (terminal (k+1) false) ×₃ v (child k (terminal k i)) = 0 := by
      have edge {u w} (hw : (u, w) ∈ triangleEdges k i) : v u ⬝ᵥ v w = 0 := by
        apply h.orthogonal
        cases i <;> simp [edges, hw]
      exact orientation (h.unit (side k i false)) (h.unit (side k i true))
        (edge (by simp [triangleEdges])) (edge (by simp [triangleEdges])) (edge (by simp [triangleEdges]))
        (h.unit _) (h.unit _) ab (edge (by simp [triangleEdges])) (edge (by simp [triangleEdges]))
    obtain ⟨x, hx⟩ := (cross_zero_iff_multiple (h.unit (terminal (k+1) false)).ne_zero).mp (normal false)
    obtain ⟨y, hy⟩ := (cross_zero_iff_multiple (h.unit (terminal (k+1) false)).ne_zero).mp (normal true)
    apply ih inner
    change v (child k (terminal k false)) ×₃ v (child k (terminal k true)) = 0
    simp [hx, hy, LinearMap.map_smul]

private theorem extend_triangle {a b n : Vec} (hn : UnitVector n) (rel : (a ⬝ᵥ n) * (b ⬝ᵥ n) = a ⬝ᵥ b) :
    ∃ s t : Vec, UnitVector s ∧ UnitVector t ∧ s ⬝ᵥ t = 0 ∧
      s ⬝ᵥ n = 0 ∧ t ⬝ᵥ n = 0 ∧ a ⬝ᵥ s = 0 ∧ b ⬝ᵥ t = 0 := by
  by_cases apart : n ×₃ a = 0
  · obtain ⟨c, eq⟩ := (cross_zero_iff_multiple hn.ne_zero).mp apart
    by_cases bpart : n ×₃ b = 0
    · obtain ⟨d, eqb⟩ := (cross_zero_iff_multiple hn.ne_zero).mp bpart
      obtain ⟨e : Vec, he⟩ : ∃ e : Vec, n ×₃ e ≠ 0 := by
        by_contra! h
        obtain ⟨x, hx⟩ := (cross_zero_iff_multiple hn.ne_zero).mp (h ![1,0,0])
        obtain ⟨y, hy⟩ := (cross_zero_iff_multiple hn.ne_zero).mp (h ![0,1,0])
        have zero : (![1,0,0] : Vec) ×₃ ![0,1,0] = 0 := by
          rw [hx, hy]
          simp [LinearMap.map_smul]
        have hz := congrFun zero 2
        have contradiction : (1 * 1 - 0 * 0 : ℝ) = 0 := hz
        norm_num at contradiction
      let s := normalize (n ×₃ e)
      have hs : UnitVector s := normalize_unit he
      have ns : n ⬝ᵥ s = 0 := by simp [s, normalize, dotProduct_smul, dot_self_cross]
      refine ⟨s, n ×₃ s, hs, unit_orthogonal_cross hn hs ns, dot_cross_self _ _,
        (dotProduct_comm _ _).trans ns, (dotProduct_comm _ _).trans (dot_self_cross _ _), ?_, ?_⟩
      · simp [eq, smul_dotProduct, ns]
      · simp [eqb, smul_dotProduct, dot_self_cross]
    · let t := normalize (n ×₃ b)
      have ht : UnitVector t := normalize_unit bpart
      have nt : n ⬝ᵥ t = 0 := by simp [t, normalize, dotProduct_smul, dot_self_cross]
      refine ⟨n ×₃ t, t, unit_orthogonal_cross hn ht nt, ht,
        (dotProduct_comm _ _).trans (dot_cross_self _ _),
        (dotProduct_comm _ _).trans (dot_self_cross _ _),
        (dotProduct_comm _ _).trans nt, ?_, ?_⟩
      · simp [eq, smul_dotProduct, dot_self_cross]
      · simp [t, normalize, dotProduct_smul, dot_cross_self]
  · let s := normalize (n ×₃ a)
    have hs : UnitVector s := normalize_unit apart
    have ns : n ⬝ᵥ s = 0 := by simp [s, normalize, dotProduct_smul, dot_self_cross]
    refine ⟨s, n ×₃ s, hs, unit_orthogonal_cross hn hs ns, dot_cross_self _ _,
      (dotProduct_comm _ _).trans ns, (dotProduct_comm _ _).trans (dot_self_cross _ _), ?_, ?_⟩
    · simp [s, normalize, dotProduct_smul, dot_cross_self]
    · have expand : n ×₃ s = (Real.sqrt ((n ×₃ a) ⬝ᵥ (n ×₃ a)))⁻¹ •
          ((n ⬝ᵥ a) • n - a) := by
        rw [show s = (Real.sqrt ((n ×₃ a) ⬝ᵥ (n ×₃ a)))⁻¹ • (n ×₃ a) from rfl,
          LinearMap.map_smul, cross_triple, hn, one_smul]
      rw [expand]
      simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul]
      rw [dotProduct_comm n a, rel, dotProduct_comm a b, sub_self, mul_zero]

private theorem two_normals {k : ℕ} {a b : Vec} (ha : UnitVector a) (hb : UnitVector b)
    (nonnegative : 0 ≤ a ⬝ᵥ b) (bound : a ⬝ᵥ b ≤ (k + 1 : ℝ) / (k + 3)) :
    ∃ n m : Vec, UnitVector n ∧ UnitVector m ∧ n ⬝ᵥ m = (k : ℝ) / (k + 2) ∧
      (a ⬝ᵥ n) * (b ⬝ᵥ n) = a ⬝ᵥ b ∧ (a ⬝ᵥ m) * (b ⬝ᵥ m) = a ⬝ᵥ b := by
  rw [UnitVector] at ha hb
  let r := a ⬝ᵥ b
  let d : ℝ := 1 / (k + 2)
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have hd : 0 < d := by dsimp [d]; positivity
  have hr : r < 1 := by
    apply lt_of_le_of_lt bound
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hppo : 0 < 1 + r := by dsimp [r]; linarith
  have hpmo : 0 < 1 - r := by linarith
  have pre : r * (k + 3) ≤ k + 1 := (le_div_iff₀ (by positivity)).mp bound
  have upper : (1 + r) * d ≤ 1 - r := by
    dsimp [d]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hdp : d ≤ 1 := by
    dsimp [d]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let A := a + b
  let B := a - b
  let C := a ×₃ b
  have ba : b ⬝ᵥ a = r := dotProduct_comm ..
  have AA : A ⬝ᵥ A = 2 * (1 + r) := by
    simp only [A, add_dotProduct, dotProduct_add, ha, hb, ba, ← show r = a ⬝ᵥ b from rfl]
    ring
  have BB : B ⬝ᵥ B = 2 * (1 - r) := by
    simp only [B, sub_dotProduct, dotProduct_sub, ha, hb, ba, ← show r = a ⬝ᵥ b from rfl]
    ring
  have CC : C ⬝ᵥ C = (1 + r) * (1 - r) := by
    rw [show C = a ×₃ b from rfl, cross_dot_cross, ha, hb, ba, ← show r = a ⬝ᵥ b from rfl]
    ring
  have AB : A ⬝ᵥ B = 0 := by
    simp [A, B, add_dotProduct, dotProduct_sub, ha, hb, ba, ← show r = a ⬝ᵥ b from rfl]
    ring
  have AC : A ⬝ᵥ C = 0 := by simp [A, C, add_dotProduct, dot_self_cross, dot_cross_self]
  have BC : B ⬝ᵥ C = 0 := by simp [B, C, sub_dotProduct, dot_self_cross, dot_cross_self]
  let x := Real.sqrt ((1 + r - (1 - r) * d) / (4 * (1 + r)))
  let y := Real.sqrt ((1 - r - (1 + r) * d) / (4 * (1 - r)))
  let z := Real.sqrt (d / ((1 + r) * (1 - r)))
  have x_sq : x^2 = (1 + r - (1 - r) * d) / (4 * (1 + r)) := by
    apply Real.sq_sqrt
    apply div_nonneg _ (by positivity)
    have le := mul_le_mul_of_nonneg_left hdp hpmo.le
    have hnn : 0 ≤ r := nonnegative
    linarith
  have y_sq : y^2 = (1 - r - (1 + r) * d) / (4 * (1 - r)) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr upper) (by positivity))
  have z_sq : z^2 = d / ((1 + r) * (1 - r)) := Real.sq_sqrt (div_nonneg hd.le (by positivity))
  let N (s : ℝ) := x • A + y • B + (s * z) • C
  have dots (s t : ℝ) : N s ⬝ᵥ N t = 1 - d + s * t * d := by
    have BA := (dotProduct_comm B A).trans AB
    have CA := (dotProduct_comm C A).trans AC
    have CB := (dotProduct_comm C B).trans BC
    simp only [N, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      AA, BB, CC, AB, AC, BA, BC, CA, CB, mul_zero, add_zero, zero_add]
    calc
      _ = x^2 * (2 * (1+r)) + y^2 * (2 * (1-r)) +
          s * t * z^2 * ((1+r)*(1-r)) := by ring
      _ = _ := by
        rw [x_sq, y_sq, z_sq]
        field_simp [hppo.ne', hpmo.ne']
        ring
  have products (s : ℝ) : (a ⬝ᵥ N s) * (b ⬝ᵥ N s) = r := by
    simp only [N, A, B, C, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, ha, hb,
      ba, dot_self_cross, dot_cross_self, mul_zero, add_zero, ← show r = a ⬝ᵥ b from rfl]
    calc
      _ = x^2 * (1+r)^2 - y^2 * (1-r)^2 := by ring
      _ = _ := by
        rw [x_sq, y_sq]
        field_simp [hppo.ne', hpmo.ne']
        ring
  refine ⟨N 1, N (-1), ?_, ?_, ?_, products 1, products (-1)⟩
  · simp [UnitVector, dots]
  · norm_num [UnitVector, dots]
  · rw [dots]
    dsimp [d]
    field_simp
    ring

theorem extend {k : ℕ} {a b : Vec} (ha : UnitVector a) (hb : UnitVector b)
    (bound : |a ⬝ᵥ b| ≤ (k : ℝ) / (k + 2)) :
    ∃ v : Vertices k → Vec, Assignment k v ∧ v (terminal k false) = a ∧ v (terminal k true) = b := by
  induction k generalizing a b with
  | zero =>
    have h : a ⬝ᵥ b = 0 := abs_nonpos_iff.mp (by simpa using bound)
    refine ⟨fun (i : Bool) => if i then b else a, ⟨?_, ?_⟩, rfl, rfl⟩
    · intro i
      cases i <;> assumption
    · intro i j hij
      simp [edges] at hij
      rcases hij with ⟨rfl, rfl⟩
      exact h
  | succ k ih =>
    let b' := if a ⬝ᵥ b < 0 then -b else b
    have hb' : UnitVector b' := by
      dsimp [b']; split <;> simpa [UnitVector] using hb
    have ab' : a ⬝ᵥ b' = |a ⬝ᵥ b| := by
      dsimp [b']
      split_ifs with h
      · simp [abs_of_neg h]
      · exact (abs_of_nonneg (le_of_not_gt h)).symm
    have hbnd : a ⬝ᵥ b' ≤ (k + 1 : ℝ) / (k + 3) := by
      rw [ab']
      rw [Nat.cast_succ, show (k : ℝ) + 1 + 2 = k + 3 by ring] at bound
      exact bound
    obtain ⟨n, m, hn, hm, nm, reln, relm⟩ := two_normals (k := k) ha hb'
      (by rw [ab']; exact abs_nonneg _) hbnd
    obtain ⟨s0, t0, hs0, ht0, st0, sn0, tn0, as0, bt0⟩ := extend_triangle hn reln
    obtain ⟨s1, t1, hs1, ht1, st1, sn1, tn1, as1, bt1⟩ := extend_triangle hm relm
    have unflip {t : Vec} (h : b' ⬝ᵥ t = 0) : b ⬝ᵥ t = 0 := by
      dsimp [b'] at h
      split_ifs at h <;> simpa using h
    obtain ⟨w, hw, wf, wt⟩ := ih hn hm (by rw [nm, abs_of_nonneg (by positivity)])
    let v : Vertices (k + 1) → Vec
      | .inl false => a
      | .inl true => b
      | .inr (.inl (false, false)) => s0
      | .inr (.inl (false, true)) => t0
      | .inr (.inl (true, false)) => s1
      | .inr (.inl (true, true)) => t1
      | .inr (.inr i) => w i
    refine ⟨v, ⟨?_, ?_⟩, rfl, rfl⟩
    · rintro (i | (⟨j,l⟩ | i))
      · cases i <;> assumption
      · cases j <;> cases l <;> assumption
      · exact hw.unit i
    · intro i j hij
      simp only [edges, List.mem_append, List.mem_map] at hij
      rcases hij with (h | h) | ⟨⟨p,q⟩, h, eq⟩
      · simp [triangleEdges] at h
        rcases h with eq | eq | eq | eq | eq <;> rcases eq with ⟨rfl, rfl⟩
        · exact st0
        · simpa [v, side, child, wf] using sn0
        · simpa [v, side, child, wf] using tn0
        · exact as0
        · exact unflip bt0
      · simp [triangleEdges] at h
        rcases h with eq | eq | eq | eq | eq <;> rcases eq with ⟨rfl, rfl⟩
        · exact st1
        · simpa [v, side, child, wt] using sn1
        · simpa [v, side, child, wt] using tn1
        · exact as1
        · exact unflip bt1
      · cases eq
        exact hw.orthogonal p q h

end OrthogonalGuards
