import OrthogonalRealizationSpaces

namespace PerlesOrthogonality
open OrthogonalEmbeddability Matrix
open scoped Matrix

inductive Point
  | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9
  deriving DecidableEq, Fintype

inductive Line
  | inf | l167 | l159 | l269 | l258 | l379 | l368 | l478 | l456
  deriving DecidableEq, Fintype

def pointsOn : Line → List Point
  | .inf => [.p1, .p2, .p3, .p4]
  | .l167 => [.p1, .p6, .p7]
  | .l159 => [.p1, .p5, .p9]
  | .l269 => [.p2, .p6, .p9]
  | .l258 => [.p2, .p5, .p8]
  | .l379 => [.p3, .p7, .p9]
  | .l368 => [.p3, .p6, .p8]
  | .l478 => [.p4, .p7, .p8]
  | .l456 => [.p4, .p5, .p6]

def incident (p : Point) (l : Line) : Prop := p ∈ pointsOn l
instance (p : Point) (l : Line) : Decidable (incident p l) := inferInstanceAs (Decidable (_ ∈ _))
def bipartiteGraph : SimpleGraph (Point ⊕ Line) := incidenceGraph incident

@[local simp] private theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

section Field
variable {K : Type*} [Field K]

private theorem chart_infty {u : VecOver K} (hx : u 0 ≠ 0) (hz : u 2 = 0) :
    u = u 0 • ![1, u 1 / u 0, 0] := by
  funext i
  fin_cases i
  · simp [Pi.smul_apply]
  · change u 1 = u 0 * (u 1 / u 0)
    field_simp
  · simpa [Pi.smul_apply] using hz

private theorem chart_affine {u : VecOver K} (hz : u 2 ≠ 0) :
    u = u 2 • ![u 0 / u 2, u 1 / u 2, 1] := by
  funext i
  fin_cases i
  · change u 0 = u 2 * (u 0 / u 2)
    field_simp
  · change u 1 = u 2 * (u 1 / u 2)
    field_simp
  · simp [Pi.smul_apply]

/-- Only within-family injectivity and the listed incidences are needed. -/
theorem root_of_incidence {p : Point → VecOver K} {n : Line → VecOver K}
    (hn : ∀ l, n l ≠ 0) (hp : RayInjective p) (hl : RayInjective n)
    (edge : ∀ a l, incident a l → p a ⬝ᵥ n l = 0) :
    ∃ t : K, t ^ 2 + t = 1 := by
  have off (a b : Point) (l m : Line) (hab : a ≠ b) (hlm : l ≠ m)
      (hbl : incident b l) (ham : incident a m) (hbm : incident b m) :
      p a ⬝ᵥ n l ≠ 0 := fun h =>
    hl l m hlm (common_normals_parallel (hp a b hab) h (edge a m ham)
      (edge b l hbl) (edge b m hbm))
  have x1 := off .p1 .p6 .l456 .l167 (by decide) (by decide) (by decide) (by decide) (by decide)
  have x2 := off .p2 .p5 .l456 .l258 (by decide) (by decide) (by decide) (by decide) (by decide)
  have x3 := off .p3 .p6 .l456 .l368 (by decide) (by decide) (by decide) (by decide) (by decide)
  have y4 := off .p4 .p5 .l258 .l456 (by decide) (by decide) (by decide) (by decide) (by decide)
  have y6 := off .p6 .p5 .l258 .l456 (by decide) (by decide) (by decide) (by decide) (by decide)
  have x8 := off .p8 .p5 .l456 .l258 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z5 := off .p5 .p4 .inf .l456 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z6 := off .p6 .p4 .inf .l456 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z7 := off .p7 .p4 .inf .l478 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z8 := off .p8 .p2 .inf .l258 (by decide) (by decide) (by decide) (by decide) (by decide)
  have z9 := off .p9 .p2 .inf .l269 (by decide) (by decide) (by decide) (by decide) (by decide)
  let sx := (p .p8 ⬝ᵥ n .inf) / (p .p8 ⬝ᵥ n .l456)
  let sy := (p .p6 ⬝ᵥ n .inf) / (p .p6 ⬝ᵥ n .l258)
  have hsx : sx ≠ 0 := div_ne_zero z8 x8
  have hsy : sy ≠ 0 := div_ne_zero z6 y6
  let A : Matrix (Fin 3) (Fin 3) K := fun i j =>
    ![n .l456 i * sx, n .l258 i * sy, n .inf i] j
  let c (a : Point) := p a ᵥ* A
  have cx (a : Point) : c a 0 = (p a ⬝ᵥ n .l456) * sx := by
    simp only [c, A, vecMul, dotProduct, Fin.sum_univ_three, cons_val_zero, mul_add,
      add_mul, mul_assoc]
  have cy (a : Point) : c a 1 = (p a ⬝ᵥ n .l258) * sy := by
    simp only [c, A, vecMul, dotProduct, Fin.sum_univ_three, cons_val_one, cons_val_zero, mul_add,
      add_mul, mul_assoc]
  have cz (a : Point) : c a 2 = p a ⬝ᵥ n .inf := rfl
  have dx1 : c .p1 0 ≠ 0 := by rw [cx]; exact mul_ne_zero x1 hsx
  have dx2 : c .p2 0 ≠ 0 := by rw [cx]; exact mul_ne_zero x2 hsx
  have dx3 : c .p3 0 ≠ 0 := by rw [cx]; exact mul_ne_zero x3 hsx
  have dy4 : c .p4 1 ≠ 0 := by rw [cy]; exact mul_ne_zero y4 hsy
  have col (a b d : Point) (l : Line) (ha : incident a l) (hb : incident b l)
      (hd : incident d l) {u v w : VecOver K} {r s t : K}
      (hu : c a = r • u) (hv : c b = s • v) (hw : c d = t • w)
      (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) : (u ×₃ v) ⬝ᵥ w = 0 := by
    have hA : Matrix.of ![c d, c a, c b] = Matrix.of ![p d, p a, p b] * A := by
      ext i j
      fin_cases i <;> rfl
    have hdet : (Matrix.of ![p d, p a, p b]).det = 0 := by
      change Matrix.det ![p d, p a, p b] = 0
      rw [← triple_product_eq_det, dotProduct_comm (p d)]
      exact collinear_of_incident (hn l) (edge a l ha) (edge b l hb) (edge d l hd)
    have hz : (c a ×₃ c b) ⬝ᵥ c d = 0 := by
      rw [dotProduct_comm, triple_product_eq_det]
      change (Matrix.of ![c d, c a, c b]).det = 0
      rw [hA, det_mul, hdet, zero_mul]
    rw [hu, hv, hw] at hz
    exact collinear_of_scaled hr hs ht hz
  let t := c .p1 1 / c .p1 0
  have c1 : c .p1 = c .p1 0 • ![1, t, 0] :=
    chart_infty dx1 (edge .p1 .inf (by decide))
  have h2z : c .p2 2 = 0 := edge .p2 .inf (by decide)
  have h4z : c .p4 2 = 0 := edge .p4 .inf (by decide)
  have h2y : c .p2 1 = 0 := by rw [cy, edge .p2 .l258 (by decide), zero_mul]
  have h4x : c .p4 0 = 0 := by rw [cx, edge .p4 .l456 (by decide), zero_mul]
  have c2 : c .p2 = c .p2 0 • ![1, 0, 0] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, h2y, h2z]
  have c4 : c .p4 = c .p4 1 • ![0, 1, 0] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, h4x, h4z]
  have h5x : c .p5 0 = 0 := by rw [cx, edge .p5 .l456 (by decide), zero_mul]
  have h5y : c .p5 1 = 0 := by rw [cy, edge .p5 .l258 (by decide), zero_mul]
  have h6x : c .p6 0 = 0 := by rw [cx, edge .p6 .l456 (by decide), zero_mul]
  have h8y : c .p8 1 = 0 := by rw [cy, edge .p8 .l258 (by decide), zero_mul]
  have h6y : c .p6 1 = c .p6 2 := by
    rw [cy, cz]
    dsimp only [sy]
    field_simp
  have h8x : c .p8 0 = c .p8 2 := by
    rw [cx, cz]
    dsimp only [sx]
    field_simp
  have c5 : c .p5 = c .p5 2 • ![0, 0, 1] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, h5x, h5y]
  have c6 : c .p6 = c .p6 2 • ![0, 1, 1] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, h6x, h6y]
  have c8 : c .p8 = c .p8 2 • ![1, 0, 1] := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply, h8x, h8y]
  have h3 := col .p6 .p8 .p3 .l368 (by decide) (by decide) (by decide)
    c6 c8 (chart_infty dx3 (edge .p3 .inf (by decide))) z6 z8 dx3
  have h3ratio : c .p3 1 / c .p3 0 = -1 := by
    simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, vec3_at_two] at h3
    linear_combination h3
  have c3 : c .p3 = c .p3 0 • ![1, -1, 0] := by
    simpa [h3ratio] using chart_infty dx3 (edge .p3 .inf (by decide))
  have h7 := col .p4 .p8 .p7 .l478 (by decide) (by decide) (by decide)
    c4 c8 (chart_affine z7) dy4 z8 z7
  have h7ratio : c .p7 0 / c .p7 2 = 1 := by
    simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, vec3_at_two] at h7
    linear_combination h7
  have h9 := col .p2 .p6 .p9 .l269 (by decide) (by decide) (by decide)
    c2 c6 (chart_affine z9) dx2 z6 z9
  have h9ratio : c .p9 1 / c .p9 2 = 1 := by
    simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, vec3_at_two] at h9
    linear_combination -h9
  let u := c .p7 1 / c .p7 2
  let v := c .p9 0 / c .p9 2
  have c7 : c .p7 = c .p7 2 • ![1, u, 1] := by simpa [h7ratio, u] using chart_affine (u := c .p7) z7
  have c9 : c .p9 = c .p9 2 • ![v, 1, 1] := by simpa [h9ratio, v] using chart_affine (u := c .p9) z9
  have h167 := col .p1 .p6 .p7 .l167 (by decide) (by decide) (by decide) c1 c6 c7 dx1 z6 z7
  have h159 := col .p1 .p5 .p9 .l159 (by decide) (by decide) (by decide) c1 c5 c9 dx1 z5 z9
  have h379 := col .p3 .p7 .p9 .l379 (by decide) (by decide) (by decide) c3 c7 c9 dx3 z7 z9
  simp only [cross_apply, vec3_dotProduct, cons_val_zero, cons_val_one, vec3_at_two] at h167 h159 h379
  have hu : u = 1 + t := by linear_combination -h167
  have hv : v = u := by linear_combination -h379
  refine ⟨t, ?_⟩
  rw [hv, hu] at h159
  linear_combination h159

end Field

theorem no_rational_root : ¬ ∃ t : ℚ, t^2 + t = 1 := by
  rintro ⟨t, ht⟩
  have h : (2 * t + 1)^2 = 5 := by linear_combination 4 * ht
  have hr : (2 * (t : ℝ) + 1)^2 = 5 := by exact_mod_cast h
  have irr : Irrational (Real.sqrt 5) := by
    exact_mod_cast (show Nat.Prime 5 from by decide).irrational_sqrt
  have sq : Real.sqrt 5 = |2 * (t : ℝ) + 1| := by
    rw [← hr, Real.sqrt_sq_eq_abs]
  exact irr ⟨|2 * t + 1|, by simpa using sq.symm⟩

theorem bipartite_not_rational (w : Point ⊕ Line → VecOver ℚ)
    (hw : IsEmbedding bipartiteGraph w) : False :=
  no_rational_root (root_of_incidence (p := fun p => w (.inl p)) (n := fun l => w (.inr l))
    (fun l => hw.nonzero (.inr l))
    (fun a b h => hw.distinct (.inl a) (.inl b) (by simpa using h))
    (fun a b h => hw.distinct (.inr a) (.inr b) (by simpa using h))
    (fun p l h => hw.orthogonal (.inl p) (.inr l) h))

inductive Vertex
  | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 | p9 | v159 | v258 | v379 | v478
  deriving DecidableEq, Fintype

def pointVertex : Point → Vertex
  | .p1 => .p1 | .p2 => .p2 | .p3 => .p3 | .p4 => .p4 | .p5 => .p5
  | .p6 => .p6 | .p7 => .p7 | .p8 => .p8 | .p9 => .p9

def lineVertex : Line → Vertex
  | .inf => .p6
  | .l167 => .p3
  | .l159 => .v159
  | .l269 => .p4
  | .l258 => .v258
  | .l379 => .v379
  | .l368 => .p1
  | .l478 => .v478
  | .l456 => .p2

private def edges : List (Vertex × Vertex) :=
  [(.p1, .v159), (.p1, .p3), (.p1, .p6),
   (.p1, .p8), (.v159, .p5), (.v159, .p9),
   (.p2, .v258), (.p2, .p4), (.p2, .p5),
   (.p2, .p6), (.v258, .p5), (.v258, .p8),
   (.p3, .v379), (.p3, .p6), (.p3, .p7),
   (.v379, .p7), (.v379, .p9), (.p4, .v478),
   (.p4, .p6), (.p4, .p9), (.v478, .p7),
   (.v478, .p8)]

private def adjacent (u v : Vertex) : Prop := (u,v) ∈ edges ∨ (v,u) ∈ edges

instance (u v : Vertex) : Decidable (adjacent u v) :=
  inferInstanceAs (Decidable (_ ∈ _ ∨ _ ∈ _))

def polarGraph : SimpleGraph Vertex where
  Adj := adjacent
  symm := fun _ _ => Or.symm
  loopless := by intro v; cases v <;> decide

private theorem pointVertex_injective : Function.Injective pointVertex := by
  intro a b
  cases a <;> cases b <;> decide

private theorem lineVertex_injective : Function.Injective lineVertex := by
  intro a b
  cases a <;> cases b <;> decide

private theorem incidence_edge (p : Point) (l : Line) (h : incident p l) :
    polarGraph.Adj (pointVertex p) (lineVertex l) := by
  change adjacent (pointVertex p) (lineVertex l)
  revert h
  cases p <;> cases l <;> decide

theorem polarGraph_size : Fintype.card Vertex = 13 ∧ edges.length = 22 ∧ edges.Nodup := by decide

theorem bipartiteGraph_size : Fintype.card (Point ⊕ Line) = 18 := by decide

theorem polar_not_rational (w : Vertex → VecOver ℚ) (hw : IsEmbedding polarGraph w) : False :=
  no_rational_root (root_of_incidence (p := w ∘ pointVertex) (n := w ∘ lineVertex)
    (fun l => hw.nonzero (lineVertex l))
    (fun a b h => hw.distinct (pointVertex a) (pointVertex b) fun he => h (pointVertex_injective he))
    (fun a b h => hw.distinct (lineVertex a) (lineVertex b) fun he => h (lineVertex_injective he))
    (fun a b h => hw.orthogonal (pointVertex a) (lineVertex b) (incidence_edge a b h)))

open Zsqrtd

private def point : Point → VecOver (Zsqrtd 5)
  | .p1 => ![2, sqrtd - 1, 0]
  | .p2 => ![1, 0, 0]
  | .p3 => ![1, -1, 0]
  | .p4 => ![0, 1, 0]
  | .p5 => ![0, 0, 1]
  | .p6 => ![0, 1, 1]
  | .p7 => ![2, 1 + sqrtd, 2]
  | .p8 => ![1, 0, 1]
  | .p9 => ![1 + sqrtd, 2, 2]

private def normal : Line → VecOver (Zsqrtd 5)
  | .inf => ![0, 0, 1]
  | .l167 => ![sqrtd - 1, -2, 2]
  | .l159 => ![sqrtd - 1, -2, 0]
  | .l269 => ![0, 1, -1]
  | .l258 => ![0, 1, 0]
  | .l379 => ![2, 2, -3 - sqrtd]
  | .l368 => ![1, 1, -1]
  | .l478 => ![1, 0, -1]
  | .l456 => ![1, 0, 0]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem exact_incidence : IsIncidenceRealization incident point normal := by
  constructor
  · intro p; cases p <;> decide
  · intro l; cases l <;> decide
  · intro p q; cases p <;> cases q <;> decide
  · intro l m; cases l <;> cases m <;> decide
  · intro p l; cases p <;> cases l <;> decide

private theorem sqrt_five_sq : Real.sqrt 5 * Real.sqrt 5 = (5 : ℝ) := by
  rw [← pow_two]
  exact Real.sq_sqrt (by norm_num)

private noncomputable def toReal : Zsqrtd 5 →+* ℝ :=
  Zsqrtd.lift ⟨Real.sqrt 5, sqrt_five_sq⟩

private theorem toReal_injective : Function.Injective toReal := by
  apply Zsqrtd.lift_injective
  intro n hn
  apply no_rational_root
  refine ⟨((n : ℚ) - 1) / 2, ?_⟩
  have hq : (n : ℚ) ^ 2 = 5 := by
    exact_mod_cast (show n ^ 2 = 5 by simpa [pow_two] using hn.symm)
  linear_combination hq / 4

private theorem mapDot {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (v w : VecOver R) : (f ∘ v) ⬝ᵥ (f ∘ w) = f (v ⬝ᵥ w) := by
  simp [dotProduct, Fin.sum_univ_three]

private theorem mapCross {R K : Type*} [CommRing R] [CommRing K] (f : R →+* K)
    (v w : VecOver R) : (f ∘ v) ×₃ (f ∘ w) = f ∘ (v ×₃ w) := by
  funext i
  fin_cases i <;> simp [cross_apply]

private theorem mapNeZero {R K : Type*} [CommRing R] [CommRing K] {f : R →+* K}
    (hf : Function.Injective f) {v : VecOver R} (hv : v ≠ 0) : f ∘ v ≠ 0 := by
  intro eq
  apply hv
  funext i
  apply hf
  simpa using congrFun eq i

theorem bipartite_real_faithful :
    ∃ w : Point ⊕ Line → VecOver ℝ, IsEmbedding bipartiteGraph w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ bipartiteGraph.Adj a b) := by
  apply incidence_gives_faithful_embedding (point := fun p => toReal ∘ point p)
    (normal := fun l => toReal ∘ normal l)
  refine ⟨fun a => mapNeZero toReal_injective (exact_incidence.point_nonzero a),
    fun l => mapNeZero toReal_injective (exact_incidence.normal_nonzero l), ?_, ?_, ?_⟩
  · intro i j hij
    rw [mapCross]
    exact mapNeZero toReal_injective (exact_incidence.point_distinct i j hij)
  · intro i j hij
    rw [mapCross]
    exact mapNeZero toReal_injective (exact_incidence.normal_distinct i j hij)
  · intro i j
    rw [mapDot, ← toReal.map_zero, toReal_injective.eq_iff]
    exact exact_incidence.exact_incidence i j

private def coords : Vertex → VecOver (Zsqrtd 5)
  | .p1 => point .p1 | .p2 => point .p2 | .p3 => point .p3 | .p4 => point .p4
  | .p5 => point .p5 | .p6 => point .p6 | .p7 => point .p7 | .p8 => point .p8
  | .p9 => point .p9
  | .v159 => ![1, -2, -1]
  | .v258 => ![0, 2, 1]
  | .v379 => ![1 + sqrtd, 1 - sqrtd, -1 - sqrtd]
  | .v478 => ![1 + sqrtd, -2, -2]

/-- Twice the positive form. The factor two keeps the entries integral. -/
private def metric (v : VecOver (Zsqrtd 5)) : VecOver (Zsqrtd 5) :=
  ![(sqrtd - 1) * v 0, 2 * v 1 - 2 * v 2, -(2 * v 1) + 4 * v 2]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
private theorem exact_weighted_edges (a b : Vertex) :
    coords a ⬝ᵥ metric (coords b) = 0 ↔ polarGraph.Adj a b := by
  change _ ↔ adjacent a b
  cases a <;> cases b <;> decide

set_option maxRecDepth 4096 in
private theorem exact_injectivity : RayInjective coords := by
  intro a b
  cases a <;> cases b <;> decide

private theorem exact_nonzero (a : Vertex) : coords a ≠ 0 := by cases a <;> decide

private noncomputable def T (r : ℝ) (v : VecOver ℝ) : VecOver ℝ :=
  ![r * v 0, v 1 - v 2, v 2]

private theorem T_cross (r : ℝ) (u v : VecOver ℝ) :
    T r u ×₃ T r v =
      ![(u ×₃ v) 0, r * (u ×₃ v) 1, r * ((u ×₃ v) 2 + (u ×₃ v) 1)] := by
  funext i
  fin_cases i <;> simp [T, cross_apply] <;> ring

private theorem T_cross_ne {r : ℝ} (hr : r ≠ 0) {u v : VecOver ℝ} (h : u ×₃ v ≠ 0) :
    T r u ×₃ T r v ≠ 0 := by
  rw [T_cross]
  intro eq
  have e0 : (u ×₃ v) 0 = 0 := congrFun eq 0
  have e1 : r * (u ×₃ v) 1 = 0 := congrFun eq 1
  have e2 : r * ((u ×₃ v) 2 + (u ×₃ v) 1) = 0 := congrFun eq 2
  have h1 := (mul_eq_zero.mp e1).resolve_left hr
  have h2 := (mul_eq_zero.mp e2).resolve_left hr
  apply h
  funext i
  fin_cases i
  · exact e0
  · exact h1
  · simpa [h1] using h2

private theorem T_ne {r : ℝ} (hr : r ≠ 0) {u : VecOver ℝ} (h : u ≠ 0) : T r u ≠ 0 := by
  intro eq
  have e0 : r * u 0 = 0 := congrFun eq 0
  have e1 : u 1 - u 2 = 0 := congrFun eq 1
  have e2 : u 2 = 0 := congrFun eq 2
  apply h
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp e0).resolve_left hr
  · simpa [e2] using e1
  · exact e2

private theorem toReal_sqrt : toReal (sqrtd : Zsqrtd 5) = Real.sqrt 5 := by
  simp [toReal, Zsqrtd.sqrtd]

private theorem T_dot (r : ℝ) (hr : 2 * r ^ 2 = Real.sqrt 5 - 1)
    (u v : VecOver (Zsqrtd 5)) :
    2 * ((T r (toReal ∘ u)) ⬝ᵥ (T r (toReal ∘ v))) = toReal (u ⬝ᵥ metric v) := by
  simp only [T, metric, dotProduct, Fin.sum_univ_three, Function.comp_apply, cons_val_zero,
    cons_val_one, vec3_at_two, map_add, map_sub, map_mul, map_neg, map_ofNat, map_one, toReal_sqrt]
  linear_combination toReal (u 0) * toReal (v 0) * hr

theorem polar_real_faithful :
    ∃ w : Vertex → VecOver ℝ, IsEmbedding polarGraph w ∧
      ∀ a b, a ≠ b → (w a ⬝ᵥ w b = 0 ↔ polarGraph.Adj a b) := by
  have h5nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have h5gt : Real.sqrt 5 > 1 := by nlinarith [sqrt_five_sq]
  let r := Real.sqrt ((Real.sqrt 5 - 1) / 2)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hrsq : 2 * r^2 = Real.sqrt 5 - 1 := by
    dsimp only [r]
    rw [Real.sq_sqrt (by linarith)]
    ring
  let w (a : Vertex) := T r (toReal ∘ coords a)
  have hw a b : w a ⬝ᵥ w b = 0 ↔ polarGraph.Adj a b := by
    have h := T_dot r hrsq (coords a) (coords b)
    rw [← exact_weighted_edges a b, ← toReal_injective.eq_iff, toReal.map_zero, ← h]
    simp [w]
  refine ⟨w, ⟨fun a => T_ne (ne_of_gt hrpos) (mapNeZero toReal_injective (exact_nonzero a)), ?_,
    fun a b h => (hw a b).2 h⟩, fun a b _ => hw a b⟩
  intro a b h
  apply T_cross_ne (ne_of_gt hrpos)
  rw [mapCross]
  exact mapNeZero toReal_injective (exact_injectivity a b h)

#print axioms root_of_incidence
#print axioms bipartite_real_faithful
#print axioms bipartite_not_rational
#print axioms polar_real_faithful
#print axioms polar_not_rational

end PerlesOrthogonality
