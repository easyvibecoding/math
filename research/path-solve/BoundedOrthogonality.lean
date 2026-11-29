import OrthogonalGuards
import ProjectiveChart
import SparseEditReduction

namespace BoundedOrthogonality

open OrthogonalEmbeddability OrthogonalGuards ProjectiveArithmetic Matrix
open scoped Matrix

/-- Explicit vertex enumerations keep the graph construction executable. -/
class Listing (V : Type*) [Fintype V] where
  items : List V
  complete : ∀ v : V, v ∈ items
  length : items.length = Fintype.card V

instance (n : ℕ) : Listing (Fin n) where
  items := List.finRange n
  complete := List.mem_finRange
  length := by simp

instance {U V : Type*} [Fintype U] [Fintype V] [Listing U] [Listing V] : Listing (U ⊕ V) where
  items := (Listing.items (V := U)).map Sum.inl ++ (Listing.items (V := V)).map Sum.inr
  complete := by
    rintro (u | v)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨u, Listing.complete u, rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, Listing.complete v, rfl⟩)
  length := by simp [Listing.length]

private theorem cross_length {U V : Type*} (xs : List U) (ys : List V) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]

instance {U V : Type*} [Fintype U] [Fintype V] [Listing U] [Listing V] : Listing (U × V) where
  items := (Listing.items (V := U)).flatMap (fun x => (Listing.items (V := V)).map (fun y => (x,y)))
  complete := by
    rintro ⟨u,v⟩
    exact List.mem_flatMap.mpr ⟨u, Listing.complete u, List.mem_map.mpr ⟨v, Listing.complete v, rfl⟩⟩
  length := by rw [cross_length, Listing.length, Listing.length, Fintype.card_prod]

structure Atom (N : Type*) where
  op : Operation
  x : Option N
  y : Option N
  z : Option N

def scalar {N : Type*} (x : N → ℝ) : Option N → ℝ
  | none => 1
  | some v => x v

def Satisfies {N : Type*} (x : N → ℝ) (a : Atom N) : Prop :=
  Holds a.op (scalar x a.x) (scalar x a.y) (scalar x a.z)

abbrev Core (N A : Type*) := Fin 3 ⊕ (Bool ⊕ (N ⊕ (A × (Fin 3 ⊕ Fin 4))))
abbrev Guard (N : Type*) := Fin 4 ⊕ N
/-- Packaging the private vertices keeps the interface independent of the
nested sum used to construct a particular guard. -/
structure Interior where
  vertex : (Bool × Bool) ⊕ Vertices 19

def interiorEquiv : Interior ≃ (Bool × Bool) ⊕ Vertices 19 where
  toFun := Interior.vertex
  invFun := Interior.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance : Fintype Interior := Fintype.ofEquiv _ interiorEquiv.symm

instance : DecidableEq Interior :=
  letI := @Sum.instDecidableEq (Bool × Bool) (Vertices 19) inferInstance
    (OrthogonalGuards.instDecidableEqVertices 19)
  fun ⟨x⟩ ⟨y⟩ => decidable_of_iff (x = y) (by simp)
abbrev Vertex (N A : Type*) := Core N A ⊕ (Guard N × Interior)

variable {N A : Type*}

abbrev axis (k : Fin 3) : Core N A := .inl k
abbrev xUnit : Core N A := .inr (.inl false)
abbrev yUnit : Core N A := .inr (.inl true)
abbrev valueVertex (v : N) : Core N A := .inr (.inr (.inl v))
abbrev pointSlot (a : A) (k : Fin 3) : Core N A := .inr (.inr (.inr (a, .inl k)))
abbrev lineSlot (a : A) (k : Fin 4) : Core N A := .inr (.inr (.inr (a, .inr k)))

def reference : Option N → Core N A
  | none => xUnit
  | some v => valueVertex v

def atomPoint (f : A → Atom N) (a : A) : Point → Core N A
  | .x => reference (f a).x
  | .y => reference (f a).y
  | .z => reference (f a).z
  | .i => xUnit
  | .j => yUnit
  | .east => axis 0
  | .north => axis 1
  | .direction => pointSlot a 0
  | .diagonal => pointSlot a 1
  | .middle => pointSlot a 2

def atomLine (a : A) : Line → Core N A
  | .infinity => axis 2
  | .vertical => axis 0
  | .first => lineSlot a 0
  | .second => lineSlot a 1
  | .third => lineSlot a 2
  | .fourth => lineSlot a 3

def frameEdges : List (Core N A × Core N A) :=
  [(axis 0, axis 1), (axis 0, axis 2), (axis 1, axis 2), (xUnit, axis 1), (yUnit, axis 0)]

def ends (g : Guard N) (b : Bool) : Core N A :=
  match g with
  | .inl i =>
    if b then axis (![0,2,1,2] i)
    else if i.val < 2 then xUnit else yUnit
  | .inr v => if b then axis 0 else valueVertex v

private theorem guard_ends_ne (g : Guard N) : (ends g false : Core N A) ≠ ends g true := by
  rcases g with i | v
  · fin_cases i <;> simp [ends, cons_val]
  · simp [ends]

def guardVertex (g : Guard N) : Vertices 20 → Vertex N A
  | .inl b => .inl (ends g b)
  | .inr s => .inr (g, ⟨s⟩)

private theorem guard_injective (g : Guard N) : Function.Injective (guardVertex (A := A) g) := by
  rintro (a | v) (b | w) eq
  · by_contra ne
    have he := Sum.inl.inj eq
    cases a <;> cases b
    · exact ne rfl
    · exact guard_ends_ne g he
    · exact guard_ends_ne g he.symm
    · exact ne rfl
  · exact Sum.noConfusion eq
  · exact Sum.noConfusion eq
  · exact congrArg (fun i : Interior => Sum.inr i.vertex) (Prod.mk.inj (Sum.inr.inj eq)).2

def coreEdges [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) : List (Core N A × Core N A) :=
  frameEdges ++ (Listing.items (V := N)).map (fun v => (valueVertex v, axis 1)) ++
    (Listing.items (V := A)).flatMap (fun a =>
      (incidences (f a).op).map (fun (p,l) => (atomPoint f a p, atomLine a l)))

def edgeList [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) : List (Vertex N A × Vertex N A) :=
  (coreEdges f).map (fun (u,v) => (.inl u, .inl v)) ++
    (Listing.items (V := (Guard N))).flatMap (fun g =>
      (OrthogonalGuards.edges 20).map (fun (u,v) => (guardVertex g u, guardVertex g v)))

def ofEdgeList {V : Type*} (e : List (V × V)) : SimpleGraph V where
  Adj i j := i ≠ j ∧ ((i, j) ∈ e ∨ (j, i) ∈ e)
  symm := fun _ _ h => ⟨h.1.symm, h.2.symm⟩
  loopless := fun _ h => h.1 rfl

def graph [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) : SimpleGraph (Vertex N A) :=
  ofEdgeList (edgeList f)

private theorem atom_ends_ne {f : A → Atom N} {a : A} {p : Point} {l : Line}
    (h : (p,l) ∈ incidences (f a).op) : atomPoint f a p ≠ atomLine a l := by
  generalize (f a).op = op at h
  cases op <;> simp [incidences] at h
  · rcases h with h | h | h <;> rcases h with ⟨rfl,rfl⟩
    all_goals simp [atomPoint, atomLine, reference] <;> (split <;> simp)
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
    all_goals simp [atomPoint, atomLine, reference] <;> (split <;> simp)
  · rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rcases h with ⟨rfl,rfl⟩
    all_goals simp [atomPoint, atomLine, reference] <;> (split <;> simp)

private theorem core_edge_ne [Fintype N] [Fintype A] [Listing N] [Listing A] {f : A → Atom N} {u v : Core N A}
    (h : (u,v) ∈ coreEdges f) : u ≠ v := by
  simp only [coreEdges, List.mem_append, List.mem_map, List.mem_flatMap, Listing.complete, true_and] at h
  rcases h with (h | ⟨w, eq⟩) | ⟨a, ⟨⟨p,l⟩, h, eq⟩⟩
  · simp [frameEdges] at h
    rcases h with eq | eq | eq | eq | eq <;> rcases eq with ⟨rfl,rfl⟩ <;> simp
  · cases eq
    exact Sum.inr_ne_inl
  · cases eq
    exact atom_ends_ne h

private theorem core_adj [Fintype N] [Fintype A] [Listing N] [Listing A] {f : A → Atom N} {u v : Core N A}
    (h : (u,v) ∈ coreEdges f) : (graph f).Adj (.inl u) (.inl v) :=
  ⟨fun eq => core_edge_ne h (Sum.inl.inj eq), Or.inl
    (List.mem_append_left _ (List.mem_map.mpr ⟨(u,v), h, rfl⟩))⟩

private theorem guard_adj [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) (g : Guard N)
    {u v : Vertices 20} (h : (u,v) ∈ OrthogonalGuards.edges 20) :
    (graph f).Adj (guardVertex g u) (guardVertex g v) :=
  ⟨fun eq => edges_ne 20 u v h (guard_injective g eq), Or.inl (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨g, Listing.complete _,
      List.mem_map.mpr ⟨(u,v), h, rfl⟩⟩))⟩

private theorem frame_edge [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) {u v : Core N A}
    (h : (u,v) ∈ frameEdges) : (u,v) ∈ coreEdges f :=
  List.mem_append_left _ (List.mem_append_left _ h)

private theorem axis_edge [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) (v : N) :
    (valueVertex v, axis 1) ∈ coreEdges f :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
    ⟨v, Listing.complete _, rfl⟩))

private theorem atom_edge [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) (a : A) {p : Point} {l : Line}
    (h : (p,l) ∈ incidences (f a).op) : (atomPoint f a p, atomLine a l) ∈ coreEdges f :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, Listing.complete _,
    List.mem_map.mpr ⟨(p,l), h, rfl⟩⟩)

theorem sound [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N)
    (h : SparseEditReduction.HasOrthogonalVectors (graph f)) :
    ∃ x : N → ℝ, ∀ a, Satisfies x (f a) := by
  obtain ⟨v, uv, orth⟩ := h
  let w (u : Core N A) := v (.inl u)
  have unit (u : Core N A) : UnitVector (w u) := uv _
  have cdot {u t : Core N A} (e : (u,t) ∈ coreEdges f) : w u ⬝ᵥ w t = 0 :=
    orth _ _ (core_adj e)
  have frame {u t : Core N A} (e : (u,t) ∈ frameEdges) : w u ⬝ᵥ w t = 0 :=
    cdot (frame_edge f e)
  have ab : w (axis 0) ⬝ᵥ w (axis 1) = 0 := frame (by simp [frameEdges])
  have ac : w (axis 0) ⬝ᵥ w (axis 2) = 0 := frame (by simp [frameEdges])
  have bc : w (axis 1) ⬝ᵥ w (axis 2) = 0 := frame (by simp [frameEdges])
  have rows (i j : Fin 3) : w (axis i) ⬝ᵥ w (axis j) = if i = j then 1 else 0 := by
    fin_cases i <;> fin_cases j <;>
      first | exact unit _ | exact ab | exact ac | exact bc |
        exact (dotProduct_comm ..).trans ab | exact (dotProduct_comm ..).trans ac |
        exact (dotProduct_comm ..).trans bc
  have separate (g : Guard N) : w (ends g false) ×₃ w (ends g true) ≠ 0 :=
    terminals_distinct (v := v ∘ guardVertex g)
      ⟨fun i => uv _, fun i j e => orth _ _ (guard_adj f g e)⟩
  obtain ⟨c⟩ := chart_exists (w ∘ axis) (w xUnit) (w yUnit) rows
    (frame (by simp [frameEdges])) (frame (by simp [frameEdges]))
    (separate (.inl 0)) (separate (.inl 1)) (separate (.inl 2)) (separate (.inl 3))
  let x (n : N) := c.value (w (valueVertex n))
  have x_ref (r : Option N) : SameRay (c.point (w (reference r))) (number (scalar x r)) := by
    rcases r with _ | n
    · exact c.unitX
    · exact c.read _ (cdot (axis_edge f n)) (separate (.inr n))
  refine ⟨x, ?_⟩
  intro a
  let p (j : Fin 3) := c.point (w (pointSlot a j))
  let l (j : Fin 4) := c.normal (w (lineSlot a j))
  have hp (i : Fin 3) : p i ≠ 0 := c.point_ne _ (unit _).ne_zero
  have hl (i : Fin 4) : l i ≠ 0 := c.normal_ne _ (unit _).ne_zero
  have pr (b : Point) : SameRay (c.point (w (atomPoint f a b)))
      (points (scalar x (f a).x) (scalar x (f a).y) (scalar x (f a).z) p b) := by
    cases b
    · exact x_ref (f a).x
    · exact x_ref (f a).y
    · exact x_ref (f a).z
    · exact c.unitX
    · exact c.unitY
    · exact c.east_point
    · exact c.north_point
    all_goals exact ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩
  have lr (b : Line) : SameRay (c.normal (w (atomLine a b))) (lines l b) := by
    cases b
    · exact c.origin_line
    · exact c.east_line
    all_goals exact ⟨1, one_ne_zero, (one_smul ℝ _).symm⟩
  apply ProjectiveArithmetic.sound hp hl
  intro b d e
  apply (lr d).dot_right.mp
  apply (pr b).dot_left.mp
  rw [c.preserves]
  exact cdot (atom_edge f a e)

@[local simp] theorem bounded_vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

private noncomputable def axes : Fin 3 → Vec := ![east, north, origin]

private theorem axes_ne (k : Fin 3) : axes k ≠ 0 := by
  fin_cases k
  · exact nonzero_of_coord 0 (by norm_num [axes, east])
  · exact nonzero_of_coord 1 (by norm_num [axes, north])
  · exact nonzero_of_coord 2 (by norm_num [axes, origin])

private theorem normalized_axis (k : Fin 3) : normalize (axes k) = axes k := by
  have u : axes k ⬝ᵥ axes k = 1 := by
    fin_cases k <;> norm_num [axes, east, north, origin, vec3_dotProduct, cons_val]
  simp [OrthogonalGuards.normalize, u]

private theorem overlap_le {p q : Vec} (hp : p ≠ 0)
    (bound : (p ⬝ᵥ q)^2 ≤ (20 / 22 : ℝ)^2 * (p ⬝ᵥ p)) :
    |normalize p ⬝ᵥ q| ≤ (20 / 22 : ℝ) := by
  have nonneg : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun k _ => mul_self_nonneg (p k)
  have pos := lt_of_le_of_ne nonneg (Ne.symm (dotProduct_self_eq_zero.not.mpr hp))
  have sq := Real.sq_sqrt nonneg
  have square : (normalize p ⬝ᵥ q)^2 ≤ (20 / 22 : ℝ)^2 := by
    simp only [OrthogonalGuards.normalize, smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul, div_pow, sq]
    exact (div_le_iff₀ pos).2 (by simpa only [div_pow] using bound)
  exact abs_le_of_sq_le_sq square (by norm_num)

private theorem number_ne (x : ℝ) : number x ≠ 0 := nonzero_of_coord 2 (by norm_num [number])
private theorem height_ne : height ≠ 0 := nonzero_of_coord 2 (by norm_num [height])

private theorem number_overlap {x : ℝ} (bound : |x| ≤ 2) :
    |normalize (number x) ⬝ᵥ east| ≤ (20 / 22 : ℝ) := by
  apply overlap_le (number_ne x)
  have x2 : x^2 ≤ 4 := by
    rw [← sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr bound) (show 0 ≤ 2 + |x| by positivity)]
  norm_num [number, east, vec3_dotProduct]
  nlinarith

theorem complete [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) {x : N → ℝ}
    (satisfies : ∀ a, Satisfies x (f a)) (bound : ∀ n, |x n| ≤ 2) :
    SparseEditReduction.HasOrthogonalVectors (graph f) := by
  classical
  choose p l hp hl inc using fun a => ProjectiveArithmetic.complete (satisfies a)
  let raw : Core N A → Vec
    | .inl k => axes k
    | .inr (.inl false) => number 1
    | .inr (.inl true) => height
    | .inr (.inr (.inl v)) => number (x v)
    | .inr (.inr (.inr (a, .inl k))) => p a k
    | .inr (.inr (.inr (a, .inr k))) => l a k
  let base (v : Core N A) := normalize (raw v)
  have nz (v : Core N A) : raw v ≠ 0 := by
    rcases v with k | (b | (v | ⟨a, i | j⟩))
    · exact axes_ne k
    · cases b
      · exact number_ne 1
      · exact height_ne
    · exact number_ne (x v)
    · exact hp a i
    · exact hl a j
  have refer (r : Option N) : raw (reference r) = number (scalar x r) := by
    cases r <;> rfl
  have pval (a : A) (b : Point) : raw (atomPoint f a b) =
      points (scalar x (f a).x) (scalar x (f a).y) (scalar x (f a).z) (p a) b := by
    cases b <;> first | rfl | apply refer
  have lval (a : A) (b : Line) : raw (atomLine a b) = lines (l a) b := by cases b <;> rfl
  have core {u v} (h : (u,v) ∈ coreEdges f) : base u ⬝ᵥ base v = 0 := by
    apply normalize_dot
    simp only [coreEdges, List.mem_append, List.mem_map, List.mem_flatMap, Listing.complete, true_and] at h
    rcases h with (h | ⟨w,eq⟩) | ⟨a, ⟨⟨b,d⟩, be, eq⟩⟩
    · simp [frameEdges] at h
      rcases h with eq | eq | eq | eq | eq <;> rcases eq with ⟨rfl,rfl⟩ <;>
        norm_num [raw, axes, east, north, origin, number, height, vec3_dotProduct, cons_val]
    · cases eq
      simp [raw, axes, north, number, vec3_dotProduct]
    · cases eq
      rw [pval, lval]
      exact inc a b d be
  have guard_bound (g : Guard N) :
      |base (ends g false) ⬝ᵥ base (ends g true)| ≤ (20 / 22 : ℝ) := by
    rcases g with k | n
    · fin_cases k
      · change |normalize (number 1) ⬝ᵥ normalize (axes 0)| ≤ _
        rw [normalized_axis]
        exact number_overlap (by norm_num)
      · change |normalize (number 1) ⬝ᵥ normalize (axes 2)| ≤ _
        rw [normalized_axis]
        apply overlap_le (number_ne 1)
        norm_num [number, axes, origin, vec3_dotProduct]
      · change |normalize height ⬝ᵥ normalize (axes 1)| ≤ _
        rw [normalized_axis]
        apply overlap_le height_ne
        norm_num [height, axes, north, vec3_dotProduct]
      · change |normalize height ⬝ᵥ normalize (axes 2)| ≤ _
        rw [normalized_axis]
        apply overlap_le height_ne
        norm_num [height, axes, origin, vec3_dotProduct]
    · change |normalize (number (x n)) ⬝ᵥ normalize (axes 0)| ≤ _
      rw [normalized_axis]
      exact number_overlap (bound n)
  have witnesses (g : Guard N) := OrthogonalGuards.extend (k := 20)
    (normalize_unit (nz (ends g false))) (normalize_unit (nz (ends g true)))
    (by have h := guard_bound g
        norm_num at h ⊢
        exact h)
  choose w hw wf wt using witnesses
  let v : Vertex N A → Vec
    | .inl u => base u
    | .inr (g,s) => w g (.inr s.vertex)
  have match_guard (g : Guard N) (u : Vertices 20) : v (guardVertex g u) = w g u := by
    rcases u with b | s
    · cases b
      · exact (wf g).symm
      · exact (wt g).symm
    · rfl
  refine ⟨v, ?_, ?_⟩
  · rintro (u | ⟨g,s⟩)
    · exact normalize_unit (nz u)
    · exact (hw g).unit (.inr s.vertex)
  · have listed {i j} (h : (i,j) ∈ edgeList f) : v i ⬝ᵥ v j = 0 := by
      simp only [edgeList, List.mem_append, List.mem_map, List.mem_flatMap, Listing.complete, true_and] at h
      rcases h with ⟨⟨u,t⟩, e, eq⟩ | ⟨g, ⟨⟨u,t⟩, e, eq⟩⟩
      · cases eq
        exact core e
      · cases eq
        rw [match_guard, match_guard]
        exact (hw g).orthogonal u t e
    intro i j hj
    rcases hj.2 with e | e
    · exact listed e
    · rw [dotProduct_comm]
      exact listed e

private theorem list_flatMap_length_le {α β : Type*} (xs : List α) (f : α → List β)
    (b : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ b) : (xs.flatMap f).length ≤ b * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    exact Nat.add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy]))) |>.trans_eq (Nat.add_comm ..)

theorem size [Fintype N] [Fintype A] [Listing N] [Listing A] (f : A → Atom N) :
    Fintype.card (Vertex N A) = 485 + 121 * Fintype.card N + 7 * Fintype.card A ∧
    (edgeList f).length ≤ 809 + 202 * Fintype.card N + 15 * Fintype.card A := by
  have interior : Fintype.card Interior = 120 := by
    rw [Fintype.card_congr interiorEquiv, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, OrthogonalGuards.vertex_count]
  have boundAtoms := list_flatMap_length_le (Listing.items (V := A))
    (fun a => (incidences (f a).op).map (fun (p,l) => (atomPoint f a p, atomLine (N := N) a l))) 15
    (fun a _ => by
      simp only [List.length_map]
      cases (f a).op <;> decide)
  have boundGuards := list_flatMap_length_le (Listing.items (V := (Guard N)))
    (fun g => (OrthogonalGuards.edges 20).map (fun (u,v) => (guardVertex (A := A) g u, guardVertex (A := A) g v)))
    201 (fun _ _ => by simp [OrthogonalGuards.edge_count])
  constructor
  · simp only [Vertex, Core, Guard, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, interior]
    omega
  · simp only [edgeList, coreEdges, List.length_append, List.length_map, frameEdges, List.length_cons,
      List.length_nil, Listing.length, Guard, Fintype.card_sum, Fintype.card_fin]
    simp only [Listing.length, Guard, Fintype.card_sum,
      Fintype.card_fin] at boundAtoms boundGuards
    omega

end BoundedOrthogonality
