import OrthogonalChain

namespace DegreeFourCells

open Matrix OrthogonalEmbeddability
open OrthogonalChain (Pin)
open scoped Matrix

/-- Reserve one neighbor for every marked port on a point and one for
the designated point on the connectivity ray. -/
def pointBudget {P L Port : Type*} [DecidableEq P] [Fintype L] [Fintype Port]
    (rows : L → List P) (pins : Port × Pin → P) (anchor p : P) : ℕ :=
  (Finset.univ.filter fun l => p ∈ rows l).card +
    (Finset.univ.filter fun a => pins a = p).card + if p = anchor then 1 else 0

/-- Matching slots may arrive from any cells. Repeated targets can only
decrease the count of actual neighbors. -/
theorem degree_bound_of_slots {V S : Type*} [DecidableEq V]
    (internal : Finset V) (slots : Finset S) (connector : S → V) (rail : Finset V)
    (h : internal.card + slots.card + rail.card ≤ 4) :
    (internal ∪ slots.image connector ∪ rail).card ≤ 4 := by
  have used := Finset.card_image_le (s := slots) (f := connector)
  have first := Finset.card_union_le internal (slots.image connector)
  have second := Finset.card_union_le (internal ∪ slots.image connector) rail
  omega

inductive MultiplicationPoint
  | a | b | c | i | j | k | x | y | z
  deriving DecidableEq, Fintype

inductive MultiplicationLine
  | a | b | c | reference | value
  deriving DecidableEq, Fintype

def multiplicationRows : MultiplicationLine → List MultiplicationPoint
  | .a => [.b, .c, .i, .x]
  | .b => [.c, .a, .j, .y]
  | .c => [.b, .a, .k, .z]
  | .reference => [.i, .j, .k]
  | .value => [.x, .y, .z]

def multiplicationPort (a : Fin 3 × Pin) : MultiplicationPoint :=
  match a.2 with
  | .zero => ![.b, .c, .b] a.1
  | .infinity => ![.c, .a, .a] a.1
  | .one => ![.i, .j, .k] a.1
  | .value => ![.x, .y, .z] a.1

theorem multiplication_point_bound (p : MultiplicationPoint) :
    pointBudget multiplicationRows multiplicationPort .x p ≤ 4 := by
  cases p <;> decide

theorem multiplication_line_bound (l : MultiplicationLine) :
    (multiplicationRows l).length ≤ 4 := by
  cases l <;> decide

def multiplicationPoint {K : Type*} [Field K] (x y : K) : MultiplicationPoint → VecOver K
  | .a => ![1, 0, 0]
  | .b => ![0, 1, 0]
  | .c => ![0, 0, 1]
  | .i => ![0, 1, 1]
  | .j => ![1, 0, 1]
  | .k => ![1, -1, 0]
  | .x => ![0, 1, x]
  | .y => ![y, 0, 1]
  | .z => ![x * y, -1, 0]

def multiplicationNormal {K : Type*} [Field K] (x y : K) : MultiplicationLine → VecOver K
  | .a => ![1, 0, 0]
  | .b => ![0, 1, 0]
  | .c => ![0, 0, 1]
  | .reference => ![1, 1, -1]
  | .value => ![1, x * y, -y]

def multiplicationIncidence (p : MultiplicationPoint) (l : MultiplicationLine) : Prop :=
  p ∈ multiplicationRows l

instance (p : MultiplicationPoint) (l : MultiplicationLine) :
    Decidable (multiplicationIncidence p l) :=
  inferInstanceAs (Decidable (p ∈ multiplicationRows l))

@[local simp] private theorem vec3_last {K : Type*} (x y z : K) :
    (![x, y, z] : Fin 3 → K) 2 = z := rfl

private theorem multiplication_dot_eq {K : Type*} [Field K] {x y : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x * y ≠ 1)
    (p : MultiplicationPoint) (l : MultiplicationLine) :
    multiplicationPoint x y p ⬝ᵥ multiplicationNormal x y l = 0 ↔
      multiplicationIncidence p l := by
  have hx_sub : 1 + -x ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hx1.symm
  have hy_sub : 1 + -y ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hy1.symm
  have hz_sub : 1 + -(x * y) ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hxy.symm
  have variable_ref : x * y + -y ≠ 0 := by
    rw [show x * y + -y = (x - 1) * y by ring]
    exact mul_ne_zero (sub_ne_zero.mpr hx1) hy0
  have hy_ref : y + -1 ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hy1
  have hz_ref : x * y + -1 ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr hxy
  cases p <;> cases l <;>
    simp [multiplicationPoint, multiplicationNormal, multiplicationIncidence, multiplicationRows,
      dotProduct, Fin.sum_univ_three, Matrix.cons_val, hx0, hx_sub, hy0, hy_sub, hz_sub,
      variable_ref, hy_ref, hz_ref, sub_eq_add_neg]

/-- The multiplication chart realizes exactly the prescribed table. Both
input scalars may lie strictly between zero and one. -/
theorem multiplication_exact {K : Type*} [Field K] {x y : K}
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hy0 : y ≠ 0) (hy1 : y ≠ 1) (hxy : x * y ≠ 1) :
    IsIncidenceRealization multiplicationIncidence
      (multiplicationPoint x y) (multiplicationNormal x y) := by
  have exacts := multiplication_dot_eq hx0 hx1 hy0 hy1 hxy
  have p0 (p : MultiplicationPoint) : multiplicationPoint x y p ≠ 0 := by
    have witness : ∀ p, ∃ l, ¬ multiplicationIncidence p l := by decide
    obtain ⟨l, hl⟩ := witness p
    intro eq
    exact hl ((exacts p l).mp (by simp [eq]))
  have l0 (l : MultiplicationLine) : multiplicationNormal x y l ≠ 0 := by
    have witness : ∀ l, ∃ p, ¬ multiplicationIncidence p l := by decide
    obtain ⟨p, hp⟩ := witness l
    intro eq
    exact hp ((exacts p l).mp (by simp [eq]))
  refine ⟨p0, l0, ?_, ?_, exacts⟩
  · intro p q ne para
    have witness : ∀ p q : MultiplicationPoint, p ≠ q →
        ∃ l, multiplicationIncidence p l ∧ ¬ multiplicationIncidence q l := by decide
    obtain ⟨l, hp, hq⟩ := witness p q ne
    obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (p0 p)).mp para
    apply hq
    apply (exacts q l).mp
    rw [eq, smul_dotProduct, (exacts p l).mpr hp, smul_zero]
  · intro l m ne para
    have witness : ∀ l m : MultiplicationLine, l ≠ m →
        ∃ p, multiplicationIncidence p l ∧ ¬ multiplicationIncidence p m := by decide
    obtain ⟨p, hl, hm⟩ := witness l m ne
    obtain ⟨a, eq⟩ := (cross_zero_iff_multiple (l0 l)).mp para
    apply hm
    apply (exacts p m).mp
    rw [eq, dotProduct_smul, (exacts p l).mpr hl, smul_zero]

inductive ConstantPoint
  | o | e | n | i | j | d | t | b
  deriving DecidableEq, Fintype

inductive ConstantLine
  | base | left | horizon | vertical | horizontal | slope | output
  deriving DecidableEq, Fintype

def constantRows : ConstantLine → List ConstantPoint
  | .base => [.o, .e, .i, .b]
  | .left => [.o, .n, .j]
  | .horizon => [.e, .n, .d]
  | .vertical => [.i, .n, .t]
  | .horizontal => [.j, .e, .t]
  | .slope => [.i, .j, .d]
  | .output => [.t, .d, .b]

def constantPort : Unit × Pin → ConstantPoint
  | (_, .zero) => .o
  | (_, .infinity) => .e
  | (_, .one) => .i
  | (_, .value) => .b

theorem constant_point_bound (p : ConstantPoint) :
    pointBudget constantRows constantPort .b p ≤ 4 := by
  cases p <;> decide

theorem constant_line_bound (l : ConstantLine) : (constantRows l).length ≤ 4 := by
  cases l <;> decide

abbrev CopyPoint := (Fin 3 × Pin) ⊕ Unit
abbrev CopyLine := Fin 3 ⊕ Pin

def copyPort (p : Fin 3 × Pin) : CopyPoint := .inl p

def copyRows : CopyLine → List CopyPoint
  | .inl i => [.inl (i, .zero), .inl (i, .infinity), .inl (i, .one), .inl (i, .value)]
  | .inr a => [.inr (), .inl (0, a), .inl (1, a), .inl (2, a)]

theorem copy_point_bound (p : CopyPoint) :
    pointBudget copyRows copyPort (.inl (0, .zero)) p ≤ 4 := by
  rcases p with ⟨i, a⟩ | c
  · fin_cases i <;> cases a <;> decide
  · cases c
    decide

theorem copy_line_bound (l : CopyLine) : (copyRows l).length ≤ 4 := by
  rcases l with i | a
  · fin_cases i <;> decide
  · cases a <;> decide

private def copyPoint (s : ℚ) : CopyPoint → VecOver ℚ
  | .inr _ => ![0, 0, 1]
  | .inl (j, a) =>
    match a with
    | .zero => ![1, 0, j.val]
    | .infinity => ![0, 1, j.val]
    | .one => ![1, 1, 2 * j.val]
    | .value => ![1, s, j.val * (1 + s)]

private def copyNormal (s : ℚ) : CopyLine → VecOver ℚ
  | .inl j => ![-(j.val : ℚ), -(j.val : ℚ), 1]
  | .inr .zero => ![0, 1, 0]
  | .inr .infinity => ![1, 0, 0]
  | .inr .one => ![1, -1, 0]
  | .inr .value => ![s, -1, 0]

/-- The calibrated copy coordinates give the exact incidence table, also
when the scalar is strictly between zero and one. -/
theorem copy_exact_incidence {s : ℚ} (hs : 0 < s) (h1 : s ≠ 1)
    (p : CopyPoint) (l : CopyLine) :
    copyPoint s p ⬝ᵥ copyNormal s l = 0 ↔ p ∈ copyRows l := by
  rcases p with ⟨i, a⟩ | c <;> rcases l with j | b
  · fin_cases i <;> fin_cases j <;> cases a <;>
      norm_num [copyPoint, copyNormal, copyRows, dotProduct, Fin.sum_univ_three, Matrix.cons_val] <;>
      linarith
  · have pin : (Sum.inl (i, a) : CopyPoint) ∈ copyRows (.inr b) ↔ a = b := by
      fin_cases i <;> simp [copyRows]
    have above : s + -1 ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h1
    have below : 1 + -s ≠ 0 := by simpa [sub_eq_add_neg] using sub_ne_zero.mpr h1.symm
    rw [pin]
    cases a <;> cases b <;>
      norm_num [copyPoint, copyNormal, dotProduct, Fin.sum_univ_three, Matrix.cons_val,
        hs.ne', above, below] <;> decide
  · cases c
    simp [copyPoint, copyNormal, copyRows, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
  · cases c
    cases b <;> simp [copyPoint, copyNormal, copyRows, dotProduct, Fin.sum_univ_three, Matrix.cons_val]

inductive ConnectorPoint
  | terminal (side : Bool) (a : Pin)
  | middle (a : Pin)
  | center (side : Bool)
  deriving DecidableEq, Fintype

inductive ConnectorLine
  | carrier
  | channel (side : Bool) (a : Pin)
  deriving DecidableEq, Fintype

def connectorRows : ConnectorLine → List ConnectorPoint
  | .carrier => [.middle .zero, .middle .infinity, .middle .one, .middle .value]
  | .channel side a => [.terminal side a, .middle a, .center side]

private def connectorIncidence (p : ConnectorPoint) (l : ConnectorLine) : Prop :=
  p ∈ connectorRows l

instance (p : ConnectorPoint) (l : ConnectorLine) : Decidable (connectorIncidence p l) :=
  inferInstanceAs (Decidable (p ∈ connectorRows l))

theorem connector_line_bound (l : ConnectorLine) : (connectorRows l).length ≤ 4 := by
  cases l <;> norm_num [connectorRows]

theorem connector_point_bound (p : ConnectorPoint) :
    (Finset.univ.filter (connectorIncidence p)).card ≤ 4 := by
  rcases p with ⟨side, a⟩ | a | side
  · cases side <;> cases a <;> decide
  · cases a <;> decide
  · cases side <;> decide

theorem connector_terminal_bound (side : Bool) (a : Pin) :
    (Finset.univ.filter (connectorIncidence (.terminal side a))).card ≤ 1 := by
  cases side <;> cases a <;> decide

end DegreeFourCells
