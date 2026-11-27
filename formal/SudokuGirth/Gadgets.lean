import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-! Truth, ports, clause signatures, and alternating paths. -/

namespace SudokuGirth

def bit (x : Bool) : Nat := if x then 1 else 0
def ExactOne (x y z : Bool) : Prop := bit x + bit y + bit z = 1

instance (x y z : Bool) : Decidable (ExactOne x y z) :=
  inferInstanceAs (Decidable (bit x + bit y + bit z = 1))

theorem constant_wheel : ∀ t f g h : Bool,
    (ExactOne t f g ∧ ExactOne t f h ∧ ExactOne t g h) ↔
      t = true ∧ f = false ∧ g = false ∧ h = false := by decide

theorem complement_gate : ∀ x y : Bool, ExactOne x y false ↔ y = !x := by decide

def OrConstraints (x y p00 p01 p10 p11 a z : Bool) : Prop :=
  ExactOne p00 p01 a ∧ ExactOne p10 p11 (!a) ∧
  ExactOne p10 p11 (!x) ∧ ExactOne p01 p11 (!y) ∧ ExactOne p00 z false

instance (x y p00 p01 p10 p11 a z : Bool) :
    Decidable (OrConstraints x y p00 p01 p10 p11 a z) := by
  unfold OrConstraints
  infer_instance

theorem or_gate : ∀ x y p00 p01 p10 p11 a z : Bool,
    OrConstraints x y p00 p01 p10 p11 a z ↔
      p00 = (!x && !y) ∧ p01 = (!x && y) ∧ p10 = (x && !y) ∧
      p11 = (x && y) ∧ a = x ∧ z = (x || y) := by
  intro x y p00 p01 p10 p11 a z
  cases x <;> cases y <;> cases p00 <;> cases p01 <;> cases p10 <;> cases p11 <;>
    cases a <;> cases z <;> decide

section Reference

variable {V C : Type*}

def Satisfies (clauses : C → (V → Bool) → Bool) (v : V → Bool) : Prop :=
  ∀ c, clauses c v = true

def Guarded (clauses : C → (V → Bool) → Bool) (w : Bool × (V → Bool)) : Prop :=
  (∀ c, (!w.1 || clauses c w.2) = true) ∧ (∀ i, (w.1 || !w.2 i) = true)

def reference : Bool × (V → Bool) := (false, fun _ => false)

theorem reference_valid (clauses : C → (V → Bool) → Bool) :
    Guarded clauses reference := by
  simp [Guarded, reference]

theorem guarded_other_iff (clauses : C → (V → Bool) → Bool) (w : Bool × (V → Bool)) :
    (Guarded clauses w ∧ w ≠ reference) ↔ w.1 = true ∧ Satisfies clauses w.2 := by
  rcases w with ⟨b, v⟩
  cases b
  · constructor
    · rintro ⟨h, ne⟩
      have hv : v = fun _ => false := by
        funext i
        simpa [Guarded] using h.2 i
      exact False.elim (ne (by rw [hv]; rfl))
    · simp
  · simp [Guarded, reference, Satisfies]

def alternativeModelsEquiv (clauses : C → (V → Bool) → Bool) :
    {w : Bool × (V → Bool) // Guarded clauses w ∧ w ≠ reference} ≃
      {v : V → Bool // Satisfies clauses v} where
  toFun w := ⟨w.val.2, ((guarded_other_iff clauses w.val).mp w.property).2⟩
  invFun v := ⟨(true, v.val), (guarded_other_iff clauses _).mpr ⟨rfl, v.property⟩⟩
  left_inv w := Subtype.ext (Prod.ext
    ((guarded_other_iff clauses w.val).mp w.property).1.symm rfl)
  right_inv _ := rfl

end Reference

abbrev Color := Fin 3

def allColors (a b c : Color) : Prop :=
  a.val + b.val + c.val = 3 ∧ a.val ≠ b.val ∧ a.val ≠ c.val ∧ b.val ≠ c.val

instance (a b c : Color) : Decidable (allColors a b c) := by
  unfold allColors
  infer_instance

theorem allColors_iff : ∀ a b c : Color,
    allColors a b c ↔ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide

def color12 (x : Bool) : Color := if x then 0 else 1
def color23 (x : Bool) : Color := if x then 1 else 2
def color31 (x : Bool) : Color := if x then 2 else 0

theorem hub_choices : ∀ x y z : Bool,
    allColors (color12 x) (color23 y) (color31 z) ↔ x = y ∧ y = z := by decide

@[ext] structure ClauseEdges where
  e1 : Color
  e2 : Color
  e3 : Color
  e4 : Color
  e5 : Color
  e6 : Color
  e7 : Color
  e8 : Color
  deriving DecidableEq

def ValidClause (x y z : Bool) (e : ClauseEdges) : Prop :=
  allColors (color12 x) e.e3 e.e5 ∧ allColors (color12 y) e.e1 e.e6 ∧
  allColors (color12 z) e.e2 e.e7 ∧ allColors 0 e.e4 e.e8 ∧
  allColors 0 e.e4 e.e6 ∧ allColors 1 e.e1 e.e5 ∧
  allColors e.e2 e.e3 e.e8 ∧ allColors 0 1 e.e7

instance (x y z : Bool) (e : ClauseEdges) : Decidable (ValidClause x y z e) := by
  unfold ValidClause
  infer_instance

def clauseEdges (x y : Bool) : ClauseEdges :=
  if x then ⟨0, 0, 1, 1, 2, 2, 2, 2⟩
  else if y then ⟨2, 0, 2, 2, 0, 1, 2, 1⟩
  else ⟨0, 1, 0, 1, 2, 2, 2, 2⟩

theorem clause_signature (x y z : Bool) (e : ClauseEdges) :
    ValidClause x y z e ↔ ExactOne x y z ∧ e = clauseEdges x y := by
  constructor
  · intro h
    rcases h with ⟨l0,l1,l2,l3,r0,r1,r2,r3⟩
    rcases l0 with ⟨l0, _, _, _⟩
    rcases l1 with ⟨l1, _, _, _⟩
    rcases l2 with ⟨l2, _, _, _⟩
    rcases l3 with ⟨l3, _, _, _⟩
    rcases r0 with ⟨r0, _, neq6, _⟩
    rcases r1 with ⟨r1, neq1, _, _⟩
    rcases r2 with ⟨r2, _, _, _⟩
    rcases r3 with ⟨r3, _, _, _⟩
    cases x <;> cases y <;> cases z <;>
      simp [color12, bit, ExactOne] at l0 l1 l2 l3 r0 r1 r2 r3 neq1 neq6 ⊢ <;>
      try omega
    all_goals
      apply ClauseEdges.ext <;> apply Fin.ext <;> simp [clauseEdges] <;> omega
  · rintro ⟨h, rfl⟩
    cases x <;> cases y <;> cases z <;> simp [ExactOne, bit] at h <;> decide

def alternating (start : Bool) : Nat → Bool
  | 0 => start
  | n + 1 => !(alternating start n)

theorem alternating_even (start : Bool) (r : Nat) : alternating start (2 * r) = start := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
    simp [alternating, ih]

def Alternates {n : Nat} (f : Fin (n + 1) → Bool) : Prop :=
  ∀ i : Fin n, f i.succ = !(f i.castSucc)

theorem alternating_unique {n : Nat} (f : Fin (n + 1) → Bool) (h : Alternates f)
    (i : Fin (n + 1)) : f i = alternating (f 0) i.val := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih => simpa [alternating, ih] using h i

theorem odd_path_same_ends {r : Nat} (f : Fin (2 * r + 1) → Bool) (h : Alternates f) :
    f (Fin.last (2 * r)) = f 0 := by
  simpa [alternating_even] using alternating_unique f h (Fin.last (2 * r))

def alternatingEquiv (n : Nat) : {f : Fin (n + 1) → Bool // Alternates f} ≃ Bool where
  toFun f := f.val 0
  invFun b := ⟨fun i => alternating b i.val, fun _ => rfl⟩
  left_inv f := Subtype.ext (funext fun i => (alternating_unique f.val f.property i).symm)
  right_inv _ := rfl

section Formula

variable {V C : Type*}

def TripleModels (F : C → Fin 3 → V) (a : V → Bool) : Prop :=
  ∀ j, ExactOne (a (F j 0)) (a (F j 1)) (a (F j 2))

/- Each clause has an original and a mirrored copy. Their boundary colors are read
   from a common assignment. The theorem certifies that neither copy adds choices. -/
def ClauseNetwork (F : C → Fin 3 → V) :=
  { x : (V → Bool) × (C → Bool → ClauseEdges) //
    ∀ j mirror, ValidClause (x.1 (F j 0)) (x.1 (F j 1)) (x.1 (F j 2)) (x.2 j mirror) }

def clauseNetworkEquiv (F : C → Fin 3 → V) :
    ClauseNetwork F ≃ {a : V → Bool // TripleModels F a} where
  toFun x := ⟨x.val.1, fun j => ((clause_signature _ _ _ _).mp (x.property j false)).1⟩
  invFun a := ⟨(a.val, fun j _ => clauseEdges (a.val (F j 0)) (a.val (F j 1))),
    fun j _ => (clause_signature _ _ _ _).mpr ⟨a.property j, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · rfl
    · change (fun j (_ : Bool) => clauseEdges (x.val.1 (F j 0)) (x.val.1 (F j 1))) = x.val.2
      funext j mirror
      exact ((clause_signature _ _ _ _).mp (x.property j mirror)).2.symm
  right_inv _ := rfl

end Formula

end SudokuGirth
