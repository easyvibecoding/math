import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

namespace CorridorMerge

noncomputable section

theorem complete_square (a f s c g u v x : ℝ) (pivot : s + c + g ≠ 0) :
    a*u^2 + f*v^2 + s*x^2 + c*(u-x)^2 + g*(x-v)^2 =
      (s+c+g)*(x - (c*u+g*v)/(s+c+g))^2
      + (a+c*s/(s+c+g))*u^2
      + (f+g*s/(s+c+g))*v^2
      + (c*g/(s+c+g))*(u-v)^2 := by
  field_simp [pivot]
  ring

theorem nonnegative_descriptor (a f s c g : ℝ)
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hs : 0 < s) (hc : 0 ≤ c) (hg : 0 ≤ g) :
    0 ≤ a+c*s/(s+c+g) ∧ 0 ≤ f+g*s/(s+c+g) ∧ 0 ≤ c*g/(s+c+g) := by
  constructor
  · positivity
  constructor <;> positivity

theorem zero_conductance (a s g : ℝ) :
    (0 : ℝ)*g/(s+0+g) = 0 ∧ a+0*s/(s+0+g) = a := by simp

structure Descriptor where
  leftGround : ℝ
  rightGround : ℝ
  conductance : ℝ
  leftNonnegative : 0 ≤ leftGround
  rightNonnegative : 0 ≤ rightGround
  conductanceNonnegative : 0 ≤ conductance

def Descriptor.energy (d : Descriptor) (u v : ℝ) : ℝ :=
  d.leftGround * u^2 + d.rightGround * v^2 + d.conductance * (u-v)^2

private def junctionShunt (l r : Descriptor) (ground : ℝ) : ℝ :=
  l.rightGround + r.leftGround + ground

private def pivot (l r : Descriptor) (ground : ℝ) : ℝ :=
  junctionShunt l r ground + l.conductance + r.conductance

private theorem shunt_positive (l r : Descriptor) (ground : ℝ) (hp : 0 < ground) :
    0 < junctionShunt l r ground := by
  unfold junctionShunt
  linarith [l.rightNonnegative, r.leftNonnegative]

private theorem pivot_positive (l r : Descriptor) (ground : ℝ) (hp : 0 < ground) :
    0 < pivot l r ground := by
  unfold pivot
  linarith [shunt_positive l r ground hp, l.conductanceNonnegative, r.conductanceNonnegative]

def joinDescriptor (l r : Descriptor) (ground : ℝ) (hp : 0 < ground) : Descriptor := by
  let h := nonnegative_descriptor l.leftGround r.rightGround
    (junctionShunt l r ground) l.conductance r.conductance
    l.leftNonnegative r.rightNonnegative (shunt_positive l r ground hp)
    l.conductanceNonnegative r.conductanceNonnegative
  exact ⟨l.leftGround + l.conductance * junctionShunt l r ground / pivot l r ground,
    r.rightGround + r.conductance * junctionShunt l r ground / pivot l r ground,
    l.conductance * r.conductance / pivot l r ground, h.1, h.2.1, h.2.2⟩

private def junctionVoltage (l r : Descriptor) (ground u v : ℝ) : ℝ :=
  (l.conductance * u + r.conductance * v) / pivot l r ground

private theorem junction_energy (l r : Descriptor) (ground u v z : ℝ) (hp : 0 < ground) :
    l.energy u z + r.energy z v + ground*z^2 =
      pivot l r ground * (z - junctionVoltage l r ground u v)^2
        + (joinDescriptor l r ground hp).energy u v := by
  have eq := complete_square l.leftGround r.rightGround (junctionShunt l r ground)
    l.conductance r.conductance u v z (ne_of_gt (pivot_positive l r ground hp))
  unfold Descriptor.energy joinDescriptor junctionVoltage at *
  unfold pivot junctionShunt at *
  linear_combination eq

inductive Corridor where
  | edge (weight : ℝ) (nonnegative : 0 ≤ weight)
  | join (left right : Corridor) (ground : ℝ) (positive : 0 < ground)

def Corridor.interior : Corridor → Type
  | .edge _ _ => Unit
  | .join l r _ _ => ℝ × l.interior × r.interior

def Corridor.energy : (corridor : Corridor) → ℝ → ℝ → corridor.interior → ℝ
  | .edge weight _, u, v, _ => weight * (u-v)^2
  | .join l r ground _, u, v, (middle, wl, wr) =>
    l.energy u middle wl + r.energy middle v wr + ground * middle^2

def Corridor.response : Corridor → Descriptor
  | .edge w hw => ⟨0, 0, w, le_rfl, le_rfl, hw⟩
  | .join l r ground hp => joinDescriptor l.response r.response ground hp

/-- The response of an arbitrarily parenthesized corridor attains the minimum
of its full energy over all interior voltages, including when edges are open. -/
theorem Corridor.response_minimizes (corridor : Corridor) (u v : ℝ) :
    (∀ state, corridor.response.energy u v ≤ corridor.energy u v state) ∧
      ∃ state, corridor.energy u v state = corridor.response.energy u v := by
  induction corridor generalizing u v with
  | edge weight nonnegative =>
    refine ⟨fun _ => ?_, ⟨(), ?_⟩⟩ <;> simp [Corridor.response, Corridor.energy, Descriptor.energy]
  | join left right ground positive ihLeft ihRight =>
    let l := left.response
    let r := right.response
    refine ⟨?_, ?_⟩
    · rintro ⟨z, wl, wr⟩
      change (joinDescriptor l r ground positive).energy u v ≤
        left.energy u z wl + right.energy z v wr + ground * z^2
      calc
        _ ≤ pivot l r ground * (z - junctionVoltage l r ground u v)^2 +
              (joinDescriptor l r ground positive).energy u v :=
          le_add_of_nonneg_left (mul_nonneg (pivot_positive l r ground positive).le (sq_nonneg _))
        _ = l.energy u z + r.energy z v + ground * z^2 :=
          (junction_energy l r ground u v z positive).symm
        _ ≤ _ := add_le_add_right
          (add_le_add ((ihLeft u z).1 wl) ((ihRight z v).1 wr)) _
    · let z := junctionVoltage l r ground u v
      obtain ⟨wl, hl⟩ := (ihLeft u z).2
      obtain ⟨wr, hr⟩ := (ihRight z v).2
      refine ⟨⟨z, wl, wr⟩, ?_⟩
      change left.energy u z wl + right.energy z v wr + ground * z^2 =
        (joinDescriptor l r ground positive).energy u v
      rw [hl, hr]
      simpa [z] using junction_energy l r ground u v z positive

open scoped BigOperators in
/-- Any update supported on the touched terminal rows has rank at most the number
of distinct touched terminals. -/
theorem rank_le_touched_terminals {ι : Type*} [Fintype ι]
    (update : Matrix ι ι ℝ) (terminals : Finset ι)
    (support : ∀ i, i ∉ terminals → ∀ j, update i j = 0) :
    update.rank ≤ terminals.card := by
  classical
  let inclusion : Matrix ι {i // i ∈ terminals} ℝ :=
    fun i t => if (t : ι) = i then 1 else 0
  let retained : Matrix {i // i ∈ terminals} ι ℝ := fun t j => update t j
  have factorization : update = inclusion * retained := by
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi : i ∈ terminals
    · let t : {i // i ∈ terminals} := ⟨i, hi⟩
      have eq : ∀ x : {i // i ∈ terminals}, (x : ι) = i ↔ x = t := by
        intro x
        exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
      simp [inclusion, retained, eq, t]
    · have ne : ∀ t : {i // i ∈ terminals}, (t : ι) ≠ i :=
        fun t eq => hi (eq ▸ t.property)
      simp [inclusion, retained, ne, support i hi j]
  rw [factorization]
  exact (Matrix.rank_mul_le_left inclusion retained).trans (by simpa using inclusion.rank_le_card_width)

end

end CorridorMerge

#print axioms CorridorMerge.complete_square
#print axioms CorridorMerge.nonnegative_descriptor
#print axioms CorridorMerge.zero_conductance
#print axioms CorridorMerge.Corridor.response_minimizes
#print axioms CorridorMerge.rank_le_touched_terminals
