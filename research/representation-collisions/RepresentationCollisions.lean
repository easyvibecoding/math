import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace RepresentationCollisions

theorem prediction_gap_error_lower_bound (a b p q gap : ℝ) (changeBound : |p - q| ≤ gap) :
    (|a - b| - gap) / 2 ≤ max |p - a| |q - b| := by
  have first := abs_sub_le a p b
  have second := abs_sub_le p q b
  rw [abs_sub_comm a p] at first
  linarith [le_max_left |p - a| |q - b|, le_max_right |p - a| |q - b|]

/-- A readout makes at least half the label-gap error on one member of a feature collision. -/
theorem collision_error_lower_bound {Input Feature : Type*}
    (h : Input → Feature) (g : Feature → ℝ) (label : Input → ℝ)
    {x x' : Input} (same : h x = h x') :
    |label x - label x'| / 2 ≤
      max |g (h x) - label x| |g (h x') - label x'| := by
  have noChange : |g (h x) - g (h x')| ≤ 0 := by rw [same, sub_self, abs_zero]
  simpa using prediction_gap_error_lower_bound (label x) (label x') (g (h x)) (g (h x')) 0 noChange

def BinaryLabel (b : ℝ) : Prop := b = -1 ∨ b = 1

def OnSlice (r u b : ℝ) : Prop := b - r ≤ u ∧ u ≤ b + r

def droppedRepresentation (x : ℝ × ℝ) : ℝ × ℝ := (max 0 (x.1 + 3), 0)

def retainedRepresentation (x : ℝ × ℝ) : ℝ × ℝ :=
  (max 0 (x.1 + 3), max 0 (x.2 + 1))

def droppedPrediction (x : ℝ × ℝ) : ℝ := (droppedRepresentation x).1 - 3

def retainedPrediction (x : ℝ × ℝ) : ℝ := (retainedRepresentation x).2 - 1

noncomputable def signDecision (score : ℝ) : ℝ := if 0 ≤ score then 1 else -1

def HasCrossLabelCollision (h : ℝ × ℝ → ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ u v : ℝ, OnSlice r u (-1) ∧ OnSlice r v 1 ∧ h (u, -1) = h (v, 1)

theorem dropped_feature_eq {r u b : ℝ} (hr : r ≤ 3 / 2)
    (hb : BinaryLabel b) (hu : OnSlice r u b) :
    (droppedRepresentation (u, b)).1 = u + 3 := by
  have lower := hu.1
  have nonnegative : 0 ≤ u + 3 := by
    rcases hb with rfl | rfl <;> linarith
  exact max_eq_right nonnegative

theorem dropped_prediction_eq {r u b : ℝ} (hr : r ≤ 3 / 2)
    (hb : BinaryLabel b) (hu : OnSlice r u b) :
    droppedPrediction (u, b) = u := by
  unfold droppedPrediction
  rw [dropped_feature_eq hr hb hu]
  linarith

/-- Cross-label fibers first occur at radius one, including both closed endpoints. -/
theorem cross_label_collision_iff {r : ℝ} (hr : r ≤ 3 / 2) :
    HasCrossLabelCollision droppedRepresentation r ↔ 1 ≤ r := by
  constructor
  · rintro ⟨u, v, hu, hv, same⟩
    have hfeature := congrArg Prod.fst same
    rw [dropped_feature_eq hr (Or.inl rfl) hu,
      dropped_feature_eq hr (Or.inr rfl) hv] at hfeature
    linarith [hu.2, hv.1]
  · intro threshold
    refine ⟨0, 0, ⟨?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩ <;> linarith

/-- For separated slices the fixed sign readout recovers both classes. -/
theorem near_classifies {r u b : ℝ} (hr : r < 1)
    (hb : BinaryLabel b) (hu : OnSlice r u b) :
    signDecision (droppedPrediction (u, b)) = b := by
  rw [dropped_prediction_eq (by linarith) hb hu]
  rcases hb with rfl | rfl
  · have hnegative : ¬0 ≤ u := by linarith [hu.2]
    simp [signDecision, hnegative]
  · have hnonnegative : 0 ≤ u := by linarith [hu.1]
    simp [signDecision, hnonnegative]

theorem dropped_error_le_radius {r u b : ℝ} (hr : r ≤ 3 / 2)
    (hb : BinaryLabel b) (hu : OnSlice r u b) :
    |droppedPrediction (u, b) - b| ≤ r := by
  rw [dropped_prediction_eq hr hb hu, abs_le]
  exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

theorem dropped_error_attains_radius {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 3 / 2) :
    ∃ u : ℝ, OnSlice r u 1 ∧ |droppedPrediction (u, 1) - 1| = r := by
  have hu : OnSlice r (1 + r) 1 := ⟨by linarith, le_rfl⟩
  refine ⟨1 + r, hu, ?_⟩
  rw [dropped_prediction_eq hr₁ (Or.inr rfl) hu,
    show 1 + r - 1 = r by linarith, abs_of_nonneg hr₀]

/-- Under the inclusive loss rule, a witness exists exactly at or above radius one. -/
theorem fixed_loss_failure_iff {r : ℝ} (hr : r ≤ 3 / 2) :
    (∃ u b : ℝ, BinaryLabel b ∧ OnSlice r u b ∧ 1 ≤ |droppedPrediction (u, b) - b|) ↔
      1 ≤ r := by
  constructor
  · rintro ⟨u, b, hb, hu, failure⟩
    exact failure.trans (dropped_error_le_radius hr hb hu)
  · intro threshold
    obtain ⟨u, hu, error⟩ := dropped_error_attains_radius (by linarith) hr
    exact ⟨u, 1, Or.inr rfl, hu, error ▸ threshold⟩

theorem collision_forces_unit_error {r : ℝ} (hr₀ : 1 ≤ r) (hr₁ : r ≤ 3 / 2)
    (g : ℝ × ℝ → ℝ) :
    ∃ u v : ℝ, OnSlice r u (-1) ∧ OnSlice r v 1 ∧
      1 ≤ max |g (droppedRepresentation (u, -1)) - (-1)|
        |g (droppedRepresentation (v, 1)) - 1| := by
  obtain ⟨u, v, hu, hv, same⟩ := (cross_label_collision_iff hr₁).mpr hr₀
  refine ⟨u, v, hu, hv, ?_⟩
  have bound := collision_error_lower_bound droppedRepresentation g Prod.snd same
  change |(-1 : ℝ) - 1| / 2 ≤ _ at bound
  rw [show |(-1 : ℝ) - 1| / 2 = 1 by norm_num] at bound
  exact bound

theorem retained_prediction_eq {u b : ℝ} (hb : BinaryLabel b) :
    retainedPrediction (u, b) = b := by
  rcases hb with rfl | rfl <;> norm_num [retainedPrediction, retainedRepresentation]

theorem retained_has_no_collision (r : ℝ) :
    ¬HasCrossLabelCollision retainedRepresentation r := by
  rintro ⟨u, v, _, _, same⟩
  have output := congrArg (fun z : ℝ × ℝ => z.2 - 1) same
  change retainedPrediction (u, -1) = retainedPrediction (v, 1) at output
  rw [retained_prediction_eq (Or.inl rfl), retained_prediction_eq (Or.inr rfl)] at output
  norm_num at output

/-- The fixed-correlation constraint bounds the Bayes error on the four uniform score atoms. -/
theorem four_point_bayes_upper_bound (d₁ d₂ d₃ d₄ : ℝ)
    (moment : -2 * d₁ - d₂ + d₃ + 2 * d₄ = 1) :
    1 / 2 - (|d₁| + |d₂| + |d₃| + |d₄|) / 4 ≤ 3 / 8 := by
  linarith [neg_le_abs d₁, neg_le_abs d₂, le_abs_self d₃, le_abs_self d₄,
    abs_nonneg d₂, abs_nonneg d₃]

end RepresentationCollisions

#print axioms RepresentationCollisions.prediction_gap_error_lower_bound
#print axioms RepresentationCollisions.collision_error_lower_bound
#print axioms RepresentationCollisions.cross_label_collision_iff
#print axioms RepresentationCollisions.near_classifies
#print axioms RepresentationCollisions.dropped_error_attains_radius
#print axioms RepresentationCollisions.fixed_loss_failure_iff
#print axioms RepresentationCollisions.collision_forces_unit_error
#print axioms RepresentationCollisions.retained_prediction_eq
#print axioms RepresentationCollisions.retained_has_no_collision
#print axioms RepresentationCollisions.four_point_bayes_upper_bound
