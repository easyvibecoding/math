import WidthTwoReLU

namespace SyntheticAxis

open WidthTwoReLU

def preLayer : AffineLayer := ⟨1, 0, 0, 0, 3, 1⟩
def exitLayer : AffineLayer := ⟨1, 0, 0, 0, 0, -1⟩
def suffixLayer : AffineLayer := ⟨1, 2, 0, 0, -3, 1⟩

def score (u : ℝ) : ℝ :=
  ([preLayer, exitLayer, suffixLayer].foldl (fun q layer => layer.eval q) (u, 0)).1

private theorem score_eq_relu (u : ℝ) (h : 0 < u + 3) : score u = relu u := by
  have preActive : AllActive (u, 0) [preLayer] := by
    simpa [AllActive, preLayer, AffineLayer.affine] using le_of_lt h
  have preState : [preLayer].foldl (fun q layer => layer.affine q) (u, 0) =
      (u + 3, 1) := by
    simp [preLayer, AffineLayer.affine]
  have firstCoordinate : (exitLayer.eval (u + 3, 1)).1 = u + 3 := by
    simp [exitLayer, AffineLayer.eval, AffineLayer.affine, relu, max_eq_right (le_of_lt h)]
  have axis := affineLayer_eval_on_axis (p := (u + 3, 1)) (A := exitLayer)
    (Or.inr (by norm_num [exitLayer, AffineLayer.affine]))
  have secondCoordinate : (exitLayer.eval (u + 3, 1)).2 = 0 := by
    rcases axis with hx | hy
    · rw [firstCoordinate] at hx
      exact (ne_of_gt h hx).elim
    · exact hy
  have exitState : exitLayer.eval (u + 3, 1) = (u + 3, 0) :=
    Prod.ext firstCoordinate secondCoordinate
  unfold score
  change (([preLayer] ++ exitLayer :: [suffixLayer]).foldl
    (fun q layer => layer.eval q) (u, 0)).1 = relu u
  rw [run_through_first_exit (u, 0) [preLayer] [suffixLayer] exitLayer preActive,
      preState, exitState]
  simp [suffixLayer, AffineLayer.eval, AffineLayer.affine]

/-- The first output reaches zero on the closed input slice exactly at radius one or above. -/
theorem zero_reachable_iff (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 3 / 2) :
    (∃ u : ℝ, 1 - r ≤ u ∧ u ≤ 1 + r ∧ score u = 0) ↔ 1 ≤ r := by
  constructor
  · rintro ⟨u, hu, _, hz⟩
    rw [score_eq_relu u (by linarith)] at hz
    have bound : u ≤ relu u := le_max_right 0 u
    linarith
  · intro hr
    refine ⟨0, by linarith, add_nonneg zero_le_one h0, ?_⟩
    rw [score_eq_relu 0 (by norm_num)]
    simp [relu]

end SyntheticAxis
