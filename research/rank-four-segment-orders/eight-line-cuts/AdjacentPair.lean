import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourAdjacentPair

noncomputable def line (a r t x : ℝ) : ℝ :=
  t * (x - a) / (r - a)

theorem bothLinesMeet (a d r t : ℝ) (ha : r ≠ a) (hd : r ≠ d) :
    line a r t r = t ∧ line d r t r = t := by
  constructor
  · unfold line
    field_simp [sub_ne_zero.mpr ha]
  · unfold line
    field_simp [sub_ne_zero.mpr hd]

theorem separatedSlopes (a d r t : ℝ) (ha : r ≠ a) (hd : r ≠ d)
    (had : a ≠ d) (ht : t ≠ 0) :
    t / (r-a) ≠ t / (r-d) := by
  intro h
  apply had
  suffices t * (r-d) = t * (r-a) by
    have := mul_left_cancel₀ ht this
    linarith
  rwa [div_eq_div_iff (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hd)] at h

theorem otherSupportContact (d r t : ℝ) (h : r-d ≠ 0) (h' : r-d+t ≠ 0) :
    let c := (r-d+t*d)/(r-d+t)
    c + line d r t c = 1 ∧ c - 1 = t*(d-1)/(r-d+t) := by
  dsimp [line]
  constructor <;> field_simp [h, h'] <;> ring

theorem endpointSideSign (d r t : ℝ) (h : |t| < |r-d|) :
    0 < t*(d-1)/(r-d+t) ↔ 0 < t*(d-1)/(r-d) := by
  rcases lt_trichotomy (r-d) 0 with neg | eq | pos
  · have h' : r-d+t < 0 := by
      rw [abs_of_neg neg] at h
      linarith [le_abs_self t]
    constructor
    · intro hx
      rcases div_pos_iff.mp hx with hpos | hneg
      · linarith [hpos.2]
      · exact div_pos_of_neg_of_neg hneg.1 neg
    · intro hx
      rcases div_pos_iff.mp hx with hpos | hneg
      · linarith [hpos.2]
      · exact div_pos_of_neg_of_neg hneg.1 h'
  · rw [eq, abs_zero] at h
    exact False.elim ((not_lt_of_ge (abs_nonneg t)) h)
  · have h' : 0 < r-d+t := by
      rw [abs_of_pos pos] at h
      linarith [neg_abs_le t]
    rw [div_pos_iff, div_pos_iff]
    simp [h', pos, not_lt_of_gt h', not_lt_of_gt pos]

def onSide (upper : Bool) (u x : ℝ) : Prop :=
  if upper then u < x else x < u

theorem bothRemoteSingletons (u : ℝ) (pAbove qAbove : Bool) :
    ∃ a d r : ℝ, onSide pAbove u a ∧ onSide qAbove u d ∧
      0 < a*r ∧ 0 < (d-1)*(r-1) := by
  cases pAbove <;> cases qAbove
  · refine ⟨min u 0-1, min u 1-1, -1, ?_, ?_, ?_, ?_⟩
    · simp only [onSide, Bool.false_eq_true, if_false]
      linarith [min_le_left u (0:ℝ)]
    · simp only [onSide, Bool.false_eq_true, if_false]
      linarith [min_le_left u (1:ℝ)]
    · exact mul_pos_of_neg_of_neg (by linarith [min_le_right u (0:ℝ)]) (by norm_num)
    · exact mul_pos_of_neg_of_neg (by linarith [min_le_right u (1:ℝ)]) (by norm_num)
  · by_cases hu : 0 < u
    · refine ⟨u/2, max u 1+1, 2, ?_, ?_, ?_, ?_⟩
      · simpa [onSide] using (show u/2 < u by linarith)
      · simpa [onSide] using (show u < max u 1+1 by linarith [le_max_left u (1:ℝ)])
      · exact mul_pos (by linarith) (by norm_num)
      · exact mul_pos (by linarith [le_max_right u (1:ℝ)]) (by norm_num)
    · refine ⟨u-1, (u+1)/2, -1, ?_, ?_, ?_, ?_⟩
      · simp [onSide]
      · simpa [onSide] using (show u < (u+1)/2 by linarith)
      · exact mul_pos_of_neg_of_neg (by linarith) (by norm_num)
      · exact mul_pos_of_neg_of_neg (by linarith) (by norm_num)
  · refine ⟨max u 0+1, min u 1-1, 1/2, ?_, ?_, ?_, ?_⟩
    · simpa [onSide] using (show u < max u 0+1 by linarith [le_max_left u (0:ℝ)])
    · simpa [onSide] using (show min u 1-1 < u by linarith [min_le_left u (1:ℝ)])
    · exact mul_pos (by linarith [le_max_right u (0:ℝ)]) (by norm_num)
    · exact mul_pos_of_neg_of_neg (by linarith [min_le_right u (1:ℝ)]) (by norm_num)
  · refine ⟨max u 0+1, max u 1+1, 2, ?_, ?_, ?_, ?_⟩
    · simpa [onSide] using (show u < max u 0+1 by linarith [le_max_left u (0:ℝ)])
    · simpa [onSide] using (show u < max u 1+1 by linarith [le_max_left u (1:ℝ)])
    · exact mul_pos (by linarith [le_max_right u (0:ℝ)]) (by norm_num)
    · exact mul_pos (by linarith [le_max_right u (1:ℝ)]) (by norm_num)

theorem separatedRemoteWindows (a d r : ℝ) (ha : a < 0) (hd : 1 < d) :
    ¬ (0 < a*r ∧ 0 < (d-1)*(r-1)) := by
  rintro ⟨hl, hh⟩
  have hr : r < 0 := by
    rcases mul_pos_iff.mp hl with h | h
    · linarith [h.1]
    · exact h.2
  rcases mul_pos_iff.mp hh with h | h
  · linarith [h.2]
  · linarith [h.1]

#print axioms bothLinesMeet
#print axioms separatedSlopes
#print axioms otherSupportContact
#print axioms endpointSideSign
#print axioms bothRemoteSingletons
#print axioms separatedRemoteWindows

end RankFourAdjacentPair
