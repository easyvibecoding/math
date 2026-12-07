import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourTriangleChart

private def assignments : List (List Nat) := do
  let a ← List.range 3
  let b ← List.range 3
  let c ← List.range 3
  let d ← List.range 3
  pure [a, b, c, d]

private def capacities (row : List Nat) : Bool :=
  let counts := (List.range 3).map fun k => (row.filter (· == k)).length
  decide (counts.count 1 = 2 ∧ counts.count 2 = 1)

private def canonical (row : List Nat) : Bool :=
  decide ((row.filter (· == 0)).length = 2 ∧
    (row.takeWhile (· != 1)).length < (row.takeWhile (· != 2)).length)

theorem attachmentCounts :
    (assignments.filter capacities).length = 36 ∧
    ((assignments.filter capacities).filter canonical).length = 6 ∧
    ((assignments.filter capacities).filter canonical).length * 3^3 = 162 ∧
    ((assignments.filter capacities).filter canonical).length * 4^3 = 384 := by
  decide

private theorem positiveFactor {a b : ℝ} (h : 0 < a*b) (hb : 0 ≤ b) : 0 < a := by
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hb)) h

theorem lowerLeftPreventsChartFlip {x y p q a b c : ℝ}
    (hx : x < 0) (hy : y < 0) (hp : 0 < p) (hq : 0 < q)
    (atPQ : 1 ≤ a*x + b*y + c)
    (atPY : 1 ≤ b*p + c) (atQZ : 1 ≤ a*q + c) :
    1 ≤ c := by
  by_contra! h
  have ha : 0 < a := positiveFactor (by linarith) hq.le
  have hb : 0 < b := positiveFactor (by linarith) hp.le
  linarith [mul_neg_of_pos_of_neg ha hx, mul_neg_of_pos_of_neg hb hy]

theorem rechartAxis (c a s t : ℝ)
    (origin : c < 0) (hs : 0 < c+a*s) (ht : 0 < c+a*t) (hst : s < t) :
    -s/(c+a*s) < -t/(c+a*t) ∧ (0 < t → -t/(c+a*t) < 0) := by
  have delta : -t/(c+a*t) - (-s/(c+a*s)) =
      (-c)*(t-s)/((c+a*s)*(c+a*t)) := by
    field_simp [hs.ne', ht.ne']
    ring
  have growth : 0 < -t/(c+a*t) - (-s/(c+a*s)) := by
    rw [delta]
    exact div_pos (mul_pos (neg_pos.mpr origin) (sub_pos.mpr hst)) (mul_pos hs ht)
  exact ⟨sub_pos.mp growth, fun h => div_neg_of_neg_of_pos (neg_neg_of_pos h) ht⟩

theorem commonSignPreservesOppositeSides (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (-x/a)*(-y/b) < 0 ↔ x*y < 0 := by
  rw [div_mul_div_comm, neg_mul_neg, div_lt_iff₀ (mul_pos ha hb), zero_mul]

#print axioms attachmentCounts
#print axioms lowerLeftPreventsChartFlip
#print axioms rechartAxis
#print axioms commonSignPreservesOppositeSides

end RankFourTriangleChart
