import Init.Data.Vector.OfFn
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/-! Exact cardinalities of windowed equijoins. A cut is the rank of an event
boundary in its sorted stream. Equal keys are drawn from a finite dictionary. -/

namespace WindowJoins
open Finset
open scoped BigOperators

variable {Key : Type*} [Fintype Key] [DecidableEq Key]

def pairs (a b : ℕ → Key) (s t : Finset ℕ) : ℕ :=
  ∑ i ∈ s, ∑ j ∈ t, if a i = b j then 1 else 0

def frequency (a : ℕ → Key) (s : Finset ℕ) (key : Key) : ℕ :=
  ∑ i ∈ s, if a i = key then 1 else 0

theorem frequency_dot_eq_pairs (a b : ℕ → Key) (s t : Finset ℕ) :
    (∑ key, frequency a s key * frequency b t key) = pairs a b s t := by
  unfold frequency pairs
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_eq_single (a i)]
  · simp [eq_comm]
  · intro k _ hne
    simp [Ne.symm hne]
  · simp

def rectangle (weight : ℕ → ℕ → ℕ) (loA hiA loB hiB : ℕ) : ℕ :=
  ∑ i ∈ Ico loA hiA, ∑ j ∈ Ico loB hiB, weight i j

private theorem sum_bins (f cut : ℕ → ℕ) (hm : Monotone cut)
    (l r : ℕ) (hlr : l ≤ r) :
    (∑ i ∈ Ico l r, ∑ j ∈ Ico (cut i) (cut (i + 1)), f j) =
      ∑ j ∈ Ico (cut l) (cut r), f j := by
  induction r, hlr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [Finset.sum_Ico_succ_top hr, ih,
      Finset.sum_Ico_consecutive _ (hm hr) (hm (Nat.le_succ r))]

theorem rectangle_bins (weight : ℕ → ℕ → ℕ)
    (cutA cutB : ℕ → ℕ) (hA : Monotone cutA) (hB : Monotone cutB)
    {l r u v : ℕ} (hlr : l ≤ r) (huv : u ≤ v) :
    rectangle (fun i j => rectangle weight (cutA i) (cutA (i + 1))
      (cutB j) (cutB (j + 1))) l r u v =
      rectangle weight (cutA l) (cutA r) (cutB u) (cutB v) := by
  unfold rectangle
  calc
    _ = ∑ i ∈ Ico l r, ∑ x ∈ Ico (cutA i) (cutA (i + 1)),
          ∑ j ∈ Ico u v, ∑ y ∈ Ico (cutB j) (cutB (j + 1)), weight x y := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      exact Finset.sum_comm
    _ = ∑ i ∈ Ico l r, ∑ x ∈ Ico (cutA i) (cutA (i + 1)),
          ∑ y ∈ Ico (cutB u) (cutB v), weight x y := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun x _ => ?_))
      exact sum_bins (weight x) cutB hB u v huv
    _ = _ := sum_bins _ cutA hA l r hlr

def cells (a b : ℕ → Key) (cutA cutB : ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ key, frequency a (Ico (cutA i) (cutA (i + 1))) key *
    frequency b (Ico (cutB j) (cutB (j + 1))) key

def rectPrefix (weight : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ := rectangle weight 0 i 0 j

/-- The row scan used to build the table. -/
def rowPrefix (weight : ℕ → ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => rowPrefix weight i j + weight i j

/-- The column scan of the row-prefix table. Each recurrence can be tabulated. -/
def scan (weight : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, j => scan weight i j + rowPrefix weight i j

private theorem rowPrefix_eq (w : ℕ → ℕ → ℕ) (i j : ℕ) :
    rowPrefix w i j = ∑ k ∈ Ico 0 j, w i k := by
  induction j with
  | zero => simp [rowPrefix]
  | succ j ih =>
    rw [rowPrefix, ih, Finset.sum_Ico_succ_top (Nat.zero_le j)]

theorem scan_eq_prefix (w : ℕ → ℕ → ℕ) (i j : ℕ) : scan w i j = rectPrefix w i j := by
  unfold rectPrefix rectangle
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    rw [scan, ih, rowPrefix_eq, Finset.sum_Ico_succ_top (Nat.zero_le i)]

/-- Add before subtracting so that every intermediate value is a natural number. -/
def query (p : ℕ → ℕ → ℕ) (l r u v : ℕ) : ℕ :=
  p r v + p l u - (p l v + p r u)

theorem query_prefix_eq_rectangle (w : ℕ → ℕ → ℕ)
    {l r u v : ℕ} (hlr : l ≤ r) (huv : u ≤ v) :
    query (rectPrefix w) l r u v = rectangle w l r u v := by
  have splitA (j : ℕ) :
      rectPrefix w l j + rectangle w l r 0 j = rectPrefix w r j :=
    Finset.sum_Ico_consecutive _ (Nat.zero_le l) hlr
  have splitB (a b : ℕ) :
      rectangle w a b 0 u + rectangle w a b u v = rectangle w a b 0 v := by
    unfold rectangle
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ =>
      Finset.sum_Ico_consecutive _ (Nat.zero_le u) huv)
  unfold query
  have h1 := splitA v
  have h2 := splitA u
  have h3 := splitB l r
  omega

/-- The executable four-lookup query returns the exact number of matching
record pairs, with multiplicity, for every pair of legal cut intervals. -/
theorem scan_query_eq_pairs (a b : ℕ → Key)
    (cutA cutB : ℕ → ℕ) (hA : Monotone cutA) (hB : Monotone cutB)
    {l r u v : ℕ} (hlr : l ≤ r) (huv : u ≤ v) :
    query (scan (cells a b cutA cutB)) l r u v =
      pairs a b (Ico (cutA l) (cutA r)) (Ico (cutB u) (cutB v)) := by
  simp only [query, scan_eq_prefix]
  change query (rectPrefix (cells a b cutA cutB)) l r u v = _
  rw [query_prefix_eq_rectangle _ hlr huv]
  unfold cells
  simp_rw [frequency_dot_eq_pairs, pairs]
  exact rectangle_bins _ cutA cutB hA hB hlr huv

/-- The finite table stores one entry per pair of boundary indices. -/
def table (weight : ℕ → ℕ → ℕ) (rows cols : ℕ) : Vector (Vector ℕ cols) rows :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => scan weight i j))

def tableQuery {rows cols : ℕ} (p : Vector (Vector ℕ cols) rows) (l r : Fin rows)
    (u v : Fin cols) : ℕ :=
  p[r.val][v.val] + p[l.val][u.val] - (p[l.val][v.val] + p[r.val][u.val])

theorem tableQuery_eq_pairs (a b : ℕ → Key) (cutA cutB : ℕ → ℕ)
    (hA : Monotone cutA) (hB : Monotone cutB) {rows cols : ℕ}
    (l r : Fin rows) (u v : Fin cols) (hlr : l.val ≤ r.val) (huv : u.val ≤ v.val) :
    tableQuery (table (cells a b cutA cutB) rows cols) l r u v =
      pairs a b (Ico (cutA l) (cutA r)) (Ico (cutB u) (cutB v)) := by
  simpa only [tableQuery, table, Vector.getElem_ofFn, Fin.cast_mk, query]
    using scan_query_eq_pairs a b cutA cutB hA hB hlr huv

/-- Dropping keys absent on either side of a bucket pair gives the same
count. This permits a sparse outer product by key. -/
theorem sparse_cells_eq (a b : ℕ → Key) (s t : Finset ℕ) :
    (∑ k ∈ univ.filter (fun k => frequency a s k ≠ 0 ∧ frequency b t k ≠ 0),
      frequency a s k * frequency b t k) = pairs a b s t := by
  rw [← frequency_dot_eq_pairs]
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ hk
  simp only [mem_filter, mem_univ, true_and, not_and_or, not_not] at hk
  rcases hk with zero | zero <;> simp [zero]

omit [Fintype Key] in
theorem pairs_le_cartesian (a b : ℕ → Key) (s t : Finset ℕ) :
    pairs a b s t ≤ s.card * t.card := by
  unfold pairs
  calc
    _ ≤ ∑ _ ∈ s, ∑ _ ∈ t, (1 : ℕ) := by
      exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => by split <;> omega))
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype Key] in
theorem pairs_insert_left (a b : ℕ → Key) (s t : Finset ℕ) (i : ℕ) (h : i ∉ s) :
    pairs a b (insert i s) t = pairs a b s t + frequency b t (a i) := by
  simp [pairs, frequency, h, add_comm, eq_comm]

omit [Fintype Key] in
theorem pairs_insert_right (a b : ℕ → Key) (s t : Finset ℕ) (j : ℕ) (h : j ∉ t) :
    pairs a b s (insert j t) = pairs a b s t + frequency a s (b j) := by
  unfold pairs frequency
  simp only [Finset.sum_insert h, Finset.sum_add_distrib]
  exact Nat.add_comm _ _

/-- Reference rank computation on the first n records of a sorted stream. -/
def rankBefore (time : ℕ → ℕ) (cut : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if time n < cut then n + 1 else rankBefore time cut n

theorem rankBefore_le (time : ℕ → ℕ) (cut n : ℕ) : rankBefore time cut n ≤ n := by
  induction n with
  | zero => simp [rankBefore]
  | succ n ih => unfold rankBefore; split <;> omega

theorem rankBefore_monotone (time : ℕ → ℕ) (n : ℕ) :
    Monotone (fun cut => rankBefore time cut n) := by
  intro a b hab
  induction n with
  | zero => simp [rankBefore]
  | succ n ih =>
    change rankBefore time a (n + 1) ≤ rankBefore time b (n + 1)
    by_cases hb : time n < b
    · have eq : rankBefore time b (n + 1) = n + 1 := by simp [rankBefore, hb]
      rw [eq]
      exact rankBefore_le _ _ _
    · have ha : ¬time n < a := by omega
      simp only [rankBefore, if_neg ha, if_neg hb]
      exact ih

theorem rankBefore_spec (time : ℕ → ℕ) (sorted : Monotone time) (cut n i : ℕ)
    (valid : i < n) : i < rankBefore time cut n ↔ time i < cut := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hit : time n < cut
    · have hi : time i ≤ time n := sorted (by omega)
      rw [rankBefore, if_pos hit]
      omega
    · rw [rankBefore, if_neg hit]
      by_cases hin : i < n
      · exact ih hin
      · have hi : i = n := by omega
        subst i
        have := rankBefore_le time cut n
        omega

/-- A sorted timestamp stream maps every time window to its rank interval,
including repeated timestamps at either boundary. -/
theorem rank_window_iff (time : ℕ → ℕ) (rank : ℕ → ℕ) (n i lo hi : ℕ)
    (valid : i < n) (rank_spec : ∀ t j, j < n → (j < rank t ↔ time j < t)) :
    (rank lo ≤ i ∧ i < rank hi) ↔ (lo ≤ time i ∧ time i < hi) := by
  rw [← not_lt, rank_spec lo i valid, not_lt, rank_spec hi i valid]

end WindowJoins
