import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-! Exact overlapping literal counts through insertions, deletions, and replacements.
The proof works over any alphabet with decidable equality. -/

namespace RevisionSearch

variable {α : Type*} [DecidableEq α]

/-- Count one occurrence at each matching start, allowing overlap. Patterns
are nonempty in the public update theorem. -/
def count (p : List α) : List α → ℕ
  | [] => 0
  | x :: xs => (if (x :: xs).take p.length = p then 1 else 0) + count p xs

private def starts (p : List α) (right : List α) : List α → ℕ
  | [] => 0
  | x :: xs => (if (x :: (xs ++ right)).take p.length = p then 1 else 0) +
      starts p right xs

private theorem count_append (p left right : List α) :
    count p (left ++ right) = starts p right left + count p right := by
  induction left with
  | nil => simp [starts]
  | cons x xs ih => simp [count, starts, ih, Nat.add_assoc]

private theorem starts_append (p l m r : List α) :
    starts p r (l ++ m) = starts p (m ++ r) l + starts p r m := by
  induction l with
  | nil => simp [starts]
  | cons x xs ih => simp [starts, ih, List.append_assoc, Nat.add_assoc]

private theorem starts_take_eq (p left s t : List α) (r : ℕ)
    (hp : p.length ≤ r + 1) (ht : s.take r = t.take r) :
    starts p s left = starts p t left := by
  induction left with
  | nil => rfl
  | cons x xs ih =>
    have hsmall : p.length - (xs.length + 1) ≤ r := by omega
    have eq : s.take (p.length - (xs.length + 1)) =
        t.take (p.length - (xs.length + 1)) := by
      have h := congrArg (List.take (p.length - (xs.length + 1))) ht
      rwa [List.take_take, List.take_take, Nat.min_eq_left hsmall] at h
    have htake : (x :: (xs ++ s)).take p.length = (x :: (xs ++ t)).take p.length := by
      change ((x :: xs) ++ s).take p.length = ((x :: xs) ++ t).take p.length
      simp only [List.take_append_eq_append_take, List.length_cons, eq]
    simp only [starts, htake, ih]

omit [DecidableEq α] in
def last (r : ℕ) (xs : List α) : List α := (xs.reverse.take r).reverse

omit [DecidableEq α] in
private theorem last_append_of_le (r : ℕ) (a b : List α) (h : r ≤ b.length) :
    last r (a ++ b) = last r b := by
  simp only [last, List.reverse_append, List.take_append_of_le_length
    (show r ≤ b.reverse.length by simpa)]

/-- Replacing a band changes only its padded window count. Padding truncates
at the ends of the file. The balance identity gives safe signed arithmetic. -/
theorem window_balance (p l old new q : List α) (r : ℕ) (hp : p.length ≤ r + 1) :
    count p (l ++ old ++ q) + count p (last r l ++ new ++ q.take r) =
    count p (l ++ new ++ q) + count p (last r l ++ old ++ q.take r) := by
  let left := last r l
  let far := (l.reverse.drop r).reverse
  have decomp : far ++ left = l := by
    have h := congrArg List.reverse (List.take_append_drop r l.reverse)
    simpa only [far, left, last, List.reverse_append, List.reverse_reverse] using h
  have hLeft :
      starts p ((left ++ old) ++ q) far = starts p ((left ++ new) ++ q) far := by
    by_cases hr : r ≤ l.length
    · have hlen : r ≤ left.length := by
        simp [left, last, Nat.min_eq_left hr]
      apply starts_take_eq p far _ _ r hp
      rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hlen,
        List.take_append_of_le_length hlen]
    · have : far = [] := by
        rw [← List.length_eq_zero_iff]
        simp [far]
        omega
      simp [this, starts]
  have hOld := starts_take_eq p (left ++ old) q (q.take r) r hp (by simp [List.take_take])
  have hNew := starts_take_eq p (left ++ new) q (q.take r) r hp (by simp [List.take_take])
  change count p (l ++ old ++ q) + count p (left ++ new ++ q.take r) =
    count p (l ++ new ++ q) + count p (left ++ old ++ q.take r)
  rw [← decomp, List.append_assoc far left old, List.append_assoc far left new,
    List.append_assoc far (left ++ old) q, List.append_assoc far (left ++ new) q,
    count_append p far _, count_append p far _, hLeft]
  simp only [count_append, hOld, hNew]
  omega

/-- The unchanged string after each edit is shared by both versions. -/
structure Edit (α : Type*) where
  old : List α
  new : List α
  gap : List α

def Edit.text (e : Edit α) (after : Bool) : List α := if after then e.new else e.old

def pieces (after : Bool) : List (Edit α) → List α
  | [] => []
  | e :: es => e.text after ++ e.gap ++ pieces after es

def Edit.merge (e next : Edit α) : Edit α :=
  ⟨e.old ++ e.gap ++ next.old, e.new ++ e.gap ++ next.new, next.gap⟩

omit [DecidableEq α] in
private theorem merge_text (e next : Edit α) (after : Bool) :
    (e.merge next).text after = e.text after ++ e.gap ++ next.text after := by
  cases after <;> rfl

def coalesceFrom (r : ℕ) (e : Edit α) : List (Edit α) → List (Edit α)
  | [] => [e]
  | next :: es =>
    if e.gap.length < 2 * r then coalesceFrom r (e.merge next) es
    else e :: coalesceFrom r next es

def coalesce (r : ℕ) : List (Edit α) → List (Edit α)
  | [] => []
  | e :: es => coalesceFrom r e es

def Separated (r : ℕ) : List (Edit α) → Prop
  | [] => True
  | e :: es => (es ≠ [] → 2 * r ≤ e.gap.length) ∧ Separated r es

omit [DecidableEq α] in
private theorem coalesceFrom_pieces (r : ℕ) (after : Bool) (e : Edit α) (es : List (Edit α)) :
    pieces after (coalesceFrom r e es) = pieces after (e :: es) := by
  induction es generalizing e with
  | nil => rfl
  | cons next es ih =>
    simp only [coalesceFrom]
    split
    · rw [ih]
      simp only [pieces, merge_text, show (e.merge next).gap = next.gap from rfl, List.append_assoc]
    · simp only [pieces, ih]

omit [DecidableEq α] in
private theorem coalesceFrom_separated (r : ℕ) (e : Edit α) (es : List (Edit α)) :
    Separated r (coalesceFrom r e es) := by
  induction es generalizing e with
  | nil => simp [coalesceFrom, Separated]
  | cons next es ih =>
    simp only [coalesceFrom]
    split
    · apply ih
    · rename_i h
      exact ⟨fun _ => by omega, ih next⟩

omit [DecidableEq α] in
theorem coalesce_preserves (r : ℕ) (after : Bool) (es : List (Edit α)) :
    pieces after (coalesce r es) = pieces after es ∧ Separated r (coalesce r es) := by
  cases es with
  | nil => exact ⟨rfl, trivial⟩
  | cons e es => exact ⟨coalesceFrom_pieces r after e es, coalesceFrom_separated r e es⟩

/-- Read each changed band and at most r unchanged symbols on each side.
Signed subtraction also permits intermediate counts during batch updates. -/
def delta (p : List α) (r : ℕ) (left : List α) : List (Edit α) → ℤ
  | [] => 0
  | e :: es =>
    let head := last r left
    let tail := e.gap.take r
    (count p (head ++ e.new ++ tail) : ℤ) - count p (head ++ e.old ++ tail) +
      delta p r e.gap es

theorem delta_correct (p : List α) (r : ℕ) (hp : p.length ≤ r + 1)
    (left : List α) (edits : List (Edit α)) (hs : Separated r edits) :
    (count p (left ++ pieces false edits) : ℤ) + delta p r left edits =
      count p (left ++ pieces true edits) := by
  induction edits generalizing left with
  | nil => simp [pieces, delta]
  | cons e es ih =>
    obtain ⟨hgap, hrest⟩ := hs
    have htake : (e.gap ++ pieces false es).take r = e.gap.take r := by
      by_cases he : es = []
      · simp [he, pieces]
      · exact List.take_append_of_le_length (by have := hgap he; omega)
    have hdelta : delta p r (left ++ e.new ++ e.gap) es = delta p r e.gap es := by
      cases es with
      | nil => rfl
      | cons next rest =>
        have hle : r ≤ e.gap.length := by have := hgap (List.cons_ne_nil _ _); omega
        simp only [delta, last_append_of_le r (left ++ e.new) e.gap hle]
    have hwin := window_balance p left e.old e.new (e.gap ++ pieces false es) r hp
    rw [htake] at hwin
    have next := ih (left ++ e.new ++ e.gap) hrest
    rw [hdelta] at next
    simp only [pieces, Edit.text, Bool.false_eq_true, if_false, if_true, delta, List.append_assoc]
      at hwin next ⊢
    omega

def update (p : List α) (r : ℕ) (oldCount : ℤ) (left : List α) (edits : List (Edit α)) : ℤ :=
  oldCount + delta p r left (coalesce r edits)

/-- The whole batch algorithm, including the coalescing policy, equals a full scan. -/
theorem update_eq_full_count (p : List α) (r : ℕ) (hp : p.length ≤ r + 1)
    (left : List α) (edits : List (Edit α)) :
    update p r (count p (left ++ pieces false edits)) left edits =
      count p (left ++ pieces true edits) := by
  obtain ⟨hbefore, hs⟩ := coalesce_preserves r false edits
  obtain ⟨hafter, _⟩ := coalesce_preserves r true edits
  have h := delta_correct p r hp left (coalesce r edits) hs
  simpa [hbefore, hafter, update] using h

/-- All pattern counts share a single radius (the longest length minus one). -/
theorem batch_eq_full_scan (patterns : List (List α)) (r : ℕ)
    (hp : ∀ p ∈ patterns, p.length ≤ r + 1) (left : List α) (edits : List (Edit α)) :
    patterns.map (fun p => update p r (count p (left ++ pieces false edits)) left edits) =
    patterns.map (fun p => (count p (left ++ pieces true edits) : ℤ)) := by
  exact List.map_congr_left (fun p hm => update_eq_full_count p r (hp p hm) left edits)

/-- Falling back to a full scan when it reads fewer symbols preserves
the output of the incremental algorithm. -/
def updateOrScan (p : List α) (r : ℕ) (oldCount : ℤ) (left : List α)
    (edits : List (Edit α)) (localBytes : ℕ) : ℤ :=
  let after := left ++ pieces true edits
  if after.length ≤ localBytes then count p after else update p r oldCount left edits

theorem updateOrScan_eq_full_count (p : List α) (r : ℕ) (hp : p.length ≤ r + 1)
    (left : List α) (edits : List (Edit α)) (localBytes : ℕ) :
    updateOrScan p r (count p (left ++ pieces false edits)) left edits localBytes =
      count p (left ++ pieces true edits) := by
  dsimp only [updateOrScan]
  split
  · rfl
  · exact update_eq_full_count p r hp left edits

private theorem count_of_length_lt (p xs : List α) (h : xs.length < p.length) :
    count p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hn : (x :: xs).take p.length ≠ p := by
      intro eq
      have h' := congrArg List.length eq
      rw [List.length_take, Nat.min_eq_right (Nat.le_of_lt h)] at h'
      omega
    rw [count, if_neg hn, ih (by simp at h; omega), Nat.zero_add]

theorem count_self (p : List α) (hn : p ≠ []) : count p p = 1 := by
  cases p with
  | nil => contradiction
  | cons x xs =>
    rw [count, List.take_length, if_pos rfl, count_of_length_lt _ _ (by simp), Nat.add_zero]

/-- For every length at least two, any smaller radius can miss a deletion. -/
theorem radius_sharp (len r : ℕ) (h : r + 1 < len) :
    ∃ p l old : List Unit, p.length = len ∧ count p (l ++ old) = 1 ∧ count p l = 0 ∧
      count p (last r l ++ old) = 0 ∧ count p (last r l) = 0 := by
  let l := List.replicate (len - 1) ()
  let old := [()]
  let p := l ++ old
  have hlen : p.length = len := by simp [p, l, old]; omega
  have hl : l.length < p.length := by simp [hlen, l]; omega
  have hlast : (last r l).length ≤ r := by simp [last, Nat.min_le_left]
  refine ⟨p, l, old, hlen, count_self p (by simp [p, old]), count_of_length_lt p l hl, ?_, ?_⟩
  · apply count_of_length_lt
    simp only [List.length_append, hlen]
    change (last r l).length + 1 < len
    omega
  · exact count_of_length_lt p (last r l) (by omega)

end RevisionSearch
