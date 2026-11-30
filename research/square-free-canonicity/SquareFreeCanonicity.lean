import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.List
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The column-wise maximum for the graph gadget and its square-free geometry. -/

namespace SquareFreeCanonicity

inductive Vertex (m n : ℕ)
  | root | rowHub | colHub
  | leaf (i : Fin m) | row (i : Fin m) | col (j : Fin n)
  | cell (i : Fin m) (j : Fin n)
  deriving DecidableEq, Fintype

open Vertex

abbrev Input (m n : ℕ) := Fin m → Fin n → Bool

def adjacent (A : Input m n) : Vertex m n → Vertex m n → Bool
  | root, rowHub | rowHub, root | root, colHub | colHub, root
  | root, leaf _ | leaf _, root | rowHub, row _ | row _, rowHub
  | colHub, col _ | col _, colHub => true
  | row i, cell j _ | cell j _, row i => i == j
  | col k, cell i j | cell i j, col k => (k == j) && A i j
  | _, _ => false

def graph (A : Input m n) : SimpleGraph (Vertex m n) where
  Adj u v := adjacent A u v = true
  symm := by intro u v; cases u <;> cases v <;> simp [adjacent]
  loopless := by intro v; cases v <;> simp [adjacent]

def part : Vertex m n → Bool
  | root | row _ | col _ => false
  | _ => true

theorem bipartition (A : Input m n) (u v : Vertex m n) (h : (graph A).Adj u v) :
    part u ≠ part v := by
  cases u <;> cases v <;> simp_all [graph, adjacent, part]

private theorem reach_root (A : Input m n) (v : Vertex m n) : (graph A).Reachable root v := by
  cases v with
  | root => exact SimpleGraph.Reachable.refl _
  | rowHub | colHub | leaf => exact SimpleGraph.Adj.reachable rfl
  | row i =>
    exact (SimpleGraph.Adj.reachable (G := graph A) (u := root) (v := rowHub) rfl).trans
      (SimpleGraph.Adj.reachable rfl)
  | col j =>
    exact (SimpleGraph.Adj.reachable (G := graph A) (u := root) (v := colHub) rfl).trans
      (SimpleGraph.Adj.reachable rfl)
  | cell i j =>
    exact ((SimpleGraph.Adj.reachable (G := graph A) (u := root) (v := rowHub) rfl).trans
      (SimpleGraph.Adj.reachable (v := row i) rfl)).trans
      (SimpleGraph.Adj.reachable (by simp [graph, adjacent]))

theorem connected (A : Input m n) : (graph A).Connected := by
  letI : Nonempty (Vertex m n) := ⟨root⟩
  exact ⟨fun u v => (reach_root A u).symm.trans (reach_root A v)⟩

set_option maxHeartbeats 2000000 in
/-- Two distinct vertices in the root's part have at most one common neighbor. -/
private theorem common_neighbor_unique (A : Input m n) {u v x y : Vertex m n}
    (hu : part u = false) (hv : part v = false) (hne : u ≠ v)
    (hx : (graph A).Adj u x) (hx' : (graph A).Adj v x)
    (hy : (graph A).Adj u y) (hy' : (graph A).Adj v y) : x = y := by
  cases u <;> cases v <;> simp only [part, Bool.true_eq_false, false_implies] at hu hv
  all_goals try contradiction
  all_goals cases x <;> cases y <;> simp_all [graph, adjacent]

/-- There is no cycle of length four, including cycles with chords. -/
theorem no_four_cycle (A : Input m n) {a b c d : Vertex m n}
    (hac : a ≠ c) (hbd : b ≠ d) (hab : (graph A).Adj a b) (hbc : (graph A).Adj b c)
    (hcd : (graph A).Adj c d) (hda : (graph A).Adj d a) : False := by
  have h₁ := bipartition A a b hab
  have h₂ := bipartition A b c hbc
  have h₃ := bipartition A c d hcd
  cases ha : part a <;> cases hb : part b <;> cases hc : part c <;> cases hd : part d <;>
    simp_all only [Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_true_eq_false, not_false_eq_true]
  · exact hbd (common_neighbor_unique A ha hc hac hab hbc.symm hda.symm hcd)
  · exact hac (common_neighbor_unique A hb hd hbd hab.symm hda hbc hcd.symm)

section ColumnOrder

variable {α : Type*}

def signature (edge : α → α → Bool) (pre : List α) (v : α) : List Bool :=
  pre.map (fun u => edge u v)

def columns (edge : α → α → Bool) (pre : List α) : List α → List (List Bool)
  | [] => []
  | v :: rest => signature edge pre v :: columns edge (pre ++ [v]) rest

def IsLabeling (xs : List α) : Prop := xs.Nodup ∧ ∀ x, x ∈ xs

def IsCanonical (edge : α → α → Bool) (xs : List α) : Prop :=
  ∀ ys, IsLabeling ys → ¬ columns edge [] xs < columns edge [] ys

def Greedy (edge : α → α → Bool) (xs : List α) : Prop :=
  ∀ pre v rest, xs = pre ++ v :: rest → ∀ w ∈ rest,
    ¬ signature edge pre v < signature edge pre w

private theorem columns_append (edge : α → α → Bool) (pre xs ys : List α) :
    columns edge pre (xs ++ ys) = columns edge pre xs ++ columns edge (pre ++ xs) ys := by
  induction xs generalizing pre with
  | nil => simp [columns]
  | cons v rest ih => simp [columns, ih, List.append_assoc]

private theorem lex_append_of_length {β : Type*} [LT β] {xs ys : List β}
    (h : xs < ys) (hlen : xs.length = ys.length) (zs ws : List β) : xs ++ zs < ys ++ ws := by
  change List.Lex (· < ·) xs ys at h
  induction h with
  | nil => simp at hlen
  | rel h => exact List.Lex.rel h
  | cons h ih => exact List.Lex.cons (ih (by simpa using hlen))

theorem canonical_greedy {edge : α → α → Bool} {xs : List α} (hl : IsLabeling xs)
    (hc : IsCanonical edge xs) : Greedy edge xs := by
  intro pre v rest hx w hw hwins
  obtain ⟨left, right, rfl⟩ := List.append_of_mem hw
  have hp : (pre ++ (v :: (left ++ w :: right))).Perm (pre ++ (w :: (v :: (left ++ right)))) := by
    apply List.Perm.append_left
    exact List.perm_middle (a := w) (l₁ := v :: left) (l₂ := right)
  have hp' : xs.Perm (pre ++ (w :: (v :: (left ++ right)))) := hx ▸ hp
  apply hc _ ⟨hp'.nodup_iff.mp hl.1, fun x => hp'.mem_iff.mp (hl.2 x)⟩
  rw [hx, columns_append, columns_append]
  simp only [List.nil_append, columns]
  exact List.Lex.append_left _ (List.Lex.rel hwins) _

/-- A strict priority visible in an already scanned pre forces the two groups to be contiguous. -/
theorem greedy_partition {edge : α → α → Bool} {whole pre rest : List α} (h : Greedy edge whole)
    (heq : whole = pre ++ rest) (p : α → Bool)
    (hpriority : ∀ a ∈ rest, ∀ b ∈ rest, p a = false → p b = true →
      signature edge pre a < signature edge pre b) :
    rest = rest.filter p ++ rest.filter (fun a => !p a) := by
  induction rest generalizing pre with
  | nil => rfl
  | cons a rest ih =>
    cases ha : p a with
    | false =>
      have hn : ∀ b ∈ rest, p b = false := by
        intro b hb
        cases hb' : p b
        · rfl
        · exact False.elim (h pre a rest heq b hb
            (hpriority a (by simp) b (by simp [hb]) ha hb'))
      have hnr : (rest.filter p) = [] := List.filter_eq_nil_iff.mpr (by simpa using hn)
      have hcr : rest.filter (fun a => !p a) = rest := List.filter_eq_self.mpr (by simpa using hn)
      simp [ha, hnr, hcr]
    | true =>
      have hre := ih (pre := pre ++ [a]) (by simpa [List.append_assoc] using heq) (by
        intro b hb c hc hpb hpc
        simp only [signature, List.map_append]
        exact lex_append_of_length
          (hpriority b (by simp [hb]) c (by simp [hc]) hpb hpc)
          (by simp [signature]) _ _)
      simpa [ha] using congrArg (List.cons a) hre

end ColumnOrder

section MatrixEncoding

local instance : Std.Irrefl (α := Bool) (· < ·) where
  irrefl a := by cases a <;> decide

local instance : Std.Asymm (α := Bool) (· < ·) where
  asymm a b := by cases a <;> cases b <;> decide

local instance : Std.Irrefl (α := ℕ) (· < ·) where
  irrefl := Nat.lt_irrefl

local instance : Std.Asymm (α := ℕ) (· < ·) where
  asymm _ _ := Nat.lt_asymm

/-- Column indices of the one cells, followed by a sentinel for each zero cell. -/
def cellColumns (next sentinel : ℕ) : List Bool → List ℕ
  | [] => []
  | true :: rest => next :: cellColumns (next + 1) sentinel rest
  | false :: rest => cellColumns (next + 1) sentinel rest ++ [sentinel]

@[simp] theorem cellColumns_length (bits : List Bool) (next size : ℕ) :
    (cellColumns next size bits).length = bits.length := by
  induction bits generalizing next with
  | nil => rfl
  | cons bit rest ih => cases bit <;> simp [cellColumns, ih]

private theorem cellColumns_ge (bits : List Bool) (next size : ℕ)
    (h : next + bits.length ≤ size) {i : ℕ} (hi : i ∈ cellColumns next size bits) : next ≤ i := by
  induction bits generalizing next with
  | nil => simp [cellColumns] at hi
  | cons bit rest ih =>
    simp only [List.length_cons] at h
    have h' : next + 1 + rest.length ≤ size := by omega
    cases bit
    · simp only [cellColumns, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · have := ih (next + 1) h' hi
        omega
      · omega
    · simp only [cellColumns, List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Nat.le_refl _
      · have := ih (next + 1) h' hi
        omega

private theorem lex_append_common_iff {β : Type*} [LT β] (irr : ∀ a : β, ¬ a < a)
    {as bs : List β} (h : as.length = bs.length) (cs : List β) :
    as ++ cs < bs ++ cs ↔ as < bs := by
  induction as generalizing bs with
  | nil =>
    have : bs = [] := by simpa using h.symm
    subst bs
    simp only [List.nil_append]
    exact ⟨fun hlt => (List.lex_irrefl irr cs hlt).elim,
      fun hlt => (List.not_lt_nil [] hlt).elim⟩
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, List.cons_lt_cons_iff]
      rw [ih h]

private theorem cellColumns_false_lt_of_start (bits : List Bool) (next size : ℕ)
    (h : next + 1 + bits.length ≤ size) (zs : List ℕ) :
    next :: zs < cellColumns next size (false :: bits) := by
  rw [cellColumns]
  generalize hs : cellColumns (next + 1) size bits = cs
  cases cs with
  | nil => exact List.Lex.rel (by omega)
  | cons k ks =>
    have hk : k ∈ cellColumns (next + 1) size bits := by simp [hs]
    have hb := cellColumns_ge bits (next + 1) size h hk
    exact List.Lex.rel (by omega)

/-- After sorting one cells ahead of the zeros, an improvement of the row word puts its
first differing cell earlier. Smaller indices mean lexicographically larger one-hot columns. -/
theorem cellColumns_order {as bs : List Bool} (hlen : as.length = bs.length)
    (next size : ℕ) (hsize : next + as.length ≤ size) :
    as < bs ↔ cellColumns next size bs < cellColumns next size as := by
  induction as generalizing bs next with
  | nil =>
    have : bs = [] := by simpa using hlen.symm
    subst bs
    simp [cellColumns]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hn : as.length = bs.length := by simpa using hlen
      have hs : next + 1 + as.length ≤ size := by simp at hsize; omega
      cases a <;> cases b
      · simp only [List.cons_lt_cons_self, cellColumns]
        rw [lex_append_common_iff (fun i : ℕ => Nat.lt_irrefl i) (by simp [hn]),
          ← ih hn (next + 1) hs]
      · constructor
        · intro _
          simpa only [cellColumns] using
            cellColumns_false_lt_of_start as next size hs (cellColumns (next + 1) size bs)
        · intro _
          exact List.Lex.rel (by decide)
      · constructor
        · simp [List.cons_lt_cons_iff]
        · intro h
          have h' := cellColumns_false_lt_of_start bs next size (by omega)
            (cellColumns (next + 1) size as)
          exact False.elim ((List.lex_asymm Nat.lt_asymm) h' h)
      · simpa only [List.cons_lt_cons_self, cellColumns] using ih hn (next + 1) hs

def oneHot : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, 0 => true :: oneHot n n
  | n + 1, j + 1 => false :: oneHot n j

@[simp] theorem oneHot_length (n i : ℕ) : (oneHot n i).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => cases i <;> simp [oneHot, ih]

theorem oneHot_order {n j k : ℕ} (hjk : j < k) (hk : k ≤ n) :
    oneHot n k < oneHot n j := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases j with
      | zero => exact List.Lex.rel (by decide)
      | succ j => exact List.Lex.cons (ih (by omega) (by omega))

private theorem oneHot_lex {n : ℕ} {as bs : List ℕ}
    (has : ∀ i ∈ as, i ≤ n) (hbs : ∀ i ∈ bs, i ≤ n) (hlen : as.length = bs.length) :
    as < bs ↔ bs.map (oneHot n) < as.map (oneHot n) := by
  induction as generalizing bs with
  | nil =>
    have : bs = [] := by simpa using hlen.symm
    subst bs
    simp
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hab := has a (by simp)
      have hbb := hbs b (by simp)
      have hre := ih (bs := bs) (fun i hi => has i (by simp [hi]))
        (fun i hi => hbs i (by simp [hi])) (by simpa using hlen)
      rcases lt_trichotomy a b with h | rfl | h
      · exact ⟨fun _ => List.Lex.rel (oneHot_order h hbb), fun _ => List.Lex.rel h⟩
      · simp only [List.map_cons, List.cons_lt_cons_iff, List.lt_irrefl, Nat.lt_irrefl, false_or,
          true_and]
        exact hre
      · constructor
        · intro he
          simp [List.cons_lt_cons_iff, Nat.lt_asymm h, (ne_of_gt h)] at he
        · intro he
          have hw : (a :: as).map (oneHot n) < (b :: bs).map (oneHot n) :=
            List.Lex.rel (oneHot_order h hab)
          exact False.elim (List.lex_asymm List.lt_asymm hw he)

private theorem cellColumns_le (bits : List Bool) (next size : ℕ)
    (h : next + bits.length ≤ size) {i : ℕ} (hi : i ∈ cellColumns next size bits) : i ≤ size := by
  induction bits generalizing next with
  | nil => simp [cellColumns] at hi
  | cons bit rest ih =>
    have hn : next + 1 + rest.length ≤ size := by simp at h; omega
    cases bit
    · simp only [cellColumns, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact ih (next + 1) hn hi
      · omega
    · simp only [cellColumns, List.mem_cons] at hi
      rcases hi with rfl | hi
      · omega
      · exact ih (next + 1) hn hi

/-- The block of column-port signatures preserves the row's dictionary order. -/
theorem encoded_row_order {as bs : List Bool} (h : as.length = bs.length) :
    let n := as.length
    as < bs ↔
      (cellColumns 0 n as).map (oneHot n) < (cellColumns 0 n bs).map (oneHot n) := by
  dsimp only
  rw [cellColumns_order h 0 as.length (by simp)]
  exact oneHot_lex (fun _ hi => cellColumns_le _ _ _ (by simp [h]) hi)
    (fun _ hi => cellColumns_le _ _ _ (by simp) hi) (by simp [h])

/-- The cell signatures for successive rows. -/
def encodedRows (n : ℕ) (rows : List (List Bool)) : List (List (List Bool)) :=
  rows.map (fun row => (cellColumns 0 n row).map (oneHot n))

private theorem boolWord_trich (as bs : List Bool) : as < bs ∨ as = bs ∨ bs < as := by
  induction as generalizing bs with
  | nil => cases bs <;> simp
  | cons a as ih =>
    cases bs with
    | nil => simp
    | cons b bs =>
      by_cases h : a = b
      · subst b
        simpa [List.cons_lt_cons_self] using ih bs
      · cases a <;> cases b <;> simp [List.cons_lt_cons_iff] at h ⊢

private theorem lex_cancel_pre (pre as bs : List Bool) (h : pre ++ as < pre ++ bs) : as < bs := by
  induction pre with
  | nil => exact h
  | cons a pre ih =>
    exact ih (by simpa only [List.cons_append, List.cons_lt_cons_self] using h)

/-- Grouping a word into blocks of prescribed lengths preserves dictionary order. -/
theorem flatten_order {as bs : List (List Bool)}
    (hlen : as.map List.length = bs.map List.length) : as.flatten < bs.flatten ↔ as < bs := by
  induction as generalizing bs with
  | nil =>
    have : bs = [] := by simpa using hlen.symm
    subst bs
    simp
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      obtain ⟨h₁, h₂⟩ := List.cons.inj hlen
      rcases boolWord_trich a b with h | rfl | h
      · exact ⟨fun _ => List.Lex.rel h, fun _ => lex_append_of_length h h₁ _ _⟩
      · simp only [List.flatten_cons, List.cons_lt_cons_self]
        constructor
        · intro hh
          exact (ih h₂).mp (lex_cancel_pre a _ _ hh)
        · intro hh
          exact List.Lex.append_left _ ((ih h₂).mpr hh) _
      · exact ⟨fun hv => False.elim (List.lt_asymm (lex_append_of_length h h₁.symm _ _) hv),
          fun hv => False.elim (List.lt_asymm (List.Lex.rel h) hv)⟩

private theorem column_lengths {α : Type*} (edge : α → α → Bool) (pre xs : List α) :
    (columns edge pre xs).map List.length = List.range' pre.length xs.length := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih => simp [columns, signature, ih, List.range'_succ]

/-- Comparing the list of successive columns is exactly the prescribed column-major comparison. -/
theorem column_word_order {α : Type*} (edge : α → α → Bool) {xs ys : List α}
    (h : xs.length = ys.length) :
    (columns edge [] xs).flatten < (columns edge [] ys).flatten ↔
      columns edge [] xs < columns edge [] ys :=
  flatten_order (by rw [column_lengths, column_lengths, h])

theorem encoded_rows_order {n : ℕ} {as bs : List (List Bool)}
    (ha : ∀ r ∈ as, r.length = n) (hb : ∀ r ∈ bs, r.length = n) :
    as < bs ↔ encodedRows n as < encodedRows n bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [encodedRows]
  | cons a as ih =>
    cases bs with
    | nil => simp [encodedRows]
    | cons b bs =>
      have hlen := ha a (by simp)
      have hlen' := hb b (by simp)
      have hrow := encoded_row_order (as := a) (bs := b) (hlen.trans hlen'.symm)
      rw [hlen] at hrow
      have hre := ih (bs := bs) (fun r hr => ha r (by simp [hr])) (fun r hr => hb r (by simp [hr]))
      rcases boolWord_trich a b with h | rfl | h
      · exact ⟨fun _ => List.Lex.rel (hrow.mp h), fun _ => List.Lex.rel h⟩
      · simp only [encodedRows, List.map_cons, List.cons_lt_cons_self]
        exact hre
      · have hrow' := encoded_row_order (as := b) (bs := a) (hlen'.trans hlen.symm)
        rw [hlen'] at hrow'
        exact ⟨fun hv => False.elim (List.lt_asymm (List.Lex.rel h) hv), fun hv =>
          False.elim (List.lt_asymm (List.Lex.rel (hrow'.mp h)) hv)⟩

theorem row_major_encoding (A B : Input m n) :
    let rows (M : Input m n) := (List.finRange m).map (fun i => (List.finRange n).map (M i))
    (rows A).flatten < (rows B).flatten ↔ encodedRows n (rows A) < encodedRows n (rows B) := by
  dsimp only
  rw [flatten_order (by simp [List.map_map, Function.comp_def])]
  apply encoded_rows_order <;> simp

theorem oneHot_eq_finRange (n k : ℕ) :
    oneHot n k = (List.finRange n).map (fun j => j.val == k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero => simp [oneHot, List.finRange_succ_eq_map, ih, List.map_map, Function.comp_def,
        show ∀ i : Fin n, (i.val == n) = false from fun i => by simp [ne_of_lt i.isLt]]
    | succ k => simp [oneHot, List.finRange_succ_eq_map, ih, List.map_map, Function.comp_def]

theorem signature_of_cell (A : Input m n) (i : Fin m) (j : Fin n) :
    let ports := (List.finRange m).map (row (n := n)) ++ (List.finRange n).map (col (m := m))
    signature (adjacent A) ports (cell i j) =
      oneHot m i.val ++ oneHot n (if A i j then j.val else n) := by
  simp only [signature, List.map_append, List.map_map, Function.comp_def, adjacent,
    oneHot_eq_finRange]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp [Fin.ext_iff]
  · apply List.map_congr_left
    intro k _
    cases h : A i j
    · simp [h, ne_of_lt k.isLt]
    · simp [h, Fin.ext_iff]

end MatrixEncoding

section Coordinates

abbrev Vec3 := ℝ × ℝ × ℝ

def dot (v w : Vec3) : ℝ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

private def rowCoord (i : Fin m) : ℝ := (i.val : ℝ) + 1
private def colCoord (m : ℕ) (j : Fin n) : ℝ := 2 * (m : ℝ) + (j.val : ℝ) + 1
private def leafCoord (i : Fin m) : ℝ := (i.val : ℝ) + 2
private def cellCoord (A : Input m n) (i : Fin m) (j : Fin n) : ℝ :=
  colCoord m j + if A i j then 0 else (n : ℝ)

def coordinates (A : Input m n) : Vertex m n → Vec3
  | root => (0, 0, 1)
  | rowHub => (1, 0, 0)
  | colHub => (1, 1, 0)
  | leaf i => (leafCoord i, 1, 0)
  | row i => (0, 1, rowCoord i)
  | col j => (-1, 1, colCoord m j)
  | cell i j => (cellCoord A i j - rowCoord i, -rowCoord i, 1)

private theorem rowCoord_pos (i : Fin m) : 0 < rowCoord i := by unfold rowCoord; positivity
private theorem colCoord_pos (m : ℕ) (j : Fin n) : 0 < colCoord m j := by
  unfold colCoord
  positivity
private theorem one_lt_leafCoord (i : Fin m) : 1 < leafCoord i := by
  have : (0 : ℝ) ≤ i.val := by positivity
  unfold leafCoord
  linarith

private theorem twice_row_lt_cell (A : Input m n) (i : Fin m) (j : Fin n) :
    2 * rowCoord i < cellCoord A i j := by
  have hi : i.val + 1 ≤ m := i.isLt
  have hi' : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast hi
  have hj : (0 : ℝ) ≤ j.val := by positivity
  have hn : (0 : ℝ) ≤ n := by positivity
  unfold rowCoord cellCoord colCoord
  split <;> linarith

private theorem rowCoord_inj {i j : Fin m} : rowCoord i = rowCoord j ↔ i = j := by
  simp [rowCoord, Fin.ext_iff]

private theorem colCoord_eq_cell (A : Input m n) (i : Fin m) (j k : Fin n) :
    colCoord m k = cellCoord A i j ↔ k = j ∧ A i j = true := by
  cases h : A i j with
  | true => simp [cellCoord, colCoord, h, Fin.ext_iff]
  | false =>
    have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
    have hj : (0 : ℝ) ≤ j.val := by positivity
    simp only [cellCoord, h, Bool.false_eq_true, if_false, colCoord, and_false]
    rw [iff_false]
    intro he
    linarith

private theorem cell_x_pos (A : Input m n) (i : Fin m) (j : Fin n) :
    0 < cellCoord A i j - rowCoord i := by
  linarith [twice_row_lt_cell A i j, rowCoord_pos i]

private theorem leaf_cell_dot_pos (A : Input m n) (i k : Fin m) (j : Fin n) :
    0 < leafCoord k * (cellCoord A i j - rowCoord i) - rowCoord i := by
  nlinarith [mul_pos (sub_pos.mpr (one_lt_leafCoord k)) (cell_x_pos A i j),
    twice_row_lt_cell A i j]

set_option maxHeartbeats 2000000 in
/-- The integer coordinate formulas give precisely the adjacency relation. -/
theorem coordinate_faithful (A : Input m n) (u v : Vertex m n) :
    dot (coordinates A u) (coordinates A v) = 0 ↔ adjacent A u v = true := by
  cases u <;> cases v <;> norm_num [dot, coordinates, adjacent]
  all_goals first
    | (apply ne_of_gt; simp only [rowCoord, colCoord, leafCoord]; positivity)
    | skip
  case rowHub.cell i j => exact ne_of_gt (cell_x_pos A i j)
  case cell.rowHub i j => exact ne_of_gt (cell_x_pos A i j)
  case colHub.cell i j => linarith [twice_row_lt_cell A i j]
  case cell.colHub i j => linarith [twice_row_lt_cell A i j]
  case leaf.col i j => linarith [one_lt_leafCoord i]
  case col.leaf j i => linarith [one_lt_leafCoord i]
  case leaf.cell k i j => linarith [leaf_cell_dot_pos A i k j]
  case cell.leaf i j k => simpa [mul_comm, sub_eq_add_neg] using ne_of_gt (leaf_cell_dot_pos A i k j)
  case row.cell i k j =>
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, rowCoord_inj]
  case cell.row i j k =>
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, rowCoord_inj]
  case col.cell k i j =>
    rw [show rowCoord i - cellCoord A i j + -rowCoord i + colCoord m k =
      colCoord m k - cellCoord A i j by ring, sub_eq_zero, colCoord_eq_cell]
  case cell.col i j k =>
    rw [show rowCoord i - cellCoord A i j + -rowCoord i + colCoord m k =
      colCoord m k - cellCoord A i j by ring, sub_eq_zero, colCoord_eq_cell]
  case cell.cell i j k l =>
    have hx := mul_pos (cell_x_pos A i j) (cell_x_pos A k l)
    have hy := mul_pos (rowCoord_pos i) (rowCoord_pos k)
    linarith

private theorem colCoord_inj {j k : Fin n} (h : colCoord m j = colCoord m k) : j = k := by
  have h' : (j.val : ℝ) = (k.val : ℝ) := by unfold colCoord at h; linarith
  exact Fin.ext (by exact_mod_cast h')

private theorem cellCoord_inj (A : Input m n) (i : Fin m) {j k : Fin n}
    (h : cellCoord A i j = cellCoord A i k) : j = k := by
  have hj : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hk : (k.val : ℝ) < n := by exact_mod_cast k.isLt
  have hj₀ : (0 : ℝ) ≤ j.val := by positivity
  have hk₀ : (0 : ℝ) ≤ k.val := by positivity
  cases h₁ : A i j <;> cases h₂ : A i k <;> simp [cellCoord, colCoord, h₁, h₂] at h
  · exact Fin.ext (by exact_mod_cast h)
  · linarith
  · linarith
  · exact Fin.ext (by exact_mod_cast h)

private theorem coordinate_sum_pos (A : Input m n) (v : Vertex m n) :
    let x := coordinates A v
    0 < x.1 + x.2.1 + x.2.2 := by
  cases v <;> norm_num [coordinates]
  case leaf i => linarith [one_lt_leafCoord i]
  case row i => linarith [rowCoord_pos i]
  case col j => linarith [colCoord_pos m j]
  case cell i j => linarith [twice_row_lt_cell A i j]

theorem coordinate_nonzero (A : Input m n) (v : Vertex m n) :
    coordinates A v ≠ (0, 0, 0) := by
  intro hz
  have hp := coordinate_sum_pos A v
  dsimp only at hp
  rw [hz] at hp
  norm_num at hp

set_option maxHeartbeats 2500000 in
/-- Proportional representatives come from the same graph vertex. -/
theorem coordinate_distinct_rays (A : Input m n) {u v : Vertex m n} {t : ℝ}
    (h : coordinates A u =
      (t * (coordinates A v).1, t * (coordinates A v).2.1, t * (coordinates A v).2.2)) : u = v := by
  have hx : (coordinates A u).1 = t * (coordinates A v).1 := congrArg Prod.fst h
  have hy : (coordinates A u).2.1 = t * (coordinates A v).2.1 :=
    congrArg (fun x : Vec3 => x.2.1) h
  have hz : (coordinates A u).2.2 = t * (coordinates A v).2.2 :=
    congrArg (fun x : Vec3 => x.2.2) h
  have hsum : (coordinates A u).1 + (coordinates A u).2.1 + (coordinates A u).2.2 =
      t * ((coordinates A v).1 + (coordinates A v).2.1 + (coordinates A v).2.2) := by
    rw [hx, hy, hz]
    ring
  have ht : 0 < t := by
    apply pos_of_mul_pos_left (b := (coordinates A v).1 + (coordinates A v).2.1 +
      (coordinates A v).2.2)
    · rw [← hsum]
      exact coordinate_sum_pos A u
    · exact (coordinate_sum_pos A v).le
  clear h hsum
  cases u <;> cases v <;> norm_num [coordinates] at hx hy hz ⊢
  all_goals first
    | contradiction
    | solve | exfalso; linarith
    | skip
  all_goals try (
    first
    | (exfalso; linarith [rowCoord_pos ‹Fin m›])
    | (exfalso; linarith [colCoord_pos m ‹Fin n›])
    | (exfalso; linarith [one_lt_leafCoord ‹Fin m›])
    | (exfalso; linarith [mul_pos ht (rowCoord_pos ‹Fin m›)]))
  case root.cell i j => rcases hx with hx | hx <;> linarith [cell_x_pos A i j]
  case colHub.leaf i =>
    rw [← hy, one_mul] at hx
    linarith [one_lt_leafCoord i]
  case leaf.row i k => linarith [one_lt_leafCoord i]
  case row.leaf i k => linarith [rowCoord_pos i]
  case cell.row i j k => linarith [cell_x_pos A i j]
  case leaf.leaf i j =>
    subst t
    simp [leafCoord] at hx
    exact Fin.ext hx
  case row.row i j =>
    subst t
    simpa [rowCoord_inj] using hz
  case col.col j k =>
    subst t
    exact colCoord_inj (by simpa using hz)
  case cell.cell i j k l =>
    subst t
    have hrow : i = k := rowCoord_inj.mp (by linarith)
    subst k
    exact ⟨rfl, cellCoord_inj A i (by linarith)⟩

end Coordinates

end SquareFreeCanonicity
