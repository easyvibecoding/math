import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic

namespace SparseCuts

/-- A prefix join with one original right row per key and one additional row of key k. -/
def insertedPrefix (keys : ℕ → ℕ) (k t : ℕ) : ℕ :=
  t + ∑ i ∈ Finset.range t, if keys i = k then 1 else 0

/-- Prefix queries under any editable key record exactly the exposed key indicators. -/
theorem inserted_prefix_fingerprint_iff (n : ℕ) (editable : Set ℕ) (x y : ℕ → ℕ) :
    (∀ k ∈ editable, ∀ t ≤ n, insertedPrefix x k t = insertedPrefix y k t) ↔
    (∀ i < n, ∀ k ∈ editable, x i = k ↔ y i = k) := by
  constructor
  · intro queries i hi k hk
    have previous := queries k hk i (Nat.le_of_lt hi)
    have next := queries k hk (i + 1) (Nat.succ_le_of_lt hi)
    simp only [insertedPrefix] at previous
    simp only [insertedPrefix, Finset.sum_range_succ] at next
    by_cases hx : x i = k <;> by_cases hy : y i = k <;>
      simp [hx, hy] at next ⊢ <;> omega
  · intro positions k hk t ht
    unfold insertedPrefix
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < n := Nat.lt_of_lt_of_le (Finset.mem_range.mp hi) ht
    simp [positions i hlt k hk]

/-- Given the baseline sum and public bypass cost, a closure recovers its hidden weight. -/
theorem single_closure_fingerprint_iff
    (S T B : ℕ) (editable : Set ℕ) (x y : ℕ → ℕ)
    (hx : ∀ i ∈ editable, x i ≤ S) (hy : ∀ i ∈ editable, y i ≤ T) :
    (S = T ∧ ∀ i ∈ editable, S - x i + B = T - y i + B) ↔
    (S = T ∧ ∀ i ∈ editable, x i = y i) := by
  constructor
  · rintro ⟨hbase, hs⟩
    refine ⟨hbase, ?_⟩
    intro i hi
    have a := hx i hi
    have b := hy i hi
    have observed := hs i hi
    omega
  · rintro ⟨hbase, hs⟩
    exact ⟨hbase, fun i hi => by rw [hbase, hs i hi]⟩

#print axioms inserted_prefix_fingerprint_iff
#print axioms single_closure_fingerprint_iff

end SparseCuts
