import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit natural-number parameters for the two complete bipartite bases. -/

namespace SimultaneousGaps

/-- Bernoulli's inequality with the denominators cleared. -/
private theorem bernoulli (m n : ℕ) : (m + n) * m ^ n ≤ m * (m + 1) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (m + (n + 1)) * m ^ (n + 1) = ((m + (n + 1)) * m) * m ^ n := by ring
      _ ≤ ((m + n) * (m + 1)) * m ^ n := Nat.mul_le_mul_right _ (by nlinarith)
      _ = ((m + n) * m ^ n) * (m + 1) := by ring
      _ ≤ (m * (m + 1) ^ n) * (m + 1) := Nat.mul_le_mul_right _ ih
      _ = m * (m + 1) ^ (n + 1) := by ring

/-- A block of b edges reduces the fraction of surviving choices by at least half. -/
private theorem half (b : ℕ) (hb : 1 < b) : 2 * (b - 1) ^ b ≤ b ^ b := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < b - 1 by omega)
  calc
    (b - 1) * (2 * (b - 1) ^ b) = ((b - 1) * 2) * (b - 1) ^ b := by ring
    _ ≤ (b - 1 + b) * (b - 1) ^ b := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (b - 1) * b ^ b := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ b by omega)] using bernoulli (b - 1) b

private theorem count (q d : ℕ) (hq : 1 < q) (hd : d = 2 * q ^ 3) :
    q ^ (2 * d) * (q * q - 1) ^ (d * d) < (q * q) ^ (d * d) := by
  have hb : 1 < q * q := by nlinarith
  have hp : 0 < q * q - 1 := by omega
  have he : d * d = (q * q) * (q * (2 * d)) := by rw [hd]; ring
  have hdpos : 0 < d := by rw [hd]; positivity
  calc
    _ < (2 ^ q) ^ (2 * d) * (q * q - 1) ^ (d * d) :=
      Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by positivity))
        (Nat.pow_pos hp)
    _ = (2 * (q * q - 1) ^ (q * q)) ^ (q * (2 * d)) := by
      rw [he, mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ ((q * q) ^ (q * q)) ^ (q * (2 * d)) := Nat.pow_le_pow_left (half _ hb) _
    _ = _ := by rw [← pow_mul, ← he]

/-- For each desired gap k, first take m = (k+1)^(k+1), then s = 32m and
d = 2(s+k)^3. These explicit choices work even when k = 0. -/
theorem parameters (k : ℕ) :
    ∃ d s : ℕ, 0 < d ∧ 0 < s ∧ (k + 1) ^ (k + 1) ≤ d ∧ 2 * d < 2 ^ s ∧
      (s + k) ^ (2 * d) * ((s + k) * (s + k) - 1) ^ (d * d) <
        ((s + k) * (s + k)) ^ (d * d) := by
  let m := (k + 1) ^ (k + 1)
  let s := 32 * m
  let q := s + k
  let d := 2 * q ^ 3
  have hkm : k + 1 ≤ m := Nat.le_self_pow (by omega) _
  have hq : 1 < q := by dsimp [q, s]; omega
  have hmq : m ≤ q := by dsimp [q, s]; omega
  refine ⟨d, s, by unfold d; positivity, by unfold s; omega, ?_, ?_, count q d hq rfl⟩
  · exact hmq.trans ((Nat.le_self_pow (by decide : 3 ≠ 0) q).trans (by unfold d; omega))
  · have upper : q < 2 ^ (6 + m) := by
      rw [pow_add]
      have hm : m < 2 ^ m := Nat.lt_two_pow_self
      dsimp [q, s]
      omega
    calc
      2 * d = 4 * q ^ 3 := by unfold d; ring
      _ < 4 * (2 ^ (6 + m)) ^ 3 :=
        Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left upper (by decide)) (by decide)
      _ = 2 ^ (2 + (6 + m) * 3) := by rw [pow_add 2 2, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) (by unfold s; omega)

end SimultaneousGaps
