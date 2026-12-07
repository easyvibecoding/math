import Mathlib.Tactic

namespace RankFourInterlacement

theorem shifted_width_product (s a b : ℚ) :
    (s-a-b)^2-(b-a)^2=(s-2*a)*(s-2*b) := by ring

theorem same_sign_step (a b : ℚ) (h : 0 < a*b) (ha : 0 < a) : 0 < b := by
  exact pos_of_mul_pos_right h ha.le

theorem chain_positive (f : ℕ → ℚ) (n : ℕ) (h₀ : 0 < f 0)
    (hs : ∀ k < n, 0 < f k *f (k+1)) : 0 < f n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have h := ih fun k hk => hs k (Nat.lt_succ_of_lt hk)
    exact same_sign_step (f n) (f (n+1)) (hs n (Nat.lt_succ_self n)) h

theorem opposed_ends (f : ℕ → ℚ) (n : ℕ) (hn : 0 < n)
    (hEnd : f n = -f 0) (hs : ∀ k < n, 0 < f k *f (k+1)) : False := by
  rcases lt_trichotomy (f 0) 0 with h | h | h
  · have hp := chain_positive (fun k => -f k) n (neg_pos.mpr h)
      (fun k hk => by simpa only [neg_mul_neg] using hs k hk)
    dsimp at hp
    rw [hEnd] at hp
    linarith
  · have hp := hs 0 hn
    rw [h, zero_mul] at hp
    linarith
  · have hp := chain_positive f n h hs
    rw [hEnd] at hp
    linarith

theorem path_seed :
    |(3/2 : ℚ)| > |(1 : ℚ)| ∧ |(1+1 : ℚ)| > |(3/2 : ℚ)| :=
  by norm_num [abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3/2)]

theorem guaranteed_relations (d h : ℕ)
    (h_d : d = 0 ∨ d = 1) (h_h : h ≤ 1) (h_slot : d = 1 → h = 0) :
    d+h+1 ≤ 2 := by
  rcases h_d with h₀ | h₁
  · omega
  · have hh := h_slot h₁
    omega

end RankFourInterlacement
