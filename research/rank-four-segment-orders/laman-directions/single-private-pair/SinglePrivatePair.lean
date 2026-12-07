import Mathlib.Tactic

namespace RankFourSinglePrivate

def agree (a b : ℚ × ℚ) : Prop :=
  (a.1 < b.1 ∧ a.2 < b.2) ∨ (b.1 < a.1 ∧ b.2 < a.2)

def reverse (a b : ℚ × ℚ) : Prop :=
  (a.1 < b.1 ∧ b.2 < a.2) ∨ (b.1 < a.1 ∧ a.2 < b.2)

def part (u a b j : ℚ × ℚ) : Prop :=
  agree u a ∧ agree a b ∧ agree b j ∧
  reverse b u ∧ reverse u j ∧ reverse j a

theorem tile_comparisons (t e M : ℚ) (he : 0 < e)
    (hM : |t| + 3*e < M) :
    part (t-e,M) (t-2*e,-t-2*e) (t+2*e,-t+2*e) (t+e,-M) := by
  have hlo := neg_abs_le t
  have hhi := le_abs_self t
  change agree _ _ ∧ agree _ _ ∧ agree _ _ ∧ reverse _ _ ∧ reverse _ _ ∧ reverse _ _
  exact ⟨Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inl ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩,
    Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩,
    Or.inl ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩⟩

theorem raise_q_at_a (t e M : ℚ) (he : 0 < e)
    (hM : |t| + 3*e < M) :
    part (t-e,M) (t-3*e/2,-t+7*e/4) (t+2*e,-t+2*e) (t+e,-M) ∧
      0 < (t-3*e/2)+(-t+7*e/4) := by
  have hlo := neg_abs_le t
  have hhi := le_abs_self t
  refine ⟨?_, by linarith⟩
  change agree _ _ ∧ agree _ _ ∧ agree _ _ ∧ reverse _ _ ∧ reverse _ _ ∧ reverse _ _
  exact ⟨Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inl ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩,
    Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩,
    Or.inl ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩⟩

theorem lower_q_at_b (t e M : ℚ) (he : 0 < e)
    (hM : |t| + 3*e < M) :
    part (t-e,M) (t-2*e,-t-2*e) (t+3*e/2,-t-7*e/4) (t+e,-M) ∧
      (t+3*e/2)+(-t-7*e/4) < 0 := by
  have hlo := neg_abs_le t
  have hhi := le_abs_self t
  refine ⟨?_, by linarith⟩
  change agree _ _ ∧ agree _ _ ∧ agree _ _ ∧ reverse _ _ ∧ reverse _ _ ∧ reverse _ _
  exact ⟨Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inl ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩,
    Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩,
    Or.inl ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩, Or.inr ⟨by dsimp only [Prod.fst, Prod.snd]; linarith, by dsimp only [Prod.fst, Prod.snd]; linarith⟩⟩

end RankFourSinglePrivate
