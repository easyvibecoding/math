import Mathlib.Tactic

namespace RankFourFixedFree

theorem zeroIsAdmissible (c : ℝ) (nonnull : c ≠ 0) :
    c * (0-c) < 0 := by
  nlinarith [sq_pos_of_ne_zero nonnull]

theorem meetOnForwardRay (c d : ℝ) (nonnull : c ≠ 0) :
    (∃ t : ℝ, 0 < t ∧ c+t*(d-c)=0) ↔ c*(d-c)<0 := by
  constructor
  · rintro ⟨t, ht, h⟩
    have difference : d-c ≠ 0 := by
      intro equal
      rw [equal, mul_zero, add_zero] at h
      exact nonnull h
    have c_eq : c = -t*(d-c) := by linarith
    calc
      c*(d-c) = (-t*(d-c))*(d-c) := congrArg (·*(d-c)) c_eq
      _ = -t*((d-c)^2) := by ring
      _ < 0 := mul_neg_of_neg_of_pos (neg_lt_zero.mpr ht) (sq_pos_of_ne_zero difference)
  · intro h
    have nonzero : d-c ≠ 0 := by
      intro equal
      rw [equal, mul_zero] at h
      exact (lt_irrefl 0) h
    have positive : 0 < -c/(d-c) := by
      rcases mul_neg_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact div_pos_of_neg_of_neg (neg_lt_zero.mpr h₁) h₂
      · exact div_pos (neg_pos.mpr h₁) h₂
    refine ⟨-c/(d-c), positive, ?_⟩
    field_simp [nonzero]

private def orderings : List (Nat × Nat × Nat × Nat) := do
  let vertices := [0,1,2,3]
  let a ← vertices
  let b ← vertices
  let c ← vertices
  let d ← vertices
  if a != b && a != c && a != d && b != c && b != d && c != d then
    [(a,b,c,d)]
  else []

private def separatesAlternatingLabels (pair : List Nat) (x y : Nat) : Bool :=
  (pair.contains x) != (pair.contains y)

theorem threePairingsCoverTheAlternatingOne :
    (orderings.all fun (a,b,c,d) =>
      ([[0,1],[0,2],[0,3]].any fun p =>
        !(separatesAlternatingLabels p a c) && !(separatesAlternatingLabels p b d) &&
          separatesAlternatingLabels p a b)) = true := by
  decide +kernel

end RankFourFixedFree

namespace RankFourFixedFree

theorem positiveEndReceiver (a b : ℝ) (hb : 0 < b) (hab : a < b) :
    a/(a-b) < 1 ∧ (0 < a → a/(a-b) < 0) := by
  have hden : a-b < 0 := sub_neg.mpr hab
  exact ⟨(div_lt_iff_of_neg hden).2 (by linarith),
    fun ha => div_neg_of_pos_of_neg ha hden⟩

theorem negativeEndReceiver (a b : ℝ) (hb : b < 0) (hab : b < a) :
    a/(a-b) < 1 ∧ (a < 0 → a/(a-b) < 0) := by
  have hden : 0 < a-b := sub_pos.mpr hab
  exact ⟨(div_lt_iff₀ hden).2 (by linarith),
    fun ha => div_neg_of_neg_of_pos ha hden⟩

theorem separatedWithOneOutward (s t : ℝ) (hs : s < 1) (ht : 0 < t)
    (h : s < 0 ∨ 1 < t) : max 0 s < min 1 t := by
  cases h with
  | inl h => simpa [max_eq_left h.le] using (lt_min (by norm_num : (0:ℝ) < 1) ht)
  | inr h => simpa [min_eq_left h.le] using (max_lt (by norm_num : (0:ℝ) < 1) hs)

end RankFourFixedFree

namespace RankFourFixedFree

theorem twoGuidesOnReceiver (a c d y h k : ℝ) (h₁ : h-y ≠ 0) (h₂ : k-y ≠ 0) :
    ((a-y*(c-a)/(h-y))-(a-y*(d-a)/(k-y)))*((h-y)*(k-y)) =
      -y*((c-a)*(k-y)-(d-a)*(h-y)) := by
  field_simp
  ring

theorem twoFoldPortHeights (t k s s' b b' : ℝ)
    (h₁ : 1+k*s ≠ 0) (h₂ : 1+k*s' ≠ 0) :
    ((s*t+b)/(1+k*s)-(s'*t+b')/(1+k*s'))*((1+k*s)*(1+k*s')) =
      (s-s')*t+b-b'+k*(b*s'-b'*s) := by
  field_simp
  ring

end RankFourFixedFree
