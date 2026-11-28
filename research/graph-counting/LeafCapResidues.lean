import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace LeafCapResidues

def wireModulus (h paths : ℤ) : ℤ := 1 + h * (8 * paths - 2)

def usedCap (h paths : ℤ) : ℤ :=
  2 * (h + 1) + 2 * (h * (5 * paths - 3) - paths) + (6 * h + 2) * paths

theorem used_cap_count (h paths : ℤ) :
    usedCap h paths = 2 * wireModulus h paths := by
  unfold usedCap wireModulus
  ring

def extensionWeight (r leaves unmatched : ℕ) : ℕ :=
  4 ^ (leaves - unmatched) * (4 + 2*r) ^ unmatched

theorem extension_residue (r leaves unmatched : ℕ) (bound : unmatched ≤ leaves) :
    extensionWeight r leaves unmatched ≡ 4 ^ leaves [MOD r] := by
  have h : 4 + 2*r ≡ 4 [MOD r] := by
    simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
  have eq : leaves - unmatched + unmatched = leaves := Nat.sub_add_cancel bound
  simpa [extensionWeight, ← pow_add, eq] using
    (Nat.ModEq.refl (4 ^ (leaves - unmatched))).mul (h.pow unmatched)

theorem total_residue (r leaves : ℕ) (unmatched : List ℕ)
    (bounded : ∀ u ∈ unmatched, u ≤ leaves) :
    (unmatched.map (extensionWeight r leaves)).sum ≡ 4 ^ leaves * unmatched.length [MOD r] := by
  induction unmatched with
  | nil => simp [Nat.ModEq]
  | cons u rest ih =>
    have hu := extension_residue r leaves u (bounded u (by simp))
    have hr := ih (fun x hx => bounded x (by simp [hx]))
    simpa [List.length_cons, List.map_cons, List.sum_cons, Nat.mul_succ, Nat.add_comm] using hu.add hr


/-- Decode the source count from the cap extension sum and the wire congruence. -/
theorem recover_one_query (r leaves sourceCount : ℕ) (unmatched : List ℕ)
    (oddModulus : Odd r) (modulusGtOne : 1 < r) (countBound : sourceCount < r)
    (bounded : ∀ u ∈ unmatched, u ≤ leaves)
    (wire : unmatched.length ≡ sourceCount [MOD r]) :
    ∃ inverse : ℕ, (4 ^ leaves * inverse) % r = 1 ∧
      (inverse * (unmatched.map (extensionWeight r leaves)).sum) % r = sourceCount := by
  have coprimeFour : Nat.Coprime 4 r := by
    simpa using Nat.Coprime.pow_left 2 oddModulus.coprime_two_left
  obtain ⟨inverse, invertible⟩ := Nat.exists_mul_emod_eq_one_of_coprime
    (Nat.Coprime.pow_left leaves coprimeFour) modulusGtOne
  refine ⟨inverse, invertible, ?_⟩
  have inverseResidue : inverse * 4 ^ leaves ≡ 1 [MOD r] := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt modulusGtOne, Nat.mul_comm] using invertible
  have capResidue := (total_residue r leaves unmatched bounded).trans (wire.mul_left (4 ^ leaves))
  have corrected := (capResidue.mul_left inverse).trans
    (by simpa [Nat.mul_assoc] using inverseResidue.mul_right sourceCount)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt countBound] using corrected

/-- The CRT representative of corrected residues equals the bounded source count. -/
theorem recover_compact (moduli : List ℕ) (remainder : ℕ → ℕ) (count : ℕ)
    (coprime : moduli.Pairwise Nat.Coprime) (positive : ∀ p ∈ moduli, p ≠ 0)
    (bound : count < moduli.prod) (samples : ∀ p ∈ moduli, count ≡ remainder p [MOD p]) :
    (Nat.chineseRemainderOfList remainder id moduli coprime : ℕ) = count := by
  have upper := Nat.chineseRemainderOfList_lt_prod remainder id moduli coprime positive
  have congruent := Nat.chineseRemainderOfList_modEq_unique remainder id moduli coprime samples
  have upper' : (Nat.chineseRemainderOfList remainder id moduli coprime : ℕ) < moduli.prod := by
    simpa only [List.map_id] using upper
  have congruent' : count ≡ (Nat.chineseRemainderOfList remainder id moduli coprime : ℕ)
      [MOD moduli.prod] := by simpa only [List.map_id] using congruent
  exact congruent'.symm.eq_of_lt_of_lt upper' bound

end LeafCapResidues

#print axioms LeafCapResidues.used_cap_count
#print axioms LeafCapResidues.extension_residue
#print axioms LeafCapResidues.total_residue
#print axioms LeafCapResidues.recover_one_query
#print axioms LeafCapResidues.recover_compact
