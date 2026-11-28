import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace PlanarCounting

structure Table where
  zeroZero : Nat
  zeroOne : Nat
  oneZero : Nat
  oneOne : Nat
  deriving DecidableEq

def appendEdge (t : Table) : Table :=
  ⟨t.zeroZero + t.zeroOne, t.zeroZero, t.oneZero + t.oneOne, t.oneZero⟩

def transfer : Nat → Table
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => appendEdge (transfer n)

theorem transfer_closed_form (n : Nat) :
    transfer (n + 1) = ⟨Nat.fib (n + 2), Nat.fib (n + 1), Nat.fib (n + 1), Nat.fib n⟩ := by
  induction n with
  | zero => decide
  | succ n ih =>
    change appendEdge (transfer (n + 1)) =
      ⟨Nat.fib ((n + 1) + 2), Nat.fib (n + 2), Nat.fib (n + 2), Nat.fib (n + 1)⟩
    rw [ih]
    have first : Nat.fib (n + 2) + Nat.fib (n + 1) = Nat.fib ((n + 1) + 2) :=
      (Nat.add_comm _ _).trans (Nat.fib_add_two (n := n + 1)).symm
    have second : Nat.fib (n + 1) + Nat.fib n = Nat.fib (n + 2) :=
      (Nat.add_comm _ _).trans (Nat.fib_add_two (n := n)).symm
    simp only [appendEdge, first, second]

def residues (t : Table) (modulus : Nat) : Table :=
  ⟨t.zeroZero % modulus, t.zeroOne % modulus, t.oneZero % modulus, t.oneOne % modulus⟩

private theorem fib_same_residue (n : Nat) :
    Nat.fib (n + 2) % Nat.fib (n + 1) = Nat.fib n % Nat.fib (n + 1) := by
  rw [Nat.fib_add_two]
  simp [Nat.add_mod]

theorem independent_path_residues (n : Nat) :
    residues (transfer (n + 2)) (Nat.fib (n + 1)) =
      residues ⟨Nat.fib n, Nat.fib n, Nat.fib n, 0⟩ (Nat.fib (n + 1)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, transfer_closed_form,
    Nat.fib_add_two (n := n + 1)]
  simp [residues, Nat.add_mod, fib_same_residue]

theorem matching_path_residues (n : Nat) :
    residues (transfer (n + 1)) (Nat.fib (n + 1)) =
      residues ⟨Nat.fib n, 0, 0, Nat.fib n⟩ (Nat.fib (n + 1)) := by
  rw [transfer_closed_form]
  simp [residues, fib_same_residue]

theorem common_factor_invertible (n : Nat) :
    Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) :=
  Nat.fib_coprime_fib_succ n

def extensionWeight (modulus : Nat) (degrees : List Nat) : Nat :=
  (degrees.map fun d => 1 + d * modulus).prod

theorem extension_weight_mod (modulus : Nat) (degrees : List Nat) :
    extensionWeight modulus degrees ≡ 1 [MOD modulus] := by
  induction degrees with
  | nil => exact Nat.ModEq.refl 1
  | cons d remaining ih =>
    have factor : 1 + d * modulus ≡ 1 [MOD modulus] := by
      simp [Nat.ModEq, Nat.add_mod, Nat.mul_mod]
    simpa [extensionWeight] using factor.mul ih

theorem total_weight_mod (modulus : Nat) (records : List (List Nat)) :
    (records.map (extensionWeight modulus)).sum ≡ records.length [MOD modulus] := by
  induction records with
  | nil => exact Nat.ModEq.refl 0
  | cons degrees remaining ih =>
    simpa [Nat.add_comm] using (extension_weight_mod modulus degrees).add ih

theorem recover_maximum_count (modulus : Nat) (records : List (List Nat))
    (ltModulus : records.length < modulus) :
    (records.map (extensionWeight modulus)).sum % modulus = records.length := by
  simpa [Nat.ModEq, Nat.mod_eq_of_lt ltModulus] using total_weight_mod modulus records

end PlanarCounting

#print axioms PlanarCounting.independent_path_residues
#print axioms PlanarCounting.matching_path_residues
#print axioms PlanarCounting.common_factor_invertible
#print axioms PlanarCounting.recover_maximum_count
