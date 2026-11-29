import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace BiconnectedRecovery

structure TraceSummary where
  signalSingles : ℕ
  earSingles : ℕ
  earDoubles : ℕ

def used (trace : TraceSummary) : ℕ :=
  trace.signalSingles + trace.earSingles + trace.earDoubles

def exponent (trace : TraceSummary) : ℕ :=
  trace.signalSingles + trace.earSingles + 2 * trace.earDoubles

def multiplicity (paths modulus ears maximumSize : ℕ) (trace : TraceSummary) : ℕ :=
  (1 + paths^2) ^ (ears - trace.earSingles - trace.earDoubles) *
    paths^maximumSize * (1 + paths)^trace.earSingles * modulus^(exponent trace)

def cleanCount : List TraceSummary → ℕ
  | [] => 0
  | trace :: rest => (if used trace = 0 then 1 else 0) + cleanCount rest

theorem trace_residue (paths modulus ears maximumSize : ℕ) (trace : TraceSummary) :
    multiplicity paths modulus ears maximumSize trace ≡
      (if used trace = 0 then (1 + paths^2)^ears * paths^maximumSize else 0) [MOD modulus] := by
  by_cases clean : used trace = 0
  · have ⟨a, b, c⟩ : trace.signalSingles = 0 ∧ trace.earSingles = 0 ∧ trace.earDoubles = 0 := by
      unfold used at clean
      omega
    simp [clean, multiplicity, exponent, a, b, c, Nat.ModEq]
  · have positive : exponent trace ≠ 0 := by
      unfold used at clean
      unfold exponent
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero positive
    have divides : modulus ∣ modulus ^ (k + 1) := by
      rw [pow_succ]
      exact dvd_mul_left modulus _
    rw [if_neg clean, Nat.modEq_zero_iff_dvd, multiplicity, hk]
    exact dvd_mul_of_dvd_right divides _

theorem oracle_residue (paths modulus ears maximumSize : ℕ) (traces : List TraceSummary) :
    (traces.map (multiplicity paths modulus ears maximumSize)).sum ≡
      ((1 + paths^2)^ears * paths^maximumSize) * cleanCount traces [MOD modulus] := by
  induction traces with
  | nil => simp [Nat.ModEq, cleanCount]
  | cons trace tail ih =>
    by_cases clean : used trace = 0
    · simpa [clean, cleanCount, mul_add] using
        (trace_residue paths modulus ears maximumSize trace).add ih
    · simpa [clean, cleanCount, mul_add] using
        (trace_residue paths modulus ears maximumSize trace).add ih

/-- When the clean traces are the source solutions, a single oracle count recovers them. -/
theorem single_query_recovers (paths modulus ears maximumSize : ℕ) (traces : List TraceSummary)
    (modulusGtOne : 1 < modulus) (bound : cleanCount traces < modulus)
    (signalCoprime : Nat.Coprime paths modulus) (earCoprime : Nat.Coprime (1 + paths^2) modulus) :
    ∃ inverse : ℕ, (((1 + paths^2)^ears * paths^maximumSize) * inverse) % modulus = 1 ∧
      (inverse * (traces.map (multiplicity paths modulus ears maximumSize)).sum) % modulus =
        cleanCount traces := by
  let factor := (1 + paths^2)^ears * paths^maximumSize
  have coprime : Nat.Coprime factor modulus :=
    Nat.coprime_mul_iff_left.mpr
      ⟨Nat.Coprime.pow_left ears earCoprime, Nat.Coprime.pow_left maximumSize signalCoprime⟩
  obtain ⟨inverse, h⟩ := Nat.exists_mul_emod_eq_one_of_coprime coprime modulusGtOne
  refine ⟨inverse, h, ?_⟩
  have inv : inverse * factor ≡ 1 [MOD modulus] := by
    simpa [Nat.ModEq, Nat.mul_comm, Nat.mod_eq_of_lt modulusGtOne] using h
  have product := (oracle_residue paths modulus ears maximumSize traces).mul_left inverse
  have cancel : inverse * (factor * cleanCount traces) ≡ cleanCount traces [MOD modulus] := by
    simpa [mul_assoc] using inv.mul_right (cleanCount traces)
  simpa [Nat.ModEq, Nat.mod_eq_of_lt bound] using product.trans cancel

/-- A prime factor of 2^(2^(j+1))+1 is at least 2^(j+2)+1. -/
theorem fermat_factor_minimum (j q : ℕ) (prime : q.Prime)
    (factor : q ∣ 2^(2^(j+1)) + 1) : 2^(j+2) + 1 ≤ q := by
  letI : Fact q.Prime := ⟨prime⟩
  have hz := (ZMod.natCast_zmod_eq_zero_iff_dvd (2^(2^(j+1))+1) q).2 factor
  push_cast at hz
  have power : (2 : ZMod q) ^ ((2 : ℕ)^(j+1)) = -1 := by
    linear_combination hz
  have two_nonzero : (2 : ZMod q) ≠ 0 := by
    intro h
    have positive : (2 : ℕ)^(j+1) ≠ 0 := by positivity
    simp [h, zero_pow positive] at hz
  have different : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply two_nonzero
    linear_combination -h
  have periodic : (2 : ZMod q)^((2 : ℕ)^(j+2)) = 1 := by
    rw [pow_succ (2 : ℕ) (j+1), pow_mul, power]
    ring
  obtain ⟨i, hi, hiOrder⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (orderOf_dvd_of_pow_eq_one periodic)
  have exactExponent : i = j+2 := by
    by_contra hn
    have smaller : i ≤ j+1 := by omega
    have divisibility : orderOf (2 : ZMod q) ∣ (2 : ℕ)^(j+1) := by
      rw [hiOrder]
      exact pow_dvd_pow 2 smaller
    exact different (power.symm.trans (orderOf_dvd_iff_pow_eq_one.mp divisibility))
  have divides := ZMod.orderOf_dvd_card_sub_one two_nonzero
  rw [hiOrder, exactExponent] at divides
  have bound := Nat.le_of_dvd (by have := prime.two_le; omega : 0 < q - 1) divides
  omega


/-- Over a window of the specified width each prime factor excludes at most one stretch. -/
theorem at_most_one_forbidden (j q h1 h2 w : ℕ) (prime : q.Prime)
    (factor : q ∣ 2^(2^(j+1)) + 1) (ordered : h1 ≤ h2) (nearby : h2 - h1 ≤ 2^(j+1))
    (first : q ∣ 1 + w*h1) (second : q ∣ 1 + w*h2) : h1 = h2 := by
  have coprime : Nat.Coprime q w := by
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    have d := Nat.dvd_sub first (dvd_mul_of_dvd_left h h1)
    have one : q ∣ 1 := by simpa using d
    exact prime.ne_one (Nat.dvd_one.mp one)
  have both := (Nat.modEq_zero_iff_dvd.mpr first).trans (Nat.modEq_zero_iff_dvd.mpr second).symm
  have unshifted := Nat.ModEq.add_left_cancel' 1 both
  have cancelled := Nat.ModEq.cancel_left_of_coprime coprime unshifted
  have diff := (Nat.modEq_iff_dvd' ordered).mp cancelled
  have bound := fermat_factor_minimum j q prime factor
  rw [pow_succ (2 : ℕ) (j+1)] at bound
  have equal := Nat.eq_zero_of_dvd_of_lt diff (by omega : h2 - h1 < q)
  omega


/-- Every deletable position on a spine is bypassed by an end corner or strictly
between the endpoints of a ribbon bypass. -/
theorem two_ribbons_cover (bL aR bR bR' aR' bL' x : ℕ)
    (left : bL < aR) (middle : bR < bR') (right : aR' < bL') :
    x < aR ∨ aR' < x ∨ (bL < x ∧ x < bR') ∨ (bR < x ∧ x < bL') := by
  omega

/-- Local routes around a deleted vertex compose globally along source walks.
The relay for a deleted original vertex is allowed to be a surviving neighbor. -/
theorem connected_after_deletion_of_relays {I V : Type*}
    (source : SimpleGraph I) (target : SimpleGraph V) (connected : source.Connected)
    (removed : V) (relay : I → {v : V // v ≠ removed})
    (links : ∀ i j, source.Adj i j →
      (target.induce {v | v ≠ removed}).Reachable (relay i) (relay j))
    (attached : ∀ v : {v : V // v ≠ removed}, ∃ i,
      (target.induce {v | v ≠ removed}).Reachable v (relay i)) :
    (target.induce {v | v ≠ removed}).Preconnected := by
  let surviving := target.induce {v | v ≠ removed}
  have transfer {i j : I} (p : source.Walk i j) : surviving.Reachable (relay i) (relay j) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons edge _ ih => exact (links _ _ edge).trans ih
  intro u v
  obtain ⟨i, hi⟩ := attached u
  obtain ⟨j, hj⟩ := attached v
  obtain ⟨walk⟩ := connected i j
  exact hi.trans ((transfer walk).trans hj.symm)

end BiconnectedRecovery

#print axioms BiconnectedRecovery.single_query_recovers
#print axioms BiconnectedRecovery.fermat_factor_minimum
#print axioms BiconnectedRecovery.at_most_one_forbidden
#print axioms BiconnectedRecovery.two_ribbons_cover
#print axioms BiconnectedRecovery.connected_after_deletion_of_relays
