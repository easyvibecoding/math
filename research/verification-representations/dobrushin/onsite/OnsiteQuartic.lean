import Mathlib.Tactic

/-!
# Scalar certificates for the onsite quartic expansion

The analytic estimates and the tree expansion in the accompanying note
reduce to the rational checks below. These statements certify the constants
that enter those estimates.
-/

namespace OnsiteQuartic

def freeGap : ℚ := 563 / 1250
def timeRate : ℚ := 1 / 100

/-- Taylor-series bound on `4 * (exp κ - 1)` used in the integrated estimate. -/
def integratedPerturbationBound (κ : ℚ) : ℚ :=
  4 * (κ + κ ^ 2 / (2 * (1 - κ / 3)))

def integratedMargin (κ : ℚ) : ℚ :=
  freeGap - timeRate - integratedPerturbationBound κ

/-- The square of the rational majorant for the integrated weighted covariance. -/
def integratedMajorantSq (m κ : ℚ) : ℚ :=
  (27 * freeGap / (4 * integratedMargin κ ^ 3)) * (1 / (κ - m) + (κ - m)) ^ 4

def pointwiseMargin (m : ℚ) : ℚ :=
  freeGap - timeRate - 8 * m / (1 - m)

def pointwiseMajorant (m : ℚ) : ℚ :=
  (freeGap - timeRate) / pointwiseMargin m

def expansionRatio (α coupling : ℚ) : ℚ := (27 / 4) * α * coupling

def densityPrefactor (K α coupling : ℚ) : ℚ := 9 * K / (1 - expansionRatio α coupling)

def responsePrefactor (K α coupling : ℚ) : ℚ :=
  (2 / timeRate) * 3 * (27 / 2) * K / (1 - expansionRatio α coupling)

/-- All scalar hypotheses and target inequalities for a single choice of constants. -/
structure CertifiedProfile (m κ α K coupling C : ℚ) : Prop where
  rate_pos : 0 < m
  rate_lt_tilt : m < κ
  tilt_lt_one : κ < 1
  integrated_margin_pos : 0 < integratedMargin κ
  integrated_majorant : integratedMajorantSq m κ < α ^ 2
  pointwise_margin_pos : 0 < pointwiseMargin m
  pointwise_majorant : pointwiseMajorant m < K
  coupling_pos : 0 < coupling
  ratio_lt_one : expansionRatio α coupling < 1
  density_prefactor : densityPrefactor K α coupling < C

theorem profile_200 : CertifiedProfile (1 / 200) (3 / 50) 6900 (9 / 8) (1 / 50000) 148 := by
  constructor <;>
    norm_num [integratedMajorantSq, integratedMargin, integratedPerturbationBound,
      pointwiseMajorant, pointwiseMargin, densityPrefactor, expansionRatio, freeGap, timeRate]

theorem profile_100 : CertifiedProfile (1 / 100) (13 / 200) 8200 (5 / 4) (3 / 200000) 67 := by
  constructor <;>
    norm_num [integratedMajorantSq, integratedMargin, integratedPerturbationBound,
      pointwiseMajorant, pointwiseMargin, densityPrefactor, expansionRatio, freeGap, timeRate]

theorem profile_50 : CertifiedProfile (1 / 50) (3 / 50) 13000 (8 / 5) (1 / 100000) 118 := by
  constructor <;>
    norm_num [integratedMajorantSq, integratedMargin, integratedPerturbationBound,
      pointwiseMajorant, pointwiseMargin, densityPrefactor, expansionRatio, freeGap, timeRate]

theorem profile_100_response : responsePrefactor (5 / 4) 8200 (3 / 200000) < 60000 := by
  norm_num [responsePrefactor, expansionRatio, timeRate]

/-- Common vertex weight for the pressure differentiability argument. -/
theorem pressure_profile_bound :
    (6900 : ℚ) * (1 / 50000) ≤ 69 / 500 ∧
    (8200 : ℚ) * (3 / 200000) ≤ 69 / 500 ∧
    (13000 : ℚ) * (1 / 100000) ≤ 69 / 500 := by
  norm_num

theorem pressure_tree_margin :
    1 + (69 / 500 : ℚ) * (3 / 2) ^ 3 + 1 / 512 < 3 / 2 := by
  norm_num

/-- Evaluation of the binomial generating function at `1/2` bounds the
coefficient that remains after quartic tree counting. -/
theorem binomial_tree_bound (p k : ℕ) :
    ((k + 3 * p).choose p : ℚ) ≤ (3 / 2 : ℚ) ^ k * (27 / 4 : ℚ) ^ p := by
  let n := k + 3 * p
  have hp : p ∈ Finset.range (n + 1) := by
    simp only [Finset.mem_range, n]
    omega
  have hterm : (1 / 2 : ℚ) ^ p * (n.choose p : ℚ) ≤ (3 / 2 : ℚ) ^ n := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (1 / 2 : ℚ) ^ j * (n.choose j : ℚ) := by
        exact Finset.single_le_sum (f := fun j => (1 / 2 : ℚ) ^ j * (n.choose j : ℚ))
          (fun _ _ => by positivity) hp
      _ = ((1 / 2 : ℚ) + 1) ^ n := by rw [add_pow]; simp
      _ = _ := by norm_num
  change (n.choose p : ℚ) ≤ _
  calc
    (n.choose p : ℚ) = (2 : ℚ) ^ p * ((1 / 2 : ℚ) ^ p * (n.choose p : ℚ)) := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    _ ≤ (2 : ℚ) ^ p * (3 / 2 : ℚ) ^ n :=
      mul_le_mul_of_nonneg_left hterm (by positivity)
    _ = (3 / 2 : ℚ) ^ k * (27 / 4 : ℚ) ^ p := by
      simp only [n, pow_add, pow_mul]
      rw [mul_left_comm, ← mul_pow]
      norm_num

end OnsiteQuartic
