import Mathlib.Tactic

namespace MatroidNode

abbrev Ray (R : Type*) := R × R × R

def dot {R : Type*} [CommRing R] (u v : Ray R) : R :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def cross {R : Type*} [CommRing R] (u v : Ray R) : Ray R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
    u.2.2 * v.1 - u.1 * v.2.2,
    u.1 * v.2.1 - u.2.1 * v.1)

def factorA {R : Type*} [CommRing R] (x y z : R) : R :=
  -x * (x + 1) * y * z + y + 1 - x * (x + 2) * z + x * y

def factorB {R : Type*} [CommRing R] (x y z : R) : R :=
  -x * (x + 1) * y * z + y + 1 - x * (x + 1) * y

/-- The final dot product in the projectively normalized cross-product chart. -/
def closingDot {R : Type*} [CommRing R] (x y z : R) : R :=
  let p1 : Ray R := (1, 0, 0)
  let p2 : Ray R := (0, 1, 0)
  let p7 : Ray R := (0, 0, 1)
  let p10 : Ray R := (1, 1, 1)
  let l6 := cross p2 p10
  let l7 := cross p7 p10
  let l10 := cross p1 p10
  let p5 : Ray R := (0, -x, 1)
  let l2 := cross p1 p5
  let p6 := cross l2 l6
  let l8 := cross p6 p7
  let p11 := cross l8 l10
  let p3 : Ray R := (-y, 1, 0)
  let l4 := cross p3 p5
  let p8 := cross l4 l7
  let l9 := cross p8 p11
  let p4 : Ray R := (-z, 1, 0)
  let l5 := cross p4 p5
  let p9 := cross l5 l9
  let l11 := cross p3 p9
  let p12 := cross l7 l11
  let l12 := cross p4 p11
  dot p12 l12

theorem closingDot_eq {R : Type*} [CommRing R] (x y z : R) :
    closingDot x y z = factorA x y z * factorB x y z := by
  simp only [closingDot, factorA, factorB, dot, cross]
  ring

theorem factor_difference {R : Type*} [CommRing R] (x y z : R) :
    factorA x y z - factorB x y z = x * (x + 2) * (y - z) := by
  simp only [factorA, factorB]
  ring

/-- Rational evaluation of both factors and of the chart determinant expression at the node. -/
theorem center_factors_and_jacobian :
    factorA (-2 : ℚ) (-1 / 3) (-2) = 0 ∧
    factorB (-2 : ℚ) (-1 / 3) (-2) = 0 ∧
    let x : ℚ := -2
    let y : ℚ := -1 / 3
    let z : ℚ := -2
    let ay := -x * (x + 1) * z + x + 1
    let byDerivative := -x * (x + 1) * (z + 1) + 1
    ay = byDerivative ∧ ay * (2 * x + 2) * (y - z) = -10 := by
  norm_num [factorA, factorB]

def rays : Array (Ray ℤ) := #[
  (1, 1, 0), (1, 1, 1), (4, 4, 3), (3, 3, 1),
  (2, 3, 3), (3, 4, 3), (0, 1, 1), (2, 1, 0),
  (5, 6, 4), (2, 3, 2), (3, 5, 4), (6, 8, 5),
  (1, -1, 0), (3, -3, 1), (0, 1, -1), (3, -6, 4),
  (6, -7, 3), (1, 0, -1), (1, -2, 2), (1, -3, 3),
  (4, -8, 7), (2, -2, 1), (2, 1, -4), (7, -9, 6)]

def linePoints : Array (List ℕ) := #[
  [1, 2, 3, 4], [1, 5, 6], [2, 5, 7], [3, 5, 8],
  [4, 5, 9], [2, 6, 10], [7, 8, 10, 12], [6, 7, 11],
  [8, 9, 11], [1, 10, 11], [3, 9, 12], [4, 11, 12]]

def edge (i j : ℕ) : Bool :=
  i < 12 && j ≥ 12 && (linePoints[j - 12]?.getD []).contains (i + 1)

def atRay (i : ℕ) : Ray ℤ := rays[i]?.getD (0, 0, 0)

def check : Bool :=
  rays.size == 24 && linePoints.size == 12 &&
  linePoints.toList.all (fun support =>
    decide (support.length ≤ 4) && decide support.Nodup &&
    support.all (fun i => 1 ≤ i && i ≤ 12)) &&
  linePoints.toList.any (fun support => support.length == 4) &&
  (linePoints.toList.map List.length).sum == 38 &&
  (List.range 12).all (fun p =>
    (linePoints.toList.filter (fun support => support.contains (p + 1))).length ≤ 4) &&
  (List.range 24).all (fun i =>
    let u := atRay i
    u != (0, 0, 0) &&
    (List.range' (i + 1) (23 - i)).all (fun j =>
      let v := atRay j
      cross u v != (0, 0, 0) && ((dot u v == 0) == edge i j)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Kernel verification of the degree-four graph and all distinctness and orthogonality checks. -/
theorem witness_checked : check = true := by decide +kernel

end MatroidNode

#print axioms MatroidNode.closingDot_eq
#print axioms MatroidNode.factor_difference
#print axioms MatroidNode.center_factors_and_jacobian
#print axioms MatroidNode.witness_checked
