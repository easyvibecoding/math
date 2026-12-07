import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Defs
import Mathlib.Tactic

namespace RankFourClusteredBlocks

/-- Path accumulation of any per-contact slope-range bound. -/
theorem pathDifference (f : ℕ → ℝ) (D : ℝ) (n : ℕ)
    (adj : ∀ i < n, |f (i+1)-f i| ≤ D) :
    |f n-f 0| ≤ (n : ℝ)*D := by
  induction n with
  | zero => simp
  | succ n ih =>
    have earlier := ih (fun i hi => adj i (Nat.lt_succ_of_lt hi))
    have step := adj n (Nat.lt_succ_self n)
    calc
      |f (n+1)-f 0| = |(f (n+1)-f n)+(f n-f 0)| := by congr 1; ring
      _ ≤ |f (n+1)-f n|+|f n-f 0| := abs_add_le _ _
      _ ≤ D+(n : ℝ)*D := add_le_add step earlier
      _ = ((n+1 : ℕ) : ℝ)*D := by push_cast; ring

/-- Equality of the two lines at a near-center intersection produces
an endpoint variation bounded by the slope variation. -/
theorem leftVariation {m n b c x ε R : ℝ}
    (intersects : m*x+b = n*x+c) (xClose : |x| ≤ ε) (slope : |m-n| ≤ R) :
    |b-c| ≤ ε*R := by
  have eq : b-c = (n-m)*x := by nlinarith only [intersects]
  have slope' : |n-m| ≤ R := by simpa only [abs_sub_comm m n] using slope
  rw [eq, abs_mul, mul_comm]
  exact mul_le_mul xClose slope' (abs_nonneg _) ((abs_nonneg _).trans xClose)

theorem rightVariation {m n b c x ε R : ℝ}
    (intersects : m*x+b = n*x+c) (xClose : |x-1| ≤ ε) (slope : |m-n| ≤ R) :
    |(m+b)-(n+c)| ≤ ε*R := by
  have eq : (m+b)-(n+c) = (n-m)*(x-1) := by nlinarith only [intersects]
  have slope' : |n-m| ≤ R := by simpa only [abs_sub_comm m n] using slope
  rw [eq, abs_mul, mul_comm]
  exact mul_le_mul xClose slope' (abs_nonneg _) ((abs_nonneg _).trans xClose)

/-- The extreme slopes force a lower bound on the weighted sum of the
two color-path lengths. -/
theorem twoPathObstruction {r a b eA eB L M : ℝ}
    (rpos : 0 < r) (subtracts : r = b-a)
    (left : |a| ≤ eA*L*r) (right : |b| ≤ eB*M*r) :
    1 ≤ eA*L+eB*M := by
  have hr : r ≤ |b|+|a| := calc
    r = |b-a| := by rw [← subtracts, abs_of_pos rpos]
    _ ≤ |b|+|a| := abs_sub _ _
  apply (mul_le_mul_right rpos).mp
  calc
    1*r = r := by ring
    _ ≤ |b|+|a| := hr
    _ ≤ eB*M*r+eA*L*r := add_le_add right left
    _ = (eA*L+eB*M)*r := by ring

/-- The two digit ranks produce different first-order slopes whenever
the pairs of component IDs differ. -/
theorem separatedDigits {w a c b d : ℕ} (ha : a < w) (hc : c < w)
    (same : w*b+c = w*d+a) : a=c ∧ b=d := by
  have hb : b=d := by
    by_contra notEq
    rcases lt_or_gt_of_ne notEq with lt | gt
    · have h := Nat.mul_le_mul_left w (show b+1 ≤ d by omega)
      rw [Nat.mul_succ] at h
      omega
    · have h := Nat.mul_le_mul_left w (show d+1 ≤ b by omega)
      rw [Nat.mul_succ] at h
      omega
  rw [hb] at same
  exact ⟨by omega, hb⟩


/-- Exact positions of the four closure marks and the marked block orders
in the four-support reinsertion template. -/
theorem shortCycleTemplate :
    (0 : ℚ) < 4/7 ∧ (0 : ℚ) < 5 ∧ (0 : ℚ) < 9 ∧ (0 : ℚ) < 2 ∧
    max (-6/5 : ℚ) (2/11) < min (4/7) (5/3) ∧
    max (-1/8 : ℚ) 0 < min (1/2) (5/3) ∧
    max (2/11 : ℚ) 0 < min (1/2) (4/3) ∧
    max (-6/5 : ℚ) (-1/8) < min (4/3) 5 := by
  norm_num

/-- The leading intercept difference forces the abscissa past a right endpoint. -/
theorem crossingFarRight {a d c ε M : ℝ} (he : 0 < ε) (hd : 0 < d)
    (bound : ε * (d*M-c) < a) : M < (a+ε*c)/(ε*d) := by
  apply (lt_div_iff₀ (mul_pos he hd)).mpr
  nlinarith only [bound]

/-- The corresponding open left endpoint bound. -/
theorem crossingFarLeft {a d c ε M : ℝ} (he : 0 < ε) (hd : 0 < d)
    (bound : a < ε * (-d*M-c)) : (a+ε*c)/(ε*d) < -M := by
  apply (div_lt_iff₀ (mul_pos he hd)).mpr
  nlinarith only [bound]

private abbrev Order := List Nat

private def earlier (order : Order) (a b : Nat) : Bool :=
  order.idxOf a < order.idxOf b

private def edges (path : Order) : List (Nat × Nat) := path.zip path.tail

private def comparisons (red blue first second : Order) : Bool :=
  (edges red).all (fun (a,b) => earlier first a b == earlier second a b) &&
    (edges blue).all (fun (a,b) => earlier first a b != earlier second a b)

private def admissiblePortOrders (blue : Order) : List Order :=
  let red := [0,1,2,3,4]
  let ports := [0,4,blue.head!,blue.getLast!]
  let orders := red.permutations'
  ((orders.filter (fun first => orders.any (comparisons red blue first))).map
      (fun row => row.filter ports.contains)).eraseDups

private def adjacentSwap (row : Order) (i : Nat) : Order :=
  (row.set i row[i+1]!).set (i+1) row[i]!

private def sweepSuccessors (initial row : Order) : List Order := Id.run do
  let canSwap := fun i => earlier initial row[i]! row[i+1]!
  let single := ([0,1,2].filter canSwap).map (adjacentSwap row)
  if canSwap 0 && canSwap 2 then
    return adjacentSwap (adjacentSwap row 0) 2 :: single
  return single

private def everySweepHits (accepted : List Order) (initial row : Order) (fuel : Nat) : Bool :=
  if accepted.contains row then true
  else if row == initial.reverse then false
  else match fuel with
    | 0 => false
    | t+1 => (sweepSuccessors initial row).all (fun next => everySweepHits accepted initial next t)

private def checkSweepProfile (blue : Order) (expected : Nat) : Bool :=
  let accepted := admissiblePortOrders blue
  accepted.length == expected &&
    [0,4,blue.head!,blue.getLast!].permutations'.all
      (fun start => everySweepHits accepted start start 6)

set_option maxHeartbeats 2500000 in
/-- Exact sweep coverage for the three disjoint-end five-support profiles. -/
theorem disjointPathSweepCoverage :
    checkSweepProfile [1,3,0,4,2] 18 = true ∧
    checkSweepProfile [1,4,2,0,3] 12 = true ∧
    checkSweepProfile [2,0,4,1,3] 18 = true := by
  decide +kernel

private def prefixCorrection (first second negative : Order) : Bool :=
  (List.range (first.length + 1)).any fun i =>
    (List.range (second.length + 1)).any fun j =>
      first.all fun a =>
        (((first.take i).contains a != (second.take j).contains a) == negative.contains a)

private def checkShortcutState (positive negative : Nat) : Bool :=
  let vertices := List.range (positive + negative)
  let red := vertices.take positive
  let blue := vertices.drop positive
  let orders := vertices.permutations'
  orders.all fun first => orders.all fun second =>
    !comparisons red blue first second || prefixCorrection first second blue

/-- Every admissible pair of shortcut-neighbor orders with at most two
neighbors of each color has compatible insertion prefixes. -/
theorem rankFourShortcutPrefixCheck :
    ([0,1,2].all fun r => [0,1,2].all fun b => checkShortcutState r b) = true := by
  decide +kernel

end RankFourClusteredBlocks
