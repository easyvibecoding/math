import Mathlib.Tactic

namespace RankFourTailFrames

def flipped (mask i : Nat) : Bool := mask / 2^i % 2 == 1

def turn (mask i : Nat) : Nat := i + if flipped mask i then 4 else 0

def spin (xs : List Nat) (n : Nat) : List Nat := xs.drop n ++ xs.take n

def opposite (xs : List Nat) : Nat :=
  if xs[0]! = 0 then 4+xs[2]!
  else if xs[1]! = 0 then 4+xs[3]!
  else if xs[2]! = 0 then 4+xs[0]!
  else 4+xs[1]!

def wideGaps (mask : Nat) (xs : List Nat) : List Nat :=
  (List.range xs.length).filter fun i =>
    let j := (i + xs.length - 1) % xs.length
    (turn mask xs[i]! + 8 - turn mask xs[j]!) % 8 > 4

def rayStates (mask : Nat) : List Nat :=
  let labels := List.range 4
  let ordered := labels.filter (fun i => !flipped mask i) ++ labels.filter (flipped mask)
  match wideGaps mask ordered with
  | [] => opposite ordered :: ordered.filter (fun i => (wideGaps mask (ordered.erase i)).isEmpty)
  | start :: _ =>
    let h := spin ordered start
    [opposite h, opposite [h[0]!,h[1]!,h[3]!,h[2]!],h[1]!,h[2]!]

def flip (mask i : Nat) : Nat :=
  if flipped mask i then mask - 2^i else mask + 2^i

def distinctStates (xs : List Nat) : Nat :=
  ((List.range 8).filter xs.contains).length

theorem fiveStatesWithOneChoice :
    (List.range 16).all (fun mask => (List.range 4).all fun i =>
      5 ≤ distinctStates (rayStates mask ++ rayStates (flip mask i))) = true := by
  decide +kernel

theorem allStatesWithTwoChoices :
    (List.range 16).all (fun mask => (List.range 4).all fun i =>
      ((List.range 4).erase i).all fun j =>
        distinctStates (rayStates mask ++ rayStates (flip mask i) ++ rayStates (flip mask j) ++
          rayStates (flip (flip mask i) j)) == 7) = true := by
  decide +kernel

theorem positiveBarycentricDenominator {s t u a b c : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hu : 0 < u)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : a+b+c=1) :
    0 < a*s+b*t+c*u := by
  let m := min s (min t u)
  have hm : 0 < m := lt_min hs (lt_min ht hu)
  have h₁ := mul_nonneg ha (sub_nonneg.mpr (min_le_left s (min t u)))
  have h₂ := mul_nonneg hb (sub_nonneg.mpr ((min_le_right s (min t u)).trans (min_le_left t u)))
  have h₃ := mul_nonneg hc (sub_nonneg.mpr ((min_le_right s (min t u)).trans (min_le_right t u)))
  change 0 ≤ a*(s-m) at h₁
  change 0 ≤ b*(t-m) at h₂
  change 0 ≤ c*(u-m) at h₃
  have eqn : a*s+b*t+c*u = m + (a*(s-m)+b*(t-m)+c*(u-m)) := by
    linear_combination m*h
  rw [eqn]
  exact add_pos_of_pos_of_nonneg hm (add_nonneg (add_nonneg h₁ h₂) h₃)

#print axioms fiveStatesWithOneChoice
#print axioms allStatesWithTwoChoices
#print axioms positiveBarycentricDenominator

end RankFourTailFrames
