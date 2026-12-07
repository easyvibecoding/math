import Mathlib.Tactic

namespace RankFourCyclicBlocks

private def otherOccurrence (v : Nat) : Nat :=
  if v % 2 == 0 then v+1 else v-1

private def between (a b c : Nat) : Bool :=
  let distance := fun x => (x + 6 - a) % 6
  decide (0 < distance c ∧ distance c < distance b)

private def toward (circle : List Nat) (i j : Nat) : Bool :=
  let a := circle.idxOf i
  let b := circle.idxOf j
  let a' := circle.idxOf (otherOccurrence i)
  let b' := circle.idxOf (otherOccurrence j)
  let cross := between a a' b != between a a' b'
  ((a+1)%6 == b) ^^ cross

private def pair (a b : Nat) (reverse : Bool) : List Nat :=
  if reverse then [b,a] else [a,b]

private def options : List Bool := [false,true]

private def twoCrossed : List (List Nat) := do
  let pairFlip ← options
  let componentFlip ← options
  let direct := pair 1 3 pairFlip
  pure ([0,4,2] ++ (if componentFlip then 5::direct else direct++[5]))

private def threeCrossed : List (List Nat) := do
  let x ← options
  let y ← options
  let z ← options
  let swap ← options
  let X := pair 0 2 x
  let Y := pair 3 4 y
  let Z := pair 5 1 z
  pure (X ++ (if swap then Z ++ Y else Y ++ Z))

theorem sameBlockTurn :
    (twoCrossed.all fun w => toward w 0 4 == toward w 2 4) = true := by
  decide +kernel

theorem differentBlockTurns :
    (threeCrossed.all fun w =>
      toward w 2 0 != toward w 5 1 &&
      toward w 0 2 != toward w 4 3 &&
      toward w 3 4 != toward w 1 5) = true := by
  decide +kernel

theorem beforeChordMidpoint {a b : ℝ} (h : a^2 < b^2) :
    a/(a-b) < 1/2 := by
  have nonzero : a-b ≠ 0 := by
    intro eq
    have same : a=b := by linarith
    rw [same] at h
    exact (lt_irrefl _) h
  have factor : (a+b)*(a-b)<0 := by
    nlinarith only [h]
  have ratio : (a+b)/(a-b)<0 := by
    rcases mul_neg_iff.mp factor with ⟨l,r⟩ | ⟨l,r⟩
    · exact div_neg_of_pos_of_neg l r
    · exact div_neg_of_neg_of_pos l r
  have identity : a/(a-b) = ((a+b)/(a-b)+1)/2 := by
    field_simp [nonzero]; ring
  linarith

theorem modularInvolutionExpression (i h : ℤ) :
    let g := 2*h+1
    let a := 1-2*g
    a*(a*i+g)+g-i = (2*g*h)*(4*i-2) := by
  dsimp
  ring

theorem modularSeparationBound (h : ℝ) (hh : 2≤h) :
    22*(2*(2*h+1)*h) < 28*(2*h)^2 := by
  have f : 0 ≤ h*(h-2) := mul_nonneg (by linarith) (by linarith)
  nlinarith only [f,hh]

theorem outerBoundaryBound (b opposite : ℕ)
    (triangles : b + 3*opposite = 2*(b+3))
    (distinctOppositeFaces : b ≤ opposite) : b ≤ 3 := by
  omega

theorem interiorCountInDisk (interior boundary edges faces : ℕ)
    (quartic : edges = 2*(interior+boundary))
    (localTriangles : 3*faces = 4*interior+3*boundary)
    (euler : interior+boundary+faces = edges+1) : interior = 3 := by
  omega

private def gapEdges (odd : Bool) : List (Nat × Nat) :=
  [(0,2),(3,4),(0,3)] ++ if odd then [(1,5),(2,4)] else [(1,4),(2,5)]

private def reachable (edges : List (Nat × Nat)) (start : Nat) : List Nat :=
  (List.range 6).foldl (fun seen _ => seen ++
    (edges.flatMap fun (a,b) =>
      (if seen.contains a then [b] else []) ++ (if seen.contains b then [a] else [])))
    [start]

theorem evenGapHasOnlyTheThroughPath :
    ((List.range 6).all (fun k => (reachable (gapEdges false) 1).contains k)) = true := by
  decide +kernel

theorem oddGapHasAnAdditionalComponent :
    ((List.range 6).filter (fun k => (reachable (gapEdges true) 1).contains k)) = [1,5] ∧
    ((List.range 6).filter (fun k => (reachable (gapEdges true) 0).contains k)) = [0,2,3,4] := by
  decide +kernel

end RankFourCyclicBlocks
