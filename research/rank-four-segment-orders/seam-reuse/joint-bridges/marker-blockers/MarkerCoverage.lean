import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace RankFourMarkerCoverage

private abbrev Chord := Nat × Nat
private abbrev Matching := List Chord

private def allowed (i j : Nat) : Bool :=
  decide (i + 1 < j ∧ ¬ (i = 0 ∧ j = 7))

private def enumerate : Nat → List Nat → List Matching
  | 0, _ => [[]]
  | _+1, [] => [[]]
  | n+1, i :: rest =>
    enumerate n rest ++ ((rest.filter (allowed i)).flatMap fun j =>
      (enumerate n (rest.erase j)).map ((i, j) :: ·))

private def chords : List Chord :=
  (List.range 8).flatMap fun i =>
    ((List.range 8).filter (allowed i)).map (i, ·)

private def occupied (matching : Matching) (v : Nat) : Bool :=
  matching.any fun (i, j) => i == v || j == v

private def maximal (matching : Matching) : Bool :=
  chords.all fun (i, j) => occupied matching i || occupied matching j

private def allMatchings : List Matching := enumerate 8 (List.range 8)
private def maximalMatchings : List Matching := allMatchings.filter maximal

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem markerMatchingCounts :
    allMatchings.length = 326 ∧
    maximalMatchings.length = 71 ∧
    (maximalMatchings.filter fun m => m.length == 3).length = 40 ∧
    (maximalMatchings.filter fun m => m.length == 4).length = 31 := by
  decide

#print axioms markerMatchingCounts

end RankFourMarkerCoverage
