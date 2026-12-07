import Mathlib

namespace AdjacentBlueEnds

abbrev Edge := Nat × Nat

private def edge (a b : Nat) : Edge := if a < b then (a,b) else (b,a)

private def pathEdges (path : List Nat) : List Edge :=
  List.zipWith edge path (path.drop 1)

private def forward (p : List Nat) (e : Edge) : Bool :=
  decide (p.idxOf e.1 < p.idxOf e.2)

private def orderCheck (p q : List Nat) (red blue : List Edge) : Bool :=
  red.all (fun e => forward p e == forward q e) &&
    blue.all (fun e => forward p e != forward q e)

private def retained (p : List Nat) : List Nat := p.filter (· < 3)

private def shiftedRows : List (List Nat × List Nat) :=
  [([0,2,4,1,3],[4,0,3,1,2]),
    ([0,4,1,2,3],[4,0,3,2,1]),
    ([0,4,1,3,2],[2,4,0,3,1]),
    ([2,0,4,1,3],[4,0,3,1,2])]

private def shortenedOrders : List (List Nat × List Nat) := do
  let a ← [0,1,2].permutations'
  let b ← [0,1,2].permutations'
  if forward a (0,1) && forward b (0,1) && forward a (1,2) != forward b (1,2)
  then [(a,b)] else []

theorem shiftedPairComplete :
    shortenedOrders.length = 4 ∧
    (shortenedOrders.all fun (p,q) =>
      shiftedRows.any fun (a,b) => retained a == p && retained b == q &&
        orderCheck a b [(0,3),(3,4),(4,1)] [(1,3),(3,2),(0,4)]) = true := by
  decide +kernel

private def normalizedPaths : List (Nat × Nat × List Nat) := do
  let n ← [4,5,6]
  let c ← (List.range (n/2+1)).filter (2 ≤ ·)
  let blue ← (List.range n).permutations'
  let red := pathEdges ((List.range n).take c) ++ pathEdges ((List.range n).drop c)
  let b := pathEdges blue
  let u := blue.headD n
  let v := blue.getLastD n
  let ports := [(0,c),(c-1,n-1)]
  if u < v && red.contains (u,v) && red.all (fun e => !b.contains e) &&
    ports.any b.contains then [(n,c,blue)] else []

private def baseCheck (n c : Nat) (blue a b : List Nat) : Bool :=
  a.length == n && b.length == n && (List.range n).all a.contains && (List.range n).all b.contains &&
  (max (a.idxOf 0) (a.idxOf c) < min (a.idxOf (c-1)) (a.idxOf (n-1))) &&
  orderCheck a b (pathEdges ((List.range n).take c) ++ pathEdges ((List.range n).drop c))
    (pathEdges blue)

private def baseRows : List (Nat × Nat × List Nat × List Nat × List Nat) := [
  (5, 2, [2, 0, 4, 1, 3], [0, 2, 1, 3, 4], [2, 3, 4, 0, 1]),
  (5, 2, [2, 1, 4, 0, 3], [0, 3, 2, 1, 4], [3, 4, 0, 1, 2]),
  (5, 2, [3, 0, 2, 1, 4], [2, 3, 0, 4, 1], [0, 1, 2, 3, 4]),
  (5, 2, [3, 1, 2, 0, 4], [2, 0, 4, 3, 1], [4, 0, 1, 2, 3]),
  (6, 2, [2, 0, 4, 1, 5, 3], [0, 2, 1, 3, 5, 4], [2, 5, 3, 4, 0, 1]),
  (6, 2, [2, 4, 0, 5, 1, 3], [0, 2, 1, 4, 3, 5], [4, 2, 3, 5, 0, 1]),
  (6, 2, [2, 4, 1, 5, 0, 3], [0, 2, 1, 4, 3, 5], [4, 2, 3, 5, 0, 1]),
  (6, 2, [2, 5, 1, 4, 0, 3], [0, 2, 1, 3, 5, 4], [5, 2, 3, 4, 0, 1]),
  (6, 2, [3, 0, 2, 5, 1, 4], [0, 2, 1, 3, 5, 4], [5, 2, 3, 0, 4, 1]),
  (6, 2, [3, 0, 5, 1, 2, 4], [0, 3, 2, 1, 4, 5], [3, 4, 5, 0, 1, 2]),
  (6, 2, [3, 1, 5, 0, 2, 4], [0, 2, 1, 4, 3, 5], [4, 2, 3, 5, 0, 1]),
  (6, 2, [3, 1, 5, 2, 0, 4], [0, 2, 1, 3, 5, 4], [5, 2, 3, 4, 0, 1]),
  (6, 2, [3, 5, 0, 2, 1, 4], [2, 0, 1, 4, 3, 5], [4, 5, 0, 1, 2, 3]),
  (6, 2, [3, 5, 1, 2, 0, 4], [2, 0, 1, 4, 3, 5], [4, 0, 5, 1, 2, 3]),
  (6, 2, [4, 0, 2, 1, 3, 5], [2, 0, 4, 3, 1, 5], [4, 0, 1, 2, 5, 3]),
  (6, 2, [4, 1, 2, 0, 3, 5], [2, 3, 0, 5, 4, 1], [0, 1, 2, 5, 3, 4]),
  (6, 2, [4, 1, 3, 0, 2, 5], [0, 2, 1, 3, 5, 4], [5, 2, 3, 0, 4, 1]),
  (6, 2, [4, 2, 0, 3, 1, 5], [0, 2, 1, 4, 3, 5], [4, 2, 3, 0, 5, 1]),
  (6, 3, [0, 3, 5, 2, 4, 1], [0, 1, 3, 2, 5, 4], [5, 3, 0, 4, 1, 2]),
  (6, 3, [0, 4, 2, 5, 3, 1], [0, 1, 3, 2, 5, 4], [5, 3, 4, 0, 1, 2]),
  (6, 3, [1, 4, 0, 3, 5, 2], [0, 1, 3, 2, 5, 4], [5, 3, 4, 0, 1, 2]),
  (6, 3, [1, 5, 3, 0, 4, 2], [0, 1, 3, 2, 5, 4], [5, 3, 4, 0, 1, 2]),
  (6, 3, [3, 0, 2, 5, 1, 4], [0, 3, 2, 1, 4, 5], [3, 4, 5, 2, 0, 1]),
  (6, 3, [3, 1, 5, 2, 0, 4], [0, 4, 3, 2, 1, 5], [4, 5, 2, 0, 1, 3]),
  (6, 3, [4, 1, 3, 0, 2, 5], [1, 0, 3, 2, 4, 5], [3, 4, 1, 5, 2, 0]),
  (6, 3, [4, 2, 0, 3, 1, 5], [1, 0, 3, 2, 4, 5], [3, 4, 5, 1, 2, 0])
]

set_option maxHeartbeats 3000000 in
theorem smallBaseComplete :
    normalizedPaths.length = 26 ∧
      (normalizedPaths.all fun (n,c,path) =>
        baseRows.any fun (m,k,blue,a,b) =>
          n == m && c == k && path == blue && baseCheck n c blue a b) = true := by
  decide +kernel

end AdjacentBlueEnds
