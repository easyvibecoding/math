import Mathlib.Tactic

namespace RankFourSupportCertificates

abbrev Profile := List (List Nat)
abbrev Lines := List (ℚ × ℚ)

structure Outer where
  slopes : List ℚ
  intercepts : ℚ × ℚ
  directions : List ℚ

structure Entry where
  paths : Profile
  negative : Outer
  aboveOne : Outer
  middleNoLeft : Lines
  middleNoRight : Lines

def edgePairs (paths : Profile) : List (Nat × Nat) :=
  paths.flatMap fun path =>
    (path.zip (path.drop 1)).map fun (v,w) => (min v w,max v w)

def tail (types : List (List Nat)) (color : Nat) : List Nat :=
  (List.range 4).filter fun v => v != color && (types[v]!).contains color

def tailOrders : List Nat → List (List Nat)
  | [] => [[]]
  | [a] => [[a]]
  | [a,b] => [[a,b], [b,a]]
  | [a,b,c] => [[a,b,c], [a,c,b], [b,a,c], [b,c,a], [c,a,b], [c,b,a]]
  | _ => []

def distinctPairs : List (Nat × Nat) → Bool
  | [] => true
  | e::rest => !rest.contains e && distinctPairs rest

def profiles : List Profile := do
  let third ← [[0,2], [1,2]]
  let last ← [[0,1], [0,2], [1,2]]
  let types := [[0,1], [0,1], third, last]
  let p ← tailOrders (tail types 0)
  let q ← tailOrders (tail types 1)
  let r ← tailOrders (tail types 2)
  let profile := [0::p, 1::q, 2::r]
  if distinctPairs (edgePairs profile) then [profile] else []

def abscissa (lines : Lines) (v w : Nat) : ℚ :=
  ((lines[w]!).2 - (lines[v]!).2) / ((lines[v]!).1 - (lines[w]!).1)

def transverse (p : Profile) (lines : Lines) : Bool :=
  (edgePairs p).all fun (v,w) => (lines[v]!).1 != (lines[w]!).1

def block (path : List Nat) (a : ℚ) (lines : Lines) (v i : Nat) : List ℚ :=
  [if i = 0 then a else abscissa lines v (path[i-1]!),
   if i+1 = path.length then a else abscissa lines v (path[i+1]!)]

def blocks (paths : Profile) (anchors : List ℚ) (lines : Lines) (v : Nat) :
    List (List ℚ) :=
  (List.range 3).filterMap fun color =>
    let path := paths[color]!
    let index := path.idxOf v
    if index < path.length then some (block path (anchors[color]!) lines v index) else none

def differences (paths : Profile) (anchors : List ℚ) (lines : Lines) (v : Nat) :
    List ℚ :=
  let b := blocks paths anchors lines v
  (b[0]!).flatMap fun x => (b[1]!).map fun y => y-x

def rooted (slopes anchors : List ℚ) (b : ℚ) : Lines :=
  ((slopes.take 3).zipWith (fun m a => (m,-m*a)) anchors) ++ [(slopes[3]!, b)]

def outerCheck (paths : Profile) (a0 a1 : List ℚ) (o : Outer) : Bool :=
  let start := rooted o.slopes a0 o.intercepts.1
  let growth := rooted o.slopes a1 o.intercepts.2
  (o.slopes.length == 4) && ((o.slopes.take 3).all (· != 0)) &&
  (o.directions.length == 4) && (o.directions.all fun s => s == 1 || s == -1) &&
  transverse paths start &&
  ((List.range 4).all fun v =>
    let ds0 := differences paths a0 start v
    let ds1 := differences paths a1 growth v
    let s := o.directions[v]!
    ((ds0.zip ds1).all fun (d,e) => decide (0 ≤ s*d ∧ 0 ≤ s*e ∧ 0 < s*(d+e))))

def middleCheck (paths : Profile) (lines : Lines) (noLeft : Bool) : Bool :=
  let anchors : List ℚ := [0,1,1/2]
  (lines.length == 4) && transverse paths lines &&
  ((List.range 3).all fun v =>
    let (m,b) := lines[v]!
    m != 0 && m*(anchors[v]!) + b == 0) &&
  ((edgePairs paths).all fun (v,w) =>
    if noLeft then decide (0 ≤ abscissa lines v w) else decide (abscissa lines v w ≤ 1)) &&
  ((List.range 4).all fun v =>
    let ds := differences paths anchors lines v
    ds.all (fun x => decide (0 < x)) || ds.all (fun x => decide (x < 0)))

def checkEntry (entry : Entry) : Bool :=
  outerCheck entry.paths [0,1,0] [0,0,-1] entry.negative &&
  outerCheck entry.paths [0,1,1] [0,0,1] entry.aboveOne &&
  middleCheck entry.paths entry.middleNoLeft true &&
  middleCheck entry.paths entry.middleNoRight false

theorem positiveBeyondEndpoint (base growth s : ℝ) (hb : 0 ≤ base)
    (hg : 0 ≤ growth) (hpos : 0 < base + growth) (hs : 0 < s) :
    0 < base + s*growth := by
  rcases lt_or_eq_of_le hb with hb' | hb'
  · linarith [mul_nonneg hs.le hg]
  · have hg' : 0 < growth := by linarith
    linarith [mul_pos hs hg']

noncomputable def project (μ x : ℝ) : ℝ := μ*x/(1+(μ-1)*x)

theorem projectStrictMono (μ x y : ℝ) (hμ : 0 < μ) (hxy : x < y)
    (hx : 0 < 1+(μ-1)*x) (hy : 0 < 1+(μ-1)*y) :
    project μ x < project μ y := by
  apply (div_lt_div_iff₀ hx hy).2
  nlinarith only [mul_pos hμ (sub_pos.mpr hxy)]

end RankFourSupportCertificates
