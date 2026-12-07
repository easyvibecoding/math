import Mathlib.Tactic
import Mathlib.Data.Sign

namespace RankFourSharedSubdivision

private def rankOrder (label : String) : List Nat :=
  label.toList.map fun digit => digit.toNat - '0'.toNat

private def permutationOfSeven (order : List Nat) : Bool :=
  order.length == 7 && (List.range 7).all order.contains

private def before (order : List Nat) (u v : Nat) : Bool := order.idxOf u < order.idxOf v

private def squareBase (step j : Nat) (slope intercept : String) : Bool :=
  let first := rankOrder slope
  let second := rankOrder intercept
  let k := j + step
  let cutStarts := [0, j]
  let kept := (List.range 7).filter fun i => !cutStarts.contains i
  let agree := fun i v => before first i v == before second i v
  permutationOfSeven first && permutationOfSeven second &&
    (kept.all fun i => agree i ((i + step) % 7)) &&
    ((List.range 7).all fun i => !agree i ((i + 3 - step) % 7)) &&
    before first 0 j && before first 0 k && before first step j && before first step k

/-- Six explicit seven-line order pairs are the positive subdivision bases. -/
theorem positiveBases :
    squareBase 1 2 "0561234" "3154206" = true ∧
    squareBase 1 3 "0213564" "5420361" = true ∧
    squareBase 1 4 "0215643" "4235061" = true ∧
    squareBase 1 5 "0216435" "4250361" = true ∧
    squareBase 2 3 "0215436" "1324605" = true ∧
    squareBase 2 4 "0132546" "2143605" = true := by
  decide


noncomputable def signInteger (a : ℝ) : ℤ := SignType.sign a

private theorem signInteger_mul (a b : ℝ) :
    signInteger (a * b) = signInteger a * signInteger b := by
  simp [signInteger, sign_mul]

private theorem signInteger_neg (a : ℝ) : signInteger (-a) = -signInteger a := by
  simp [signInteger, Left.sign_neg, SignType.coe_neg]

private theorem signInteger_positive {a : ℝ} (h : 0 < a) : signInteger a = 1 := by
  simp [signInteger, sign_pos h]

private theorem signInteger_square {a : ℝ} (h : a ≠ 0) :
    signInteger a * signInteger a = 1 := by
  rw [← signInteger_mul]
  exact signInteger_positive (mul_self_pos.mpr h)

private theorem signInteger_nonzero {a : ℝ} (h : a ≠ 0) : signInteger a ≠ 0 := by
  intro hz
  have hsq := signInteger_square h
  simp [hz] at hsq

def determinant (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Passing a surviving far chord reverses the normalized adjacent turn. -/
theorem chordTurnSign (u v w : ℝ × ℝ) (a b : ℝ) (hb : b ≠ 0)
    (chord : v = (a * u.1 - b * w.1, a * u.2 - b * w.2)) :
    signInteger (determinant v w) =
      -(signInteger a * signInteger b * signInteger (determinant u v)) := by
  have left : determinant u v = -b * determinant u w := by
    rw [chord]
    unfold determinant
    ring
  have right : determinant v w = a * determinant u w := by
    rw [chord]
    unfold determinant
    ring
  rw [left, right, signInteger_mul, signInteger_mul, signInteger_neg]
  calc
    _ = signInteger a * signInteger (determinant u w) *
         (signInteger b * signInteger b) := by rw [signInteger_square hb, mul_one]
    _ = _ := by ring


private theorem receivingTurnProduct
    (d₀ d₁ d₂ d₃ m₀ m₁ m₂ m₃ x y h k : ℝ)
    (px : 0 < x * y)
    (left : x * (m₀ - m₁) = h) (right : y * (m₂ - m₃) = k) :
    signInteger (determinant (d₀, d₀ * m₀) (d₁, d₁ * m₁)) *
        signInteger (determinant (d₂, d₂ * m₂) (d₃, d₃ * m₃)) =
      (signInteger d₀ * signInteger d₁ * signInteger d₂ * signInteger d₃) *
        (signInteger h * signInteger k) := by
  have product : (x * y) * ((m₁ - m₀) * (m₃ - m₂)) = h * k := by
    calc
      _ = (x * (m₀ - m₁)) * (y * (m₂ - m₃)) := by ring
      _ = _ := by rw [left, right]
  have gapSigns := congrArg signInteger product
  simp only [signInteger_mul, signInteger_positive px, one_mul] at gapSigns
  have eq₀ : determinant (d₀, d₀ * m₀) (d₁, d₁ * m₁) = d₀ * d₁ * (m₁ - m₀) := by
    unfold determinant
    ring
  have eq₁ : determinant (d₂, d₂ * m₂) (d₃, d₃ * m₃) = d₂ * d₃ * (m₃ - m₂) := by
    unfold determinant
    ring
  simp only [eq₀, eq₁, signInteger_mul]
  calc
    _ = signInteger d₀ * signInteger d₁ * signInteger d₂ * signInteger d₃ *
          (signInteger (m₁ - m₀) * signInteger (m₃ - m₂)) := by ring
    _ = _ := by rw [gapSigns]

/-- The two aligned contact groups at the receiving line give the positive turn product. -/
theorem receivingTurnSign
    (d₀ d₁ d₂ d₃ m₀ m₁ m₂ m₃ x y h k : ℝ)
    (px : 0 < x * y) (hh : 0 < h) (hk : 0 < k)
    (left : x * (m₀ - m₁) = h) (right : y * (m₂ - m₃) = k) :
    signInteger (determinant (d₀, d₀ * m₀) (d₁, d₁ * m₁)) *
        signInteger (determinant (d₂, d₂ * m₂) (d₃, d₃ * m₃)) =
      signInteger d₀ * signInteger d₁ * signInteger d₂ * signInteger d₃ := by
  rw [receivingTurnProduct d₀ d₁ d₂ d₃ m₀ m₁ m₂ m₃ x y h k px left right,
    signInteger_positive hh, signInteger_positive hk, mul_one, mul_one]

/-- Inner and outer groups give opposite signs for the two height differences. -/
theorem receivingOppositeTurnSign
    (d₀ d₁ d₂ d₃ m₀ m₁ m₂ m₃ x y h k : ℝ)
    (px : 0 < x * y) (hh : h < 0) (hk : 0 < k)
    (left : x * (m₀ - m₁) = h) (right : y * (m₂ - m₃) = k) :
    signInteger (determinant (d₀, d₀ * m₀) (d₁, d₁ * m₁)) *
        signInteger (determinant (d₂, d₂ * m₂) (d₃, d₃ * m₃)) =
      -(signInteger d₀ * signInteger d₁ * signInteger d₂ * signInteger d₃) := by
  have minus : signInteger h = -1 := by simp [signInteger, sign_neg hh]
  rw [receivingTurnProduct d₀ d₁ d₂ d₃ m₀ m₁ m₂ m₃ x y h k px left right,
    minus, signInteger_positive hk, mul_one, mul_neg_one]


private theorem parityOfTurns (n : Nat) (ge : 5 ≤ n)
    (s δ : Nat → ℤ) (unit : ∀ i, s i * s i = 1)
    (wrap : s n = s 0)
    (chords : ∀ i, 1 ≤ i → i + 2 ≤ n → δ (i + 1) = -(s i * s (i + 2) * δ i)) :
    δ (n - 1) * s (n - 1) * s 0 = (-1 : ℤ) ^ (n - 2) * (δ 1 * s 1 * s 2) := by
  let t := fun i => δ i * s i * s (i + 1)
  have flip (i : Nat) (lower : 1 ≤ i) (upper : i + 2 ≤ n) : t (i + 1) = -t i := by
    dsimp [t]
    rw [chords i lower upper]
    calc
      _ = -(δ i * s i * s (i + 1)) * (s (i + 2) * s (i + 2)) := by ring
      _ = _ := by rw [unit, mul_one]
  have chain (k : Nat) (upper : k + 2 ≤ n) : t (k + 1) = (-1 : ℤ) ^ k * t 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have shift : k.succ + 1 = k + 1 + 1 := by omega
      rw [shift, flip (k + 1) (by omega) (by omega), ih (by omega), pow_succ]
      ring
  have target := chain (n - 2) (by omega)
  have index : n - 2 + 1 = n - 1 := by omega
  have wraps : n - 1 + 1 = n := by omega
  rw [index] at target
  simpa only [t, wraps, wrap] using target

private theorem normalizedNonzero
    (s δ : Nat → ℤ) (unit : ∀ i, s i * s i = 1) (nonzero : δ 1 ≠ 0) :
    δ 1 * s 1 * s 2 ≠ 0 := by
  have nz (i : Nat) : s i ≠ 0 := by
    intro h
    have u := unit i
    simp [h] at u
  exact mul_ne_zero (mul_ne_zero nonzero (nz 1)) (nz 2)

/-- Sign obstruction for the aligned groups and odd length. -/
theorem adjacentMissingChords (n : Nat) (ge : 5 ≤ n) (odd : Odd n)
    (s δ : Nat → ℤ) (unit : ∀ i, s i * s i = 1) (nonzero : δ 1 ≠ 0)
    (wrap : s n = s 0)
    (chords : ∀ i, 1 ≤ i → i + 2 ≤ n → δ (i + 1) = -(s i * s (i + 2) * δ i))
    (receiver : δ (n - 1) * s (n - 1) * s 0 = δ 1 * s 1 * s 2) : False := by
  have oddSub : Odd (n - 2) := by
    obtain ⟨k, hk⟩ := odd
    exact ⟨k - 1, by omega⟩
  have target := parityOfTurns n ge s δ unit wrap chords
  rw [oddSub.neg_one_pow, neg_one_mul, receiver] at target
  exact normalizedNonzero s δ unit nonzero (by omega)

/-- The opposite receiving turns conflict with parity on an even cycle. -/
theorem evenRewiredMissingChords (n : Nat) (ge : 6 ≤ n) (even : Even n)
    (s δ : Nat → ℤ) (unit : ∀ i, s i * s i = 1) (nonzero : δ 1 ≠ 0)
    (wrap : s n = s 0)
    (chords : ∀ i, 1 ≤ i → i + 2 ≤ n → δ (i + 1) = -(s i * s (i + 2) * δ i))
    (receiver : δ (n - 1) * s (n - 1) * s 0 = -(δ 1 * s 1 * s 2)) : False := by
  have evenSub : Even (n - 2) := by
    obtain ⟨k, hk⟩ := even
    exact ⟨k - 1, by omega⟩
  have target := parityOfTurns n (by omega) s δ unit wrap chords
  rw [evenSub.neg_one_pow, one_mul, receiver] at target
  exact normalizedNonzero s δ unit nonzero (by omega)

def directedStep (dx slope : ℝ) : ℝ × ℝ := (dx, dx * slope)

/-- The adjacent-far obstruction in affine coordinates. Here indices n - 1 and
0 stand for -1 and 0 in the cyclic order, with index n repeating 0. Each
surviving far contact supplies the indicated two coordinates and block signs. -/
theorem adjacentFarObstruction
    (n : Nat) (ge : 5 ≤ n) (odd : Odd n)
    (dx slope : Nat → ℝ) (s : Nat → ℤ)
    (wrapDx : dx n = dx 0) (wrapSlope : slope n = slope 0) (wrapS : s n = s 0)
    (unit : ∀ i, s i * s i = 1)
    (nondegenerate :
      determinant (directedStep (dx 1) (slope 1)) (directedStep (dx 2) (slope 2)) ≠ 0)
    (x y h k : ℝ) (px : 0 < x * y) (hh : 0 < h) (hk : 0 < k)
    (left : x * (slope (n - 1) - slope 0) = h)
    (right : y * (slope 1 - slope 2) = k)
    (side : ∀ i ∈ [n - 1, 0, 1, 2], s i = -signInteger x * signInteger (dx i))
    (far : ∀ i, 1 ≤ i → i + 2 ≤ n → ∃ a b : ℝ,
      b ≠ 0 ∧ signInteger a = s i ∧ signInteger b = s (i + 2) ∧
      directedStep (dx (i + 1)) (slope (i + 1)) =
        (a * dx i - b * dx (i + 2), a * (dx i * slope i) - b * (dx (i + 2) * slope (i + 2)))) :
    False := by
  let v := fun i => directedStep (dx i) (slope i)
  let turn := fun i => signInteger (determinant (v i) (v (i + 1)))
  have hturn : turn 1 ≠ 0 := signInteger_nonzero nondegenerate
  have turnSq : turn 1 * turn 1 = 1 := signInteger_square nondegenerate
  have chordFormula (i : Nat) (lo : 1 ≤ i) (hi : i + 2 ≤ n) :
      turn (i + 1) = -(s i * s (i + 2) * turn i) := by
    obtain ⟨a, b, hb, haS, hbS, step⟩ := far i lo hi
    have eq := chordTurnSign (v i) (v (i + 1)) (v (i + 2)) a b hb step
    exact haS ▸ hbS ▸ eq
  have endpoint : turn (n - 1) = signInteger (determinant (v (n - 1)) (v 0)) := by
    have wraps : n - 1 + 1 = n := by omega
    simp [turn, v, wraps, wrapDx, wrapSlope]
  have turning := receivingTurnSign (dx (n - 1)) (dx 0) (dx 1) (dx 2)
    (slope (n - 1)) (slope 0) (slope 1) (slope 2) x y h k px hh hk left right
  have turnProduct : turn (n - 1) * turn 1 =
      signInteger (dx (n - 1)) * signInteger (dx 0) * signInteger (dx 1) * signInteger (dx 2) := by
    rw [endpoint]
    exact turning
  have nx : x ≠ 0 := by
    intro hz
    simp [hz] at px
  have sideProduct :
      s (n - 1) * s 0 * s 1 * s 2 = turn (n - 1) * turn 1 := by
    rw [side (n - 1) (by simp), side 0 (by simp), side 1 (by simp), side 2 (by simp), turnProduct]
    calc
      _ = (signInteger x * signInteger x) * (signInteger x * signInteger x) *
          (signInteger (dx (n - 1)) * signInteger (dx 0) * signInteger (dx 1) *
           signInteger (dx 2)) := by ring
      _ = _ := by rw [signInteger_square nx, one_mul, one_mul]
  have equal : turn (n - 1) * s (n - 1) * s 0 = turn 1 * s 1 * s 2 := by
    calc
      _ = (turn (n - 1) * turn 1) * (s (n - 1) * s 0) * turn 1 := by
        calc
          _ = turn (n - 1) * s (n - 1) * s 0 * (turn 1 * turn 1) := by rw [turnSq, mul_one]
          _ = _ := by ring
      _ = s 1 * s 2 * turn 1 * (s (n - 1) * s (n - 1)) * (s 0 * s 0) := by
        rw [← sideProduct]
        ring
      _ = _ := by
        rw [unit (n - 1), unit 0, mul_one, mul_one]
        ring
  exact adjacentMissingChords n ge odd s turn unit hturn wrapS chordFormula equal

/-- A line through two positive intercepts cannot meet the open negative quadrant. -/
theorem positiveInterceptsExcludeNegativeQuadrant (a b x y : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hx : x < 0) (hy : y < 0) :
    b * x + a * y ≠ a * b := by
  exact ne_of_lt ((add_neg (mul_neg_of_pos_of_neg hb hx) (mul_neg_of_pos_of_neg ha hy)).trans
    (mul_pos ha hb))

/-- The terminal-size estimate from the two kinds of block charges. -/
theorem protectedCountBound (p d g₁ g₂ outside n : ℕ)
    (hd : d ≤ p) (hg₂ : d + 2 * g₂ ≤ p)
    (hexceptional : outside + 6 * g₁ ≤ 4 * p + 8 * d)
    (hcount : n ≤ d + outside + 4 * (g₁ + g₂)) :
    n ≤ 13 * p := by
  omega

/-- The four slope-sign cases in the five-support opening obstruction. -/
theorem noOpenFiveSignPattern (h₁ h₂ m₀ m₁ m₂ m₃ r t : ℝ)
    (nr : r ≠ 0) (nt : t ≠ 0) (q₀₂ : m₀ < m₂) (q₁₃ : m₃ < m₁)
    (rNegative : r < 0 → m₁ < m₀) (tNegative : t < 0 → m₂ < m₃)
    (rPositive : 0 < r → h₂ < h₁) (tPositive : 0 < t → h₁ < h₂)
    (q₁₂a : h₂ < h₁ → m₁ < m₂) (q₁₂b : h₁ < h₂ → m₂ < m₁) : False := by
  rcases nr.lt_or_lt with hr | hr <;> rcases nt.lt_or_lt with ht | ht
  · linarith [rNegative hr, tNegative ht]
  · linarith [rNegative hr, q₁₂b (tPositive ht)]
  · linarith [tNegative ht, q₁₂a (rPositive hr)]
  · linarith [rPositive hr, tPositive ht]

end RankFourSharedSubdivision
