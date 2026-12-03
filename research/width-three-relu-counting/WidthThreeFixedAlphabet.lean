import Mathlib

namespace WidthThreeFixedAlphabet

noncomputable section

def relu (x : ℝ) : ℝ := max 0 x

def clip (x : ℝ) : ℝ := min 1 (relu x)

def foldOrbit (x : ℝ) : ℝ := min 1 |4 * x - 2|

def digit (x : ℝ) : ℝ := clip (16 * x - 7)

def Interior (x : ℝ) : Prop := 1 / 3 ≤ x ∧ x ≤ 2 / 3

def branch (b : Bool) (y : ℝ) : ℝ :=
  if b then (2 + y) / 4 else (2 - y) / 4

def readDigit (x : ℝ) : Bool := if 1 / 2 ≤ x then true else false

def bitValue (b : Bool) : ℝ := if b then 1 else 0

theorem interior_half : Interior (1 / 2) := by
  norm_num [Interior]

theorem branch_interior (b : Bool) {y : ℝ} (hy : Interior y) :
    Interior (branch b y) := by
  obtain ⟨hlo, hhi⟩ := hy
  cases b <;> simp [branch, Interior] <;> constructor <;> linarith

theorem fold_branch (b : Bool) {y : ℝ} (hy : Interior y) :
    foldOrbit (branch b y) = y := by
  obtain ⟨hlo, hhi⟩ := hy
  cases b
  · have he : 4 * ((2 - y) / 4) - 2 = -y := by ring
    simp [branch, foldOrbit, he, abs_of_nonneg (show 0 ≤ y by linarith),
      min_eq_right (show y ≤ 1 by linarith)]
  · have he : 4 * ((2 + y) / 4) - 2 = y := by ring
    simp [branch, foldOrbit, he, abs_of_nonneg (show 0 ≤ y by linarith),
      min_eq_right (show y ≤ 1 by linarith)]

theorem digit_branch (b : Bool) {y : ℝ} (hy : Interior y) :
    digit (branch b y) = bitValue b := by
  obtain ⟨hlo, hhi⟩ := hy
  cases b
  · have h : 16 * ((2 - y) / 4) - 7 ≤ 0 := by linarith
    norm_num [branch, digit, bitValue, clip, relu, max_eq_left h]
  · have h : 1 ≤ 16 * ((2 + y) / 4) - 7 := by linarith
    have hp : 0 ≤ 16 * ((2 + y) / 4) - 7 := by linarith
    change min 1 (max 0 (16 * ((2 + y) / 4) - 7)) = 1
    rw [max_eq_right hp, min_eq_left h]

theorem read_branch (b : Bool) {y : ℝ} (hy : Interior y) :
    readDigit (branch b y) = b := by
  obtain ⟨hlo, hhi⟩ := hy
  cases b
  · have h : ¬(1 / 2 : ℝ) ≤ (2 - y) / 4 := by linarith
    change (if (1 / 2 : ℝ) ≤ (2 - y) / 4 then true else false) = false
    exact if_neg h
  · have h : (1 / 2 : ℝ) ≤ (2 + y) / 4 := by linarith
    change (if (1 / 2 : ℝ) ≤ (2 + y) / 4 then true else false) = true
    exact if_pos h

theorem branch_fold {x : ℝ} (h : Interior (foldOrbit x)) :
    branch (readDigit x) (foldOrbit x) = x := by
  have habs : |4 * x - 2| = foldOrbit x := by
    by_cases h' : |4 * x - 2| ≤ 1
    · simp [foldOrbit, min_eq_right h']
    · have ht : foldOrbit x = 1 := min_eq_left (le_of_not_ge h')
      linarith [h.2]
  by_cases hx : (1 / 2 : ℝ) ≤ x
  · have hlin : 0 ≤ 4 * x - 2 := by linarith
    rw [abs_of_nonneg hlin] at habs
    rw [readDigit, if_pos hx]
    change (2 + foldOrbit x) / 4 = x
    linarith
  · have hlin : 4 * x - 2 ≤ 0 := by linarith
    rw [abs_of_nonpos hlin] at habs
    rw [readDigit, if_neg hx]
    change (2 - foldOrbit x) / 4 = x
    linarith

def encode : List Bool → ℝ → ℝ
  | [], y => y
  | b :: bs, y => branch b (encode bs y)

def decode : ℕ → ℝ → List Bool
  | 0, _ => []
  | n + 1, x => readDigit x :: decode n (foldOrbit x)

theorem decode_length (n : ℕ) (x : ℝ) : (decode n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [decode, ih]

def run : List ℝ → ℝ → ℝ × ℝ
  | [], x => (x, 0)
  | a :: as, x =>
    let tail := run as (foldOrbit x)
    (tail.1, a * digit x + tail.2)

def selectedSum : List ℝ → List Bool → ℝ
  | a :: as, b :: bs => a * bitValue b + selectedSum as bs
  | _, _ => 0

theorem encode_interior (word : List Bool) {y : ℝ} (hy : Interior y) :
    Interior (encode word y) := by
  induction word with
  | nil => exact hy
  | cons b bs ih => exact branch_interior b ih

theorem decode_encode (word : List Bool) {y : ℝ} (hy : Interior y) :
    decode word.length (encode word y) = word := by
  induction word with
  | nil => rfl
  | cons b bs ih =>
    have ht := encode_interior bs hy
    simp [encode, decode, fold_branch b ht, read_branch b ht, ih]

theorem run_encode (weights : List ℝ) (word : List Bool) {y : ℝ}
    (hy : Interior y) (hn : weights.length = word.length) :
    run weights (encode word y) = (y, selectedSum weights word) := by
  induction weights generalizing word with
  | nil =>
    cases word with
    | nil => rfl
    | cons => simp at hn
  | cons a as ih =>
    cases word with
    | nil => simp at hn
    | cons b bs =>
      have ht := encode_interior bs hy
      simp only [List.length_cons, Nat.succ.injEq] at hn
      simp [encode, run, selectedSum, fold_branch b ht, digit_branch b ht, ih bs hn]

theorem run_decode (weights : List ℝ) {x : ℝ} (ht : Interior (run weights x).1) :
    Interior x ∧
    encode (decode weights.length x) (run weights x).1 = x ∧
    selectedSum weights (decode weights.length x) = (run weights x).2 := by
  induction weights generalizing x with
  | nil => exact ⟨ht, rfl, rfl⟩
  | cons a as ih =>
    have ht' : Interior (run as (foldOrbit x)).1 := ht
    obtain ⟨hi, he, hs⟩ := ih ht'
    have hb := branch_fold hi
    have hd := digit_branch (readDigit x) hi
    rw [hb] at hd
    refine ⟨hb ▸ branch_interior (readDigit x) hi, ?_, ?_⟩
    · simp [encode, decode, run, he, hb]
    · simp [selectedSum, decode, run, hs, hd]

def score (weights : List ℝ) (target x : ℝ) : ℝ :=
  let result := run weights x
  clip (4 * |2 * result.1 - 1| + |result.2 - target|)

theorem score_zero (weights : List ℝ) (target x : ℝ) :
    score weights target x = 0 ↔ (run weights x).1 = 1 / 2 ∧ (run weights x).2 = target := by
  let r := run weights x
  have ha : 0 ≤ 4 * |2 * r.1 - 1| + |r.2 - target| := by positivity
  change clip (4 * |2 * r.1 - 1| + |r.2 - target|) = 0 ↔ _
  rw [clip, relu, max_eq_right ha, min_eq_iff]
  constructor
  · rintro (h | h)
    · norm_num at h
    · have h1 : |2 * r.1 - 1| = 0 := by linarith [abs_nonneg (2 * r.1 - 1), abs_nonneg (r.2 - target)]
      have h2 : |r.2 - target| = 0 := by linarith [abs_nonneg (2 * r.1 - 1), abs_nonneg (r.2 - target)]
      rw [abs_eq_zero] at h1 h2
      change r.1 = 1 / 2 ∧ r.2 = target
      constructor <;> linarith
  · intro h
    change r.1 = 1 / 2 ∧ r.2 = target at h
    right
    norm_num [h.1, h.2]

theorem zeros_iff_unique_word (weights : List ℝ) (target x : ℝ) :
    score weights target x = 0 ↔
      ∃! word : List Bool,
        word.length = weights.length ∧ selectedSum weights word = target ∧
        encode word (1 / 2) = x := by
  rw [score_zero]
  constructor
  · intro ⟨hy, ht⟩
    have hi : Interior (run weights x).1 := hy ▸ interior_half
    obtain ⟨_, he, hs⟩ := run_decode weights hi
    refine ⟨decode weights.length x, ⟨decode_length _ _, hs.trans ht, ?_⟩, ?_⟩
    · simpa [hy] using he
    · intro word ⟨hl, _, hw⟩
      simpa only [hw, hl] using (decode_encode word interior_half).symm
  · rintro ⟨word, ⟨hlen, hsum, hcode⟩, _⟩
    have h := run_encode weights word interior_half hlen.symm
    rw [hsum, hcode] at h
    simp [h]

abbrev State := ℝ × ℝ × ℝ
abbrev Row := ℤ × ℤ × ℤ × ℤ
abbrev Layer := Row × Row × Row

def identityX : Row := (1, 0, 0, 0)
def identityP : Row := (0, 1, 0, 0)
def zeroRow : Row := (0, 0, 0, 0)

def affine (row : Row) (s : State) : ℝ :=
  (row.1 : ℝ) * s.1 + (row.2.1 : ℝ) * s.2.1 + (row.2.2.1 : ℝ) * s.2.2 + row.2.2.2

def step (layer : Layer) (s : State) : State :=
  (relu (affine layer.1 s), relu (affine layer.2.1 s), relu (affine layer.2.2 s))

def execute : List Layer → State → State
  | [], s => s
  | layer :: layers, s => execute layers (step layer s)

theorem execute_append (left right : List Layer) (s : State) :
    execute (left ++ right) s = execute right (execute left s) := by
  induction left generalizing s with
  | nil => rfl
  | cons layer layers ih => exact ih _

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left _ _

theorem relu_id {x : ℝ} (h : 0 ≤ x) : relu x = x := max_eq_right h

theorem relu_of_nonpos {x : ℝ} (h : x ≤ 0) : relu x = 0 := max_eq_left h

theorem relu_sub_neg (x : ℝ) : relu x - relu (-x) = x := by
  rcases le_total 0 x with h | h
  · rw [relu_id h, relu_of_nonpos (neg_nonpos.mpr h), sub_zero]
  · rw [relu_of_nonpos h, relu_id (neg_nonneg.mpr h)]
    ring

theorem relu_add_neg (x : ℝ) : relu x + relu (-x) = |x| := by
  rcases le_total 0 x with h | h
  · rw [relu_id h, relu_of_nonpos (neg_nonpos.mpr h), abs_of_nonneg h, add_zero]
  · rw [relu_of_nonpos h, relu_id (neg_nonneg.mpr h), abs_of_nonpos h, zero_add]

theorem relu_clip (x : ℝ) : relu (1 - relu (1 - x)) = clip x := by
  rcases le_total x 1 with h | h
  · rw [relu_id (sub_nonneg.mpr h), sub_sub_cancel, clip, min_eq_right]
    unfold relu
    exact max_le (by norm_num) h
  · rw [relu_of_nonpos (sub_nonpos.mpr h), sub_zero, relu_id (by norm_num), clip,
      relu_id (by linarith : 0 ≤ x), min_eq_left h]

theorem relu_sub_nonneg (z c : ℝ) (hc : 0 ≤ c) :
    relu (relu z - c) = relu (z - c) := by
  rcases le_total 0 z with h | h
  · rw [relu_id h]
  · rw [relu_of_nonpos h, relu_of_nonpos (by linarith : 0 - c ≤ 0),
      relu_of_nonpos (by linarith : z - c ≤ 0)]

def affineZ (a b : ℤ) : Layer := (identityX, identityP, (0, 0, a, b))

theorem step_affineZ (a b : ℤ) {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    step (affineZ a b) (x, p, z) = (x, p, relu ((a : ℝ) * z + b)) := by
  norm_num [step, affineZ, affine, identityX, identityP, relu_id hx, relu_id hp]

theorem execute_decZ (n : ℕ) {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hz : 0 ≤ z) :
    execute (List.replicate n (affineZ 1 (-1))) (x, p, z) = (x, p, relu (z - n)) := by
  induction n generalizing z with
  | zero => simp [execute, relu_id hz]
  | succ n ih =>
    rw [List.replicate_succ, execute, step_affineZ 1 (-1) hx hp,
      ih (relu_nonneg _)]
    norm_num only [Int.cast_one, Int.cast_neg, one_mul]
    rw [← sub_eq_add_neg, relu_sub_nonneg _ _ (Nat.cast_nonneg _)]
    push_cast
    ring_nf

def digitLayers : List Layer :=
  [(identityX, identityP, (2, 0, 0, 0))] ++
    List.replicate 3 (affineZ 2 0) ++
    List.replicate 7 (affineZ 1 (-1)) ++
    List.replicate 2 (affineZ (-1) 1)

theorem execute_digit {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    execute digitLayers (x, p, z) = (x, p, digit x) := by
  have hstart :
      step (identityX, identityP, (2, 0, 0, 0)) (x, p, z) = (x, p, 2 * x) := by
    norm_num [step, affine, identityX, identityP, relu_id hx, relu_id hp,
      relu_id (by positivity : 0 ≤ 2 * x)]
  have hdouble : execute (List.replicate 3 (affineZ 2 0)) (x, p, 2 * x) = (x, p, 16 * x) := by
    norm_num [List.replicate_succ, execute, step_affineZ, hx, hp]
    rw [relu_id (by positivity : 0 ≤ 2 * (2 * x)),
      relu_id (by positivity : 0 ≤ 2 * (2 * (2 * x))),
      relu_id (by positivity : 0 ≤ 2 * (2 * (2 * (2 * x))))]
    ring_nf
  rw [digitLayers, execute_append, execute_append, execute_append]
  simp only [execute, hstart, hdouble]
  rw [execute_decZ 7 hx hp (by positivity : 0 ≤ 16 * x)]
  norm_num [List.replicate_succ, execute, step_affineZ, hx, hp, digit, sub_eq_add_neg]
  have hsub (u : ℝ) : -u + 1 = 1 - u := by ring
  simp only [hsub, relu_clip]
  rw [clip, relu_id (relu_nonneg _)]
  rfl

def foldLayers : List Layer := [
  ((2, 0, 0, 0), identityP, zeroRow),
  ((2, 0, 0, 0), identityP, zeroRow),
  ((1, 0, 0, -1), identityP, (-1, 0, 0, 1)),
  ((1, 0, -1, -1), identityP, (-1, 0, 1, 1)),
  ((-1, 0, -1, 1), identityP, zeroRow),
  ((-1, 0, 0, 1), identityP, zeroRow)]

theorem execute_fold {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    execute foldLayers (x, p, z) = (foldOrbit x, p, 0) := by
  have h2 : 0 ≤ 2 * x := by positivity
  have h4 : 0 ≤ 2 * (2 * x) := by positivity
  norm_num [foldLayers, execute, step, affine, identityP, zeroRow, relu_id hp, relu_id h2,
    relu_id h4, relu_id (show (0 : ℝ) ≤ 0 by rfl)]
  have hfront (q : ℝ) : relu (q + -1) + -relu (-q + 1) = q - 1 := by
    have h := relu_sub_neg (q - 1)
    have h₁ : q + -1 = q - 1 := by ring
    have h₂ : -q + 1 = -(q - 1) := by ring
    rw [h₁, h₂]
    exact h
  -- Normalize the two hinge pairs around 1 and around 2.
  let q : ℝ := 2 * (2 * x)
  have hleft : relu (q + -1) + -relu (-q + 1) + -1 = q - 2 := by rw [hfront]; ring
  have hright : -relu (q + -1) + relu (-q + 1) + 1 = -(q - 2) := by
    linarith [hfront q]
  have habs := relu_add_neg (q - 2)
  have hcalc :
      -relu (relu (q + -1) + -relu (-q + 1) + -1) +
        -relu (-relu (q + -1) + relu (-q + 1) + 1) + 1 = 1 - |q - 2| := by
    rw [hleft, hright]
    linarith
  change relu (-relu (-relu (relu (q + -1) + -relu (-q + 1) + -1) +
    -relu (-relu (q + -1) + relu (-q + 1) + 1) + 1) + 1) = _
  rw [hcalc]
  have hq : q = 4 * x := by dsimp [q]; ring
  rw [hq]
  have hlast : -relu (1 - |4 * x - 2|) + 1 = 1 - relu (1 - |4 * x - 2|) := by ring
  rw [hlast, relu_clip, clip, relu_id (abs_nonneg _), foldOrbit]

def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem cast_bitInt (b : Bool) : (bitInt b : ℝ) = bitValue b := by
  cases b <;> norm_num [bitInt, bitValue]

theorem bitValue_nonneg (b : Bool) : 0 ≤ bitValue b := by
  cases b <;> norm_num [bitValue]

def littleEndian : List Bool → ℝ
  | [] => 0
  | b :: bs => bitValue b + 2 * littleEndian bs

theorem littleEndian_nonneg (bs : List Bool) : 0 ≤ littleEndian bs := by
  induction bs with
  | nil => simp [littleEndian]
  | cons b bs ih => simp only [littleEndian]; linarith [bitValue_nonneg b]

def addBit (b : Bool) : Layer := (identityX, (0, 1, bitInt b, 0), (0, 0, 2, 0))

theorem execute_addBits (bs : List Bool) {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hz : 0 ≤ z) :
    execute (bs.map addBit) (x, p, z) =
      (x, p + littleEndian bs * z, (2 : ℝ) ^ bs.length * z) := by
  induction bs generalizing p z with
  | nil => norm_num [execute, littleEndian]
  | cons b bs ih =>
    have ha : 0 ≤ p + bitValue b * z := add_nonneg hp (mul_nonneg (bitValue_nonneg b) hz)
    have hb : 0 ≤ 2 * z := by positivity
    rw [List.map_cons, execute]
    have hs : step (addBit b) (x, p, z) = (x, p + bitValue b * z, 2 * z) := by
      norm_num [step, addBit, affine, identityX, cast_bitInt, relu_id hx, relu_id ha, relu_id hb]
    rw [hs, ih ha hb, littleEndian, List.length_cons, pow_succ]
    apply Prod.ext
    · rfl
    · apply Prod.ext <;> dsimp <;> ring

def block (bs : List Bool) : List Layer :=
  digitLayers ++ bs.map addBit ++ foldLayers

theorem execute_block (bs : List Bool) {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    execute (block bs) (x, p, z) = (foldOrbit x, p + littleEndian bs * digit x, 0) := by
  have hd : 0 ≤ digit x := le_min zero_le_one (relu_nonneg _)
  rw [block, execute_append, execute_append, execute_digit hx hp, execute_addBits bs hx hp hd]
  exact execute_fold hx (add_nonneg hp (mul_nonneg (littleEndian_nonneg bs) hd))

def bigEndian (bs : List Bool) (z : ℝ := 0) : ℝ :=
  bs.foldl (fun y b => 2 * y + bitValue b) z

theorem execute_targetBits (bs : List Bool) {x p z : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) (hz : 0 ≤ z) :
    execute (bs.map (fun b => affineZ 2 (bitInt b))) (x, p, z) = (x, p, bigEndian bs z) := by
  induction bs generalizing z with
  | nil => rfl
  | cons b bs ih =>
    have hm := add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hz) (bitValue_nonneg b)
    rw [List.map_cons, execute, step_affineZ _ _ hx hp, cast_bitInt]
    norm_num only [Int.cast_ofNat]
    rw [relu_id hm, ih hm]
    rfl

def finalLayers : List Layer := [
  (identityX, (0, 1, -1, 0), (0, -1, 1, 0)),
  ((2, 0, 0, 0), (0, 1, 1, 0), zeroRow),
  ((1, 0, 0, -1), identityP, (-1, 0, 0, 1)),
  ((2, 0, 0, 0), identityP, (0, 0, 2, 0)),
  ((2, 0, 0, 0), identityP, (0, 0, 2, 0)),
  ((-1, -1, -1, 1), zeroRow, zeroRow)]

def readout : Row := (-1, 0, 0, 1)

theorem evaluate_final {x p t : ℝ} (hx : 0 ≤ x) :
    affine readout (execute finalLayers (x, p, t)) =
      clip (4 * |2 * x - 1| + |p - t|) := by
  have hid (a : ℝ) : relu (2 * relu a) = 2 * relu a :=
    relu_id (mul_nonneg (by norm_num) (relu_nonneg _))
  have hid2 (a : ℝ) : relu (2 * (2 * relu a)) = 2 * (2 * relu a) :=
    relu_id (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (relu_nonneg _)))
  have hpos : 0 ≤ relu (p + -t) + relu (-p + t) := add_nonneg (relu_nonneg _) (relu_nonneg _)
  norm_num [finalLayers, readout, execute, step, affine, identityX, identityP, zeroRow,
    relu_id hx, relu_id (by positivity : 0 ≤ 2 * x), relu_id hpos, hid, hid2]
  have hp : relu (p + -t) + relu (-p + t) = |p - t| := by
    ring_nf
    simpa only [sub_eq_add_neg, neg_add, neg_neg, add_comm] using relu_add_neg (p - t)
  have hq : relu (2 * x + -1) + relu (-(2 * x) + 1) = |2 * x - 1| := by
    simpa only [sub_eq_add_neg, neg_add, neg_neg] using relu_add_neg (2 * x - 1)
  have hscore : 0 ≤ 4 * |2 * x - 1| + |p - t| := by positivity
  rw [clip, relu_id hscore]
  have he : -(2 * (2 * relu (2 * x + -1))) + (-relu (-p + t) + -relu (p + -t)) +
      -(2 * (2 * relu (-(2 * x) + 1))) + 1 = 1 - (4 * |2 * x - 1| + |p - t|) := by
    linarith
  rw [he]
  rcases le_total (4 * |2 * x - 1| + |p - t|) 1 with h | h
  · rw [relu_id (sub_nonneg.mpr h), min_eq_right h]; ring
  · rw [relu_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; norm_num

def orbitLayers (weights : List (List Bool)) : List Layer := weights.flatMap block

theorem fold_nonneg (x : ℝ) : 0 ≤ foldOrbit x := le_min zero_le_one (abs_nonneg _)

theorem digit_nonneg (x : ℝ) : 0 ≤ digit x := le_min zero_le_one (relu_nonneg _)

theorem run_nonneg (weights : List ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (run weights x).1 := by
  induction weights generalizing x with
  | nil => exact hx
  | cons a as ih => exact ih (fold_nonneg x)

theorem run_sum_nonneg (weights : List (List Bool)) (x : ℝ) :
    0 ≤ (run (weights.map littleEndian) x).2 := by
  induction weights generalizing x with
  | nil => norm_num [run]
  | cons a as ih =>
    exact add_nonneg (mul_nonneg (littleEndian_nonneg _) (digit_nonneg _)) (ih _)

theorem execute_orbit (weights : List (List Bool)) {x p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p) :
    execute (orbitLayers weights) (x, p, 0) =
      ((run (weights.map littleEndian) x).1, p + (run (weights.map littleEndian) x).2, 0) := by
  induction weights generalizing x p with
  | nil => simp [orbitLayers, execute, run]
  | cons bs rest ih =>
    rw [orbitLayers, List.flatMap_cons, execute_append, execute_block bs hx hp]
    have ha := add_nonneg hp (mul_nonneg (littleEndian_nonneg bs) (digit_nonneg x))
    rw [← orbitLayers, ih (fold_nonneg _) ha]
    simp [run, add_assoc]

def initialLayer : Layer := (identityX, zeroRow, zeroRow)

def compile (weights : List (List Bool)) (target : List Bool) : List Layer :=
  [initialLayer] ++ orbitLayers weights ++
    target.map (fun b => affineZ 2 (bitInt b)) ++ finalLayers

def network (weights : List (List Bool)) (target : List Bool) (x : ℝ) : ℝ :=
  affine readout (execute (compile weights target) (x, 0, 0))

theorem network_eq_score (weights : List (List Bool)) (target : List Bool) {x : ℝ} (hx : 0 ≤ x) :
    network weights target x = score (weights.map littleEndian) (bigEndian target) x := by
  have hin : step initialLayer (x, 0, 0) = (x, 0, 0) := by
    norm_num [initialLayer, step, affine, identityX, zeroRow, relu, max_eq_right hx]
  have hy := run_nonneg (weights.map littleEndian) hx
  have hp := run_sum_nonneg weights x
  rw [network, compile, execute_append, execute_append, execute_append]
  simp only [execute, hin, execute_orbit weights hx (le_refl _), zero_add]
  rw [execute_targetBits target hy hp (le_refl _), evaluate_final hy]
  rfl

theorem network_zero_iff_unique_word (weights : List (List Bool)) (target : List Bool) {x : ℝ}
    (hx : 0 ≤ x) :
    network weights target x = 0 ↔
      ∃! word : List Bool, word.length = weights.length ∧
        selectedSum (weights.map littleEndian) word = bigEndian target ∧
        encode word (1 / 2) = x := by
  rw [network_eq_score weights target hx, zeros_iff_unique_word]
  simp only [List.length_map]

def inAlphabet (z : ℤ) : Bool := decide (-1 ≤ z ∧ z ≤ 2)

def rowOK (r : Row) : Bool := [r.1, r.2.1, r.2.2.1, r.2.2.2].all inAlphabet

def layerOK (l : Layer) : Bool := [l.1, l.2.1, l.2.2].all rowOK

theorem constant_layers_ok :
    layerOK initialLayer = true ∧ digitLayers.all layerOK = true ∧
      foldLayers.all layerOK = true ∧ finalLayers.all layerOK = true ∧ rowOK readout = true := by
  decide

theorem block_ok (bits : List Bool) : (block bits).all layerOK = true := by
  have h (b : Bool) : layerOK (addBit b) = true := by cases b <;> decide
  have hm : (bits.map addBit).all layerOK = true := by
    induction bits with
    | nil => rfl
    | cons b bs ih => simp [h b, ih]
  simp [block, List.all_append, constant_layers_ok.2.1, constant_layers_ok.2.2.1, hm]

theorem compile_uses_alphabet (weights : List (List Bool)) (target : List Bool) :
    (compile weights target).all layerOK = true ∧ rowOK readout = true := by
  have ho : (orbitLayers weights).all layerOK = true := by
    induction weights with
    | nil => rfl
    | cons bs rest ih => simp [orbitLayers, List.flatMap_cons, List.all_append, block_ok,
        show (rest.flatMap block).all layerOK = true from ih]
  have h (b : Bool) : layerOK (affineZ 2 (bitInt b)) = true := by cases b <;> decide
  have ht : (target.map (fun b => affineZ 2 (bitInt b))).all layerOK = true := by
    induction target with
    | nil => rfl
    | cons b bs ih => simp [h b, ih]
  simp [compile, List.all_append, constant_layers_ok.1, constant_layers_ok.2.2.2.1,
    constant_layers_ok.2.2.2.2, ho, ht]

theorem block_length (bits : List Bool) : (block bits).length = 19 + bits.length := by
  simp [block, digitLayers, foldLayers]
  omega

theorem orbitLayers_length (weights : List (List Bool)) :
    (orbitLayers weights).length = 19 * weights.length + (weights.map List.length).sum := by
  induction weights with
  | nil => rfl
  | cons bits rest ih =>
    simp only [orbitLayers, List.flatMap_cons, List.length_append, block_length, List.length_cons,
      List.map_cons, List.sum_cons] at *
    omega

theorem compile_length (weights : List (List Bool)) (target : List Bool) :
    (compile weights target).length =
      7 + 19 * weights.length + (weights.map List.length).sum + target.length := by
  simp [compile, orbitLayers_length, finalLayers]
  omega

theorem littleEndian_natural (bs : List Bool) : ∃ n : ℕ, littleEndian bs = n := by
  induction bs with
  | nil => exact ⟨0, by simp [littleEndian]⟩
  | cons b bs ih =>
    obtain ⟨n, hn⟩ := ih
    cases b
    · exact ⟨2 * n, by simp [littleEndian, bitValue, hn]⟩
    · exact ⟨1 + 2 * n, by simp [littleEndian, bitValue, hn]⟩

theorem bigEndian_natural (bs : List Bool) (current : ℕ) :
    ∃ n : ℕ, bigEndian bs current = n := by
  induction bs generalizing current with
  | nil => exact ⟨current, rfl⟩
  | cons b bs ih =>
    cases b
    · simpa [bigEndian, bitValue] using ih (2 * current)
    · simpa [bigEndian, bitValue] using ih (2 * current + 1)

theorem selectedSum_natural (weights : List (List Bool)) (word : List Bool) :
    ∃ n : ℕ, selectedSum (weights.map littleEndian) word = n := by
  induction weights generalizing word with
  | nil => exact ⟨0, by simp [selectedSum]⟩
  | cons bs rest ih =>
    cases word with
    | nil => exact ⟨0, by simp [selectedSum]⟩
    | cons b word =>
      obtain ⟨n, hn⟩ := ih word
      obtain ⟨a, ha⟩ := littleEndian_natural bs
      cases b
      · exact ⟨n, by simp [selectedSum, bitValue, hn]⟩
      · exact ⟨a + n, by simp [selectedSum, bitValue, ha, hn]⟩

theorem nat_distance_ge_one {n m : ℕ} (h : n ≠ m) : 1 ≤ |(n : ℝ) - m| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hl : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlt
    rw [abs_of_nonpos (by linarith : (n : ℝ) - m ≤ 0)]
    linarith
  · have hg : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hgt
    rw [abs_of_nonneg (by linarith : 0 ≤ (n : ℝ) - m)]
    linarith

theorem network_constant_one_of_no_word (weights : List (List Bool)) (target : List Bool) {x : ℝ}
    (hx : 0 ≤ x) (hno : ∀ word : List Bool, word.length = weights.length →
      selectedSum (weights.map littleEndian) word ≠ bigEndian target) :
    network weights target x = 1 := by
  rw [network_eq_score weights target hx, score]
  let r := run (weights.map littleEndian) x
  change clip (4 * |2 * r.1 - 1| + |r.2 - bigEndian target|) = 1
  have htotal : 1 ≤ 4 * |2 * r.1 - 1| + |r.2 - bigEndian target| := by
    by_cases hi : Interior r.1
    · obtain ⟨_, _, hs⟩ := run_decode (weights.map littleEndian) hi
      let word := decode (weights.map littleEndian).length x
      have hword : word.length = weights.length := by simp [word, decode_length]
      obtain ⟨n, hn⟩ := selectedSum_natural weights word
      obtain ⟨m, hm⟩ := bigEndian_natural target 0
      have htneq := hno word hword
      change selectedSum (weights.map littleEndian) word = r.2 at hs
      norm_num only [Nat.cast_zero] at hm
      rw [hn, hm] at htneq
      have hne : n ≠ m := fun h => htneq (by rw [h])
      rw [← hs, hn, hm]
      linarith [nat_distance_ge_one hne, abs_nonneg (2 * r.1 - 1)]
    · unfold Interior at hi
      push_neg at hi
      by_cases hlow : r.1 < 1 / 3
      · linarith [neg_le_abs (2 * r.1 - 1), abs_nonneg (r.2 - bigEndian target)]
      · have hhigh := hi (le_of_not_gt hlow)
        linarith [le_abs_self (2 * r.1 - 1), abs_nonneg (r.2 - bigEndian target)]
  exact min_eq_left (htotal.trans (le_max_right _ _))

theorem network_sublevel_iff (weights : List (List Bool)) (target : List Bool) {x c : ℝ}
    (hx : 0 ≤ x) (hc : c < 1) :
    network weights target x ≤ c ↔
      ∃ word : List Bool, word.length = weights.length ∧
        selectedSum (weights.map littleEndian) word = bigEndian target ∧
        ∃ y : ℝ, |2 * y - 1| ≤ c / 4 ∧ encode word y = x := by
  let r := run (weights.map littleEndian) x
  have hnonneg : 0 ≤ 4 * |2 * r.1 - 1| + |r.2 - bigEndian target| := by positivity
  rw [network_eq_score weights target hx, score]
  change clip (4 * |2 * r.1 - 1| + |r.2 - bigEndian target|) ≤ c ↔ _
  rw [clip, relu_id hnonneg, min_le_iff]
  have hband {y : ℝ} (hy : |2 * y - 1| ≤ c / 4) : Interior y := by
    unfold Interior
    constructor <;> linarith [neg_le_abs (2 * y - 1), le_abs_self (2 * y - 1)]
  constructor
  · rintro (hbad | hle)
    · linarith
    · have hterminal : |2 * r.1 - 1| ≤ c / 4 := by linarith [abs_nonneg (r.2 - bigEndian target)]
      have hi := hband hterminal
      obtain ⟨_, he, hs⟩ := run_decode (weights.map littleEndian) hi
      let word := decode (weights.map littleEndian).length x
      have hword : word.length = weights.length := by simp [word, decode_length]
      change selectedSum (weights.map littleEndian) word = r.2 at hs
      have hsum : r.2 = bigEndian target := by
        obtain ⟨n, hn⟩ := selectedSum_natural weights word
        obtain ⟨m, hm⟩ := bigEndian_natural target 0
        norm_num only [Nat.cast_zero] at hm
        rw [← hs, hn, hm] at hle ⊢
        by_contra hne
        have hne' : n ≠ m := fun h => hne (by rw [h])
        linarith [nat_distance_ge_one hne', abs_nonneg (2 * r.1 - 1)]
      exact ⟨word, hword, hs.trans hsum, r.1, hterminal, he⟩
  · rintro ⟨word, hl, hs, y, hy, he⟩
    have hlen : (weights.map littleEndian).length = word.length := by simpa using hl.symm
    have horbit := run_encode (weights.map littleEndian) word (hband hy) hlen
    rw [he, hs] at horbit
    change r = (y, bigEndian target) at horbit
    right
    rw [horbit]
    norm_num
    linarith

theorem encoded_intervals_disjoint {left right : List Bool} {y z : ℝ}
    (hlen : left.length = right.length) (hy : Interior y) (hz : Interior z)
    (he : encode left y = encode right z) : left = right := by
  rw [← decode_encode left hy, ← decode_encode right hz, hlen, he]

end

end WidthThreeFixedAlphabet

#print axioms WidthThreeFixedAlphabet.zeros_iff_unique_word
#print axioms WidthThreeFixedAlphabet.network_eq_score
#print axioms WidthThreeFixedAlphabet.network_zero_iff_unique_word
#print axioms WidthThreeFixedAlphabet.compile_uses_alphabet
#print axioms WidthThreeFixedAlphabet.compile_length
#print axioms WidthThreeFixedAlphabet.network_constant_one_of_no_word
#print axioms WidthThreeFixedAlphabet.network_sublevel_iff
#print axioms WidthThreeFixedAlphabet.encoded_intervals_disjoint
