import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic

namespace NeuralInterventions

open scoped BigOperators Matrix

variable {ι n d e : Type*}

/-- Evaluate edits in topological order. The current source overlap of a later
edit changes by its baseline transfer from an earlier edit's updated output. -/
def response (readout : ι → ℝ) (transfer : ι → ι → ℝ) (amount : ι → ℝ) :
    List ι → (ι → ℝ) → ℝ
  | [], _ => 0
  | i :: later, source =>
    let emitted := amount i * source i
    readout i * emitted +
      response readout transfer amount later (fun j => source j + transfer j i * emitted)

/-- The alternating difference over all subsets, preserving the input order. -/
def mixed : List ι → (List ι → ℝ) → ℝ
  | [], f => f []
  | i :: later, f => mixed later (fun s => f (i :: s) - f s)

private theorem mixed_add (s : List ι) (f g : List ι → ℝ) :
    mixed s (fun t => f t + g t) = mixed s f + mixed s g := by
  induction s generalizing f g with
  | nil => rfl
  | cons i s ih =>
    simp only [mixed]
    have step : (fun t => f (i :: t) + g (i :: t) - (f t + g t)) =
        fun t => (f (i :: t) - f t) + (g (i :: t) - g t) := by
      funext t
      ring
    rw [step, ih]

private theorem mixed_mul (s : List ι) (f : List ι → ℝ) (c : ℝ) :
    mixed s (fun t => c * f t) = c * mixed s f := by
  induction s generalizing f with
  | nil => rfl
  | cons i s ih =>
    simp only [mixed, ← mul_sub]
    rw [ih]

private theorem mixed_zero (s : List ι) : mixed s (fun _ => 0) = 0 := by
  induction s with
  | nil => rfl
  | cons i s ih => simpa only [mixed, sub_self] using ih

private theorem mixed_const (i : ι) (s : List ι) (c : ℝ) :
    mixed (i :: s) (fun _ => c) = 0 := by
  simpa only [mixed, sub_self] using (mixed_zero s)

private theorem response_add (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ)
    (s : List ι) (x y : ι → ℝ) :
    response b K z s (fun j => x j + y j) = response b K z s x + response b K z s y := by
  induction s generalizing x y with
  | nil => simp [response]
  | cons i s ih =>
    simp only [response]
    have step : (fun j => x j + y j + K j i * (z i * (x i + y i))) =
        fun j => (x j + K j i * (z i * x i)) + (y j + K j i * (z i * y i)) := by
      funext j
      ring
    rw [step, ih]
    ring

private theorem response_mul (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ)
    (s : List ι) (x : ι → ℝ) (c : ℝ) :
    response b K z s (fun j => c * x j) = c * response b K z s x := by
  induction s generalizing x with
  | nil => simp [response]
  | cons i s ih =>
    simp only [response]
    have step : (fun j => c * x j + K j i * (z i * (c * x i))) =
        fun j => c * (x j + K j i * (z i * x i)) := by
      funext j
      ring
    rw [step, ih]
    ring

private theorem response_delta (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ)
    (i : ι) (s : List ι) (a : ι → ℝ) :
    response b K z (i :: s) a - response b K z s a =
      z i * a i * (b i + response b K z s (fun j => K j i)) := by
  simp only [response, response_add, mul_comm (K _ i) (z i * a i), response_mul]
  ring

/-- The gain from the first edit to the readout along the remaining edits. -/
def chain (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ) : List ι → ι → ℝ
  | [], i => b i
  | j :: s, i => K j i * z j * chain b K z s j

/-- The exact interaction of an ordered support is a chain product. No
divisions, sign restrictions, or infinitesimal limits enter the formula. -/
theorem mixed_response_chain (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ)
    (i : ι) (s : List ι) (a : ι → ℝ) :
    mixed (i :: s) (fun t => response b K z t a) = z i * a i * chain b K z s i := by
  induction s generalizing i a with
  | nil => simp [mixed, response, chain, mul_comm]
  | cons j s ih =>
    change mixed (j :: s) (fun t => response b K z (i :: t) a - response b K z t a) = _
    simp only [response_delta, mixed_mul, mixed_add, mixed_const, zero_add, ih, chain]
    ring

def single (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ) (i : ι) : ℝ :=
  response b K (fun _ => 1) [i] a

def pair (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ) (i j : ι) : ℝ :=
  mixed [i, j] (fun t => response b K (fun _ => 1) t a)

private theorem single_value (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ) (i : ι) :
    single b K a i = b i * a i := by simp [single, response]

private theorem pair_value (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ) (i j : ι) :
    pair b K a i j = b j * K j i * a i := by
  simpa [pair, chain, mul_comm, mul_left_comm] using
    mixed_response_chain b K (fun _ => 1) i [j] a

private theorem chain_join (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ)
    (left right : List ι) (i j : ι) :
    chain b K z (left ++ j :: right) i * b j =
      chain b K z (left ++ [j]) i * chain b K z right j := by
  induction left generalizing i with
  | nil => simp only [List.nil_append, chain]; ring
  | cons k left ih =>
    simp only [List.cons_append, chain]
    rw [mul_assoc, ih, ← mul_assoc]

/-- At a visible interior edit, two smaller mixed differences recover
the larger one. Multiplying through gives the identity at every magnitude,
including when the shared singleton response is zero. -/
theorem mixed_split (b : ι → ℝ) (K : ι → ι → ℝ) (a z : ι → ℝ)
    (i j : ι) (left right : List ι) :
    mixed (i :: (left ++ j :: right)) (fun t => response b K z t a) * response b K z [j] a =
      mixed (i :: (left ++ [j])) (fun t => response b K z t a) *
        mixed (j :: right) (fun t => response b K z t a) := by
  simp only [mixed_response_chain, response, add_zero]
  calc
    _ = (chain b K z (left ++ j :: right) i * b j) * (z i * a i * (z j * a j)) := by ring
    _ = _ := by rw [chain_join]; ring

private theorem normalize (b : ι → ℝ) (K : ι → ι → ℝ) (z : ι → ℝ)
    (visible : ∀ i, b i ≠ 0) (a : ι → ℝ) (s : List ι) :
    response b K z s a =
      response (fun _ => 1) (fun j i => b j * K j i / b i) z s (fun i => b i * a i) := by
  induction s generalizing a with
  | nil => rfl
  | cons i s ih =>
    simp only [response, one_mul]
    rw [ih]
    have update : (fun j => b j * (a j + K j i * (z i * a i))) =
        fun j => b j * a j + (b j * K j i / b i) * (z i * (b i * a i)) := by
      funext j
      field_simp [visible i]
      ring
    rw [update]
    ring

/-- If every singleton is visible, singles and ordered pairs determine all
responses, including at different edit amplitudes. The recovered evaluator
processes one edit at a time using only the measured table. -/
theorem recover_from_pairs (b : ι → ℝ) (K : ι → ι → ℝ) (a z : ι → ℝ)
    (visible : ∀ i, single b K a i ≠ 0) (s : List ι) :
    response b K z s a =
      response (fun _ => 1) (fun j i => pair b K a i j / single b K a i) z s (single b K a) := by
  have visibleB (i : ι) : b i ≠ 0 := by
    have h := visible i
    rw [single_value] at h
    exact (mul_ne_zero_iff.mp h).1
  have visibleA (i : ι) : a i ≠ 0 := by
    have h := visible i
    rw [single_value] at h
    exact (mul_ne_zero_iff.mp h).2
  rw [normalize b K z visibleB a s]
  have normalized : (fun j i => b j * K j i / b i) =
      fun j i => pair b K a i j / single b K a i := by
    funext j i
    rw [single_value, pair_value]
    field_simp [visibleA i, visibleB i]
    ring
  rw [normalized]
  congr 1
  funext i
  exact (single_value b K a i).symm

/-- A single silent edit suffices for ambiguity. These two triangular
systems agree on every singleton and every legal pair, yet their joint
three-edit responses are different. -/
theorem silent_edit_obstruction :
    ∃ (a b : Fin 3 → ℝ) (K L : Fin 3 → Fin 3 → ℝ),
      (∀ i j, i ≤ j → K i j = 0 ∧ L i j = 0) ∧
      (∀ i, single b K a i = single b L a i) ∧
      (∀ i j, i < j → pair b K a i j = pair b L a i j) ∧
      single b K a 0 = 1 ∧ single b K a 1 = 0 ∧ single b K a 2 = 1 ∧
      response b K (fun _ => 1) [0, 1, 2] a ≠ response b L (fun _ => 1) [0, 1, 2] a := by
  let a : Fin 3 → ℝ := fun i => if i.val = 1 then 0 else 1
  let b : Fin 3 → ℝ := fun _ => 1
  let K : Fin 3 → Fin 3 → ℝ := fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0
  let L : Fin 3 → Fin 3 → ℝ := fun i j => K i j + if i.val = 2 ∧ j.val = 1 then 1 else 0
  refine ⟨a, b, K, L, ?_, ?_, ?_, ?_⟩
  · intro i j earlier
    fin_cases i <;> fin_cases j <;> norm_num [K, L, Fin.le_def] at earlier ⊢
  · intro i
    simp [single_value]
  · intro i j earlier
    fin_cases i <;> fin_cases j <;> norm_num [pair_value, a, b, K, L, Fin.lt_def] at earlier ⊢
  · norm_num [single_value, a, b, K, L, response]

/-- At an attention output with a fixed linear readout, a routing edit and a
value edit interact by the dot product of their two changes. -/
theorem attention_interaction [Fintype n] (baselineRoute newRoute baselineValue newValue : n → ℝ) :
    dotProduct newRoute newValue - dotProduct newRoute baselineValue -
      dotProduct baselineRoute newValue + dotProduct baselineRoute baselineValue =
    dotProduct (newRoute - baselineRoute) (newValue - baselineValue) := by
  simp only [dotProduct_sub, sub_dotProduct]
  ring

/-- All routing-by-value interactions form one matrix product. Its rank
is at most the number of token positions in the fixed attention row. -/
theorem attention_interaction_rank [Fintype n] [Fintype d] [Fintype e]
    (routes : Matrix d n ℝ) (values : Matrix e n ℝ) :
    (routes * valuesᵀ).rank ≤ Fintype.card n :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width routes)

/-- With one independent route edit and two additive value edits, the
third-order difference at the attention head vanishes. -/
theorem attention_triple_zero [Fintype n] (route changedRoute value dv dw : n → ℝ) :
    dotProduct changedRoute (value + dv + dw) - dotProduct changedRoute (value + dv) -
      dotProduct changedRoute (value + dw) - dotProduct route (value + dv + dw) +
      dotProduct changedRoute value + dotProduct route (value + dv) +
      dotProduct route (value + dw) - dotProduct route value = 0 := by
  simp only [dotProduct_add]
  ring

/-- An exact split of the output interaction into transmission of the local
joint change and interaction generated by the continuation itself. -/
theorem suffix_split (base singleA singleB joint additive : ℝ) :
    joint - singleA - singleB + base =
      (joint - additive) + (additive - singleA - singleB + base) := by ring

end NeuralInterventions

#print axioms NeuralInterventions.mixed_response_chain
#print axioms NeuralInterventions.mixed_split
#print axioms NeuralInterventions.recover_from_pairs
#print axioms NeuralInterventions.silent_edit_obstruction
#print axioms NeuralInterventions.attention_interaction_rank
#print axioms NeuralInterventions.attention_triple_zero
