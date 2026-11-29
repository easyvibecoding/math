import NeuralInterventions

namespace SilentQueries

open NeuralInterventions
open scoped BigOperators

variable {ι : Type*}

/-- The effect of an early optional unit edit on the input of (i). -/
def early (a : ι → ℝ) (K : ι → ι → ℝ) (i : ι) : Option ι → ℝ
  | none => a i
  | some j => a i + K i j * a j

/-- The effect of a late optional unit edit on the readout from (i). -/
def late (b : ι → ℝ) (K : ι → ι → ℝ) (i : ι) : Option ι → ℝ
  | none => b i
  | some j => b i + b j * K j i

def atContext (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ)
    (left : Option ι) (middle : List ι) (right : Option ι) : ℝ :=
  response b K (fun _ => 1) (left.toList ++ middle ++ right.toList) a

def observedSingle (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ)
    (i : ι) (left right : Option ι) : ℝ :=
  atContext b K a left [i] right - atContext b K a left [] right

def observedPair (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ)
    (i j : ι) (left right : Option ι) : ℝ :=
  atContext b K a left [i, j] right - atContext b K a left [i] right -
    atContext b K a left [j] right + atContext b K a left [] right

/-- A singleton difference uses the input and output gains from its two
optional probes. -/
theorem observed_single (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ)
    (i : ι) (left right : Option ι) :
    observedSingle b K a i left right = early a K i left * late b K i right := by
  cases left <;> cases right <;> simp [observedSingle, atContext, response, early, late] <;> ring

/-- With the probes outside the pair, the pair difference isolates the
baseline transfer between its two edited edges. -/
theorem observed_pair (b : ι → ℝ) (K : ι → ι → ℝ) (a : ι → ℝ)
    (i j : ι) (left right : Option ι) :
    observedPair b K a i j left right = early a K i left * K j i * late b K j right := by
  cases left <;> cases right <;> simp [observedPair, atContext, response, early, late] <;> ring

private theorem normalize_inputs (b : ι → ℝ) (K : ι → ι → ℝ) (z γ : ι → ℝ)
    (h : ∀ i, γ i ≠ 0) (a : ι → ℝ) (s : List ι) :
    response b K z s a =
      response (fun i => b i * γ i) (fun i j => K i j * γ j / γ i) z s (fun i => a i / γ i) := by
  induction s generalizing a with
  | nil => rfl
  | cons i s ih =>
    simp only [response]
    rw [ih]
    have term : b i * (z i * a i) = (b i * γ i) * (z i * (a i / γ i)) := by
      field_simp [h i]
      ring
    have state : (fun j => (a j + K j i * (z i * a i)) / γ j) =
        fun j => a j / γ j + (K j i * γ i / γ j) * (z i * (a i / γ i)) := by
      funext j
      field_simp [h i, h j]
      ring
    rw [term, state]

/-- Per-edit early and late probes replace the requirement that every
baseline singleton be visible. Mixed contexts suffice for the evaluator
at any target magnitudes. -/
theorem recover_by_contexts (b : ι → ℝ) (K : ι → ι → ℝ) (a z : ι → ℝ)
    (left right : ι → Option ι) (s : List ι)
    (pivot : ∀ i, observedSingle b K a i (left i) (right i) ≠ 0) :
    response b K z s a =
      response
        (fun i => observedSingle b K a i (left i) none)
        (fun i j => observedPair b K a j i (left j) (right i) /
          observedSingle b K a i (left i) (right i))
        z s
        (fun i => observedSingle b K a i none (right i) /
          observedSingle b K a i (left i) (right i)) := by
  have early_ne (i : ι) : early a K i (left i) ≠ 0 := by
    have product := pivot i
    rw [observed_single] at product
    exact (mul_ne_zero_iff.mp product).1
  have late_ne (i : ι) : late b K i (right i) ≠ 0 := by
    have product := pivot i
    rw [observed_single] at product
    exact (mul_ne_zero_iff.mp product).2
  have readout : (fun i => b i * early a K i (left i)) =
      fun i => observedSingle b K a i (left i) none := by
    funext i
    rw [observed_single]
    simp [late, mul_comm]
  have transfer : (fun i j => K i j * early a K j (left j) / early a K i (left i)) =
      fun i j => observedPair b K a j i (left j) (right i) /
        observedSingle b K a i (left i) (right i) := by
    funext i j
    rw [observed_pair, observed_single]
    field_simp [early_ne i, late_ne i]
    ring
  have input : (fun i => a i / early a K i (left i)) =
      fun i => observedSingle b K a i none (right i) /
        observedSingle b K a i (left i) (right i) := by
    funext i
    rw [observed_single, observed_single]
    change a i / early a K i (left i) = a i * late b K i (right i) /
      (early a K i (left i) * late b K i (right i))
    field_simp [early_ne i, late_ne i]
    ring
  rw [normalize_inputs b K z _ early_ne a s, readout, transfer, input]

def addressFactor (pattern bit : Bool) : ℝ :=
  if pattern then (if bit then 1 else 0) else 1 - (if bit then 1 else 0)

def address {n : ℕ} (pattern query : Fin n → Bool) : ℝ :=
  ∏ i, addressFactor (pattern i) (query i)

/-- The ordered needle family agrees with the baseline at every Boolean
assignment except its address. -/
theorem address_indicator {n : ℕ} (pattern query : Fin n → Bool) :
    address pattern query = if query = pattern then 1 else 0 := by
  have factor (p q : Bool) : addressFactor p q = if q = p then 1 else 0 := by
    cases p <;> cases q <;> norm_num [addressFactor]
  simp only [address, factor]
  by_cases same : query = pattern
  · subst query
    simp
  · obtain ⟨i, bad⟩ := Function.ne_iff.mp same
    rw [if_neg same]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg bad)

/-- A Boolean transcript shorter than the address space misses a needle. -/
theorem binary_budget_misses {n : ℕ} (queries : Finset (Fin n → Bool))
    (few : queries.card < 2 ^ n) :
    ∃ pattern, pattern ∉ queries ∧ ∀ query ∈ queries, address pattern query = 0 := by
  have missing : ∃ pattern, pattern ∉ queries := by
    by_contra noMissing
    push_neg at noMissing
    rw [Finset.eq_univ_of_forall noMissing] at few
    simp [Fintype.card_fun] at few
  obtain ⟨pattern, outside⟩ := missing
  refine ⟨pattern, outside, ?_⟩
  intro query inside
  rw [address_indicator, if_neg]
  rintro rfl
  exact outside inside

def queryHistory {Query : Type*} (next : List ℝ → Query) (oracle : Query → ℝ) :
    ℕ → List ℝ
  | 0 => []
  | k + 1 =>
    let history := queryHistory next oracle k
    oracle (next history) :: history

/-- Adaptive deterministic queries have the same history on some needle and
on the baseline whenever the budget is smaller than the address space.
The gate can vanish when one of the endpoint edits is off. -/
theorem binary_adaptive_lower_bound {n : ℕ} {Query : Type*}
    (next : List ℝ → Query) (baseline gate : Query → ℝ) (bits : Query → Fin n → Bool)
    (exposes : ∀ pattern, ∃ query, bits query = pattern ∧ gate query ≠ 0)
    (budget : ℕ) (few : budget < 2 ^ n) :
    ∃ pattern,
      let needle := fun query => baseline query + gate query * address pattern (bits query)
      queryHistory next needle budget = queryHistory next baseline budget ∧ needle ≠ baseline := by
  let visited := (Finset.range budget).image
    (fun k => bits (next (queryHistory next baseline k)))
  have card_le : visited.card ≤ budget := by
    simpa [visited] using (Finset.card_image_le :
      ((Finset.range budget).image (fun k => bits (next (queryHistory next baseline k)))).card
        ≤ (Finset.range budget).card)
  obtain ⟨pattern, _, zero_on_visited⟩ := binary_budget_misses visited (card_le.trans_lt few)
  let needle := fun query => baseline query + gate query * address pattern (bits query)
  have agrees (k : ℕ) (inside : k < budget) :
      needle (next (queryHistory next baseline k)) =
        baseline (next (queryHistory next baseline k)) := by
    have mem : bits (next (queryHistory next baseline k)) ∈ visited :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr inside)
    simp [needle, zero_on_visited _ mem]
  have history (k : ℕ) (within : k ≤ budget) :
      queryHistory next needle k = queryHistory next baseline k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have inside := Nat.lt_of_succ_le within
      simp only [queryHistory, ih inside.le, agrees k inside]
  refine ⟨pattern, history _ le_rfl, ?_⟩
  obtain ⟨query, addresses, nonzero⟩ := exposes pattern
  intro identical
  have equal_at := congrFun identical query
  apply nonzero
  have same : baseline query + gate query = baseline query := by
    simpa [needle, address_indicator, addresses] using equal_at
  linarith

end SilentQueries

#print axioms SilentQueries.observed_pair
#print axioms SilentQueries.recover_by_contexts
#print axioms SilentQueries.binary_budget_misses
#print axioms SilentQueries.binary_adaptive_lower_bound
