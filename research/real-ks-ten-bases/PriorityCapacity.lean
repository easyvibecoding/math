import Mathlib

namespace KSPriorityCapacity

def PrivateAt {F R : Type*} (mem : F → R → Prop) (b : F) (u : R) : Prop :=
  ∀ c, mem c u → c = b

/-- Shared-first selection: every covered frame gets a high ray, and a pair
in the same frame with a private endpoint cannot both be selected anywhere. -/
theorem shared_first {F R : Type*} (mem : F → R → Prop) (high : R → Prop)
    (covered : ∀ b, ∃ x, mem b x ∧ high x) :
    ∃ pick : F → R, (∀ b, mem b (pick b) ∧ high (pick b)) ∧
      ∀ (b : F) (u v : R), mem b u → mem b v → u ≠ v → PrivateAt mem b u →
        ¬ ((∃ c, pick c = u) ∧ (∃ d, pick d = v)) := by
  classical
  have existsPick (b : F) : ∃ x, (mem b x ∧ high x) ∧
      ((∃ y, mem b y ∧ high y ∧ ¬ PrivateAt mem b y) → ¬ PrivateAt mem b x) := by
    by_cases h : ∃ y, mem b y ∧ high y ∧ ¬ PrivateAt mem b y
    · obtain ⟨y, hmem, hy, hp⟩ := h
      exact ⟨y, ⟨hmem, hy⟩, fun _ => hp⟩
    · obtain ⟨x, hx⟩ := covered b
      exact ⟨x, hx, fun w => (h w).elim⟩
  let pick (b : F) := Classical.choose (existsPick b)
  have hp (b : F) := Classical.choose_spec (existsPick b)
  refine ⟨pick, fun b => (hp b).1, ?_⟩
  intro b u v _ hv huv hu h
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  have hc' : c = b := hu c (hc ▸ (hp c).1.1)
  subst c
  by_cases hpriv : PrivateAt mem b v
  · have hd' : d = b := hpriv d (hd ▸ (hp d).1.1)
    subst d
    exact huv (hc.symm.trans hd)
  · have hy : high v := hd ▸ (hp d).1.2
    have hn := (hp b).2 ⟨v, hv, hy, hpriv⟩
    apply hn
    change PrivateAt mem b (pick b)
    rw [hc]
    exact hu

/-- Arithmetic part of the slot bound. p is the number of unordered pairs
of frames, l and w count the two disjoint reasons for a slot to be blocked. -/
theorem slot_budget (b n p l w s r : ℕ) (hL : 3*b ≤ l+n)
    (hW : s ≤ w) (hSlots : r+l+w ≤ p) : 3*b+r+s ≤ n+p := by omega

theorem forest_contradiction (l w s r : ℕ) (hL : 5 ≤ l)
    (hW : s ≤ w) (hSlots : r+l+w ≤ 45) (hSphere : 71 ≤ 30+r+s) :
    False := by omega

/-- Ten or more within-group collisions cannot fit into five available pairs. -/
theorem cyclic_contradiction (collisions : ℕ)
    (lower : 5*2 ≤ collisions) (upper : collisions ≤ 5) : False := by omega

def collisionPairs (f : Fin 5 → Fin 3) : Finset (Fin 5 × Fin 5) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ f p.1 = f p.2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem five_into_three : ∀ f : Fin 5 → Fin 3,
    2 ≤ (collisionPairs f).card := by decide

theorem cyclic_packing (f : Fin 5 → Fin 5 → Fin 3) (allowed : Finset (Fin 5 × Fin 5))
    (small : allowed.card ≤ 5) (hsub : ∀ i, collisionPairs (f i) ⊆ allowed)
    (disj : ∀ i j, i ≠ j → Disjoint (collisionPairs (f i)) (collisionPairs (f j))) : False := by
  have subset : (Finset.univ.biUnion fun i => collisionPairs (f i)) ⊆ allowed := by
    intro x hx
    obtain ⟨j, _, h⟩ := Finset.mem_biUnion.mp hx
    exact hsub j h
  have count := Finset.card_le_card subset
  rw [Finset.card_biUnion (fun i _ j _ hij => disj i j hij)] at count
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 5)))
    (fun i _ => five_into_three (f i))
  norm_num at lower
  omega

#print axioms five_into_three
#print axioms cyclic_packing
#print axioms shared_first
#print axioms slot_budget
#print axioms forest_contradiction
#print axioms cyclic_contradiction

end KSPriorityCapacity
