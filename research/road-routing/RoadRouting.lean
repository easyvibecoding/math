import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

/-! Exact corridor contraction and a correctness certificate for bidirectional
shortest-path queries. Edges are relational so distinct parallel arcs may
have different weights. -/

namespace RoadRouting

abbrev Graph (V : Type*) := V → V → ℕ → Prop

variable {V : Type*}

inductive Walk (g : Graph V) : V → V → ℕ → Prop
  | nil (u : V) : Walk g u u 0
  | step {u v t : V} {w c : ℕ} : g u v w → Walk g v t c → Walk g u t (w + c)

theorem Walk.append {g : Graph V} {s u t : V} {a b : ℕ}
    (first : Walk g s u a) (rest : Walk g u t b) : Walk g s t (a + b) := by
  induction first with
  | nil => simpa using rest
  | step e _ ih => simpa only [Nat.add_assoc] using Walk.step e (ih rest)

abbrev flip (g : Graph V) : Graph V := fun u v w => g v u w

theorem Walk.reverse {g : Graph V} {s t : V} {c : ℕ} (path : Walk g s t c) :
    Walk (flip g) t s c := by
  induction path with
  | nil => exact .nil _
  | @step u v _ w b e _ ih =>
    have one : Walk (flip g) v u w := by
      simpa using (Walk.step (g := flip g) e (.nil u))
    simpa [Nat.add_comm] using ih.append one

def LoopFree (g : Graph V) : Prop := ∀ u w, ¬g u u w

def Positive (g : Graph V) : Prop := ∀ ⦃u v w⦄, g u v w → 0 < w

def Shortest (g : Graph V) (s t : V) (c : ℕ) : Prop :=
  Walk g s t c ∧ ∀ d, Walk g s t d → c ≤ d

def Within (g : Graph V) (s t : V) (budget : ℕ) : Prop :=
  ∃ c, c ≤ budget ∧ Walk g s t c

/-- Remove one interior vertex. The new arcs expand through that vertex.
Returning to the same vertex is unnecessary in a shortest walk. -/
def trim (g : Graph V) (v : V) : Graph V :=
  fun x y c => x ≠ v ∧ y ≠ v ∧ x ≠ y ∧
    (g x y c ∨ ∃ a b, g x v a ∧ g v y b ∧ c = a + b)

theorem trim_positive {g : Graph V} {v : V} (hp : Positive g) : Positive (trim g v) := by
  intro x y c h
  rcases h with ⟨_, _, _, e | ⟨a, b, ea, _, rfl⟩⟩
  · exact hp e
  · have := hp ea
    omega

theorem trim_loopFree (g : Graph V) (v : V) : LoopFree (trim g v) :=
  fun _ _ edge => edge.2.2.1 rfl

/-- Every shortcut expands to a walk of exactly its advertised cost. -/
theorem trim_expand {g : Graph V} {v s t : V} {c : ℕ} (path : Walk (trim g v) s t c) :
    Walk g s t c := by
  induction path with
  | nil => exact .nil _
  | step edge _ ih =>
    rcases edge.2.2.2 with e | ⟨a, b, ea, eb, rfl⟩
    · exact .step e ih
    · simpa only [Nat.add_assoc] using Walk.step ea (Walk.step eb ih)

private theorem trim_project {g : Graph V} {v s t : V} {c : ℕ} (hp : Positive g)
    (hl : LoopFree g) (hs : s ≠ v) (ht : t ≠ v) (path : Walk g s t c) :
    Within (trim g v) s t c := by
  induction c using Nat.strong_induction_on generalizing s with
  | h c ih =>
    cases path with
    | nil => exact ⟨0, le_rfl, .nil _⟩
    | @step x y _ w b edge tail =>
      have hw := hp edge
      by_cases hy : y = v
      · subst y
        cases tail with
        | nil => exact (ht rfl).elim
        | @step _ z _ a d exit rest =>
          have hz : z ≠ v := by
            intro h
            subst z
            exact hl v a exit
          obtain ⟨k, hk, projected⟩ := ih d (by omega) hz rest
          by_cases hxz : s = z
          · subst z
            exact ⟨k, by omega, projected⟩
          · exact ⟨(w + a) + k, by omega,
              .step ⟨hs, hz, hxz, Or.inr ⟨w, a, edge, exit, rfl⟩⟩ projected⟩
      · obtain ⟨k, hk, projected⟩ := ih b (by omega) hy tail
        have hxy : s ≠ y := by
          intro h
          subst y
          exact hl s w edge
        exact ⟨w + k, by omega, .step ⟨hs, hy, hxy, Or.inl edge⟩ projected⟩

theorem trim_within_iff {g : Graph V} {v s t : V} (hp : Positive g) (hl : LoopFree g)
    (hs : s ≠ v) (ht : t ≠ v) (budget : ℕ) :
    Within (trim g v) s t budget ↔ Within g s t budget := by
  constructor
  · rintro ⟨c, hc, hw⟩
    exact ⟨c, hc, trim_expand hw⟩
  · rintro ⟨c, hc, hw⟩
    obtain ⟨d, hd, path⟩ := trim_project hp hl hs ht hw
    exact ⟨d, le_trans hd hc, path⟩

/-- Only the two continuing endpoints can acquire a shortcut when the
eliminated vertex has at most two distinct neighbors. -/
theorem trim_two_neighbors {g : Graph V} {v a b x y : V} {c : ℕ}
    (h : ∀ u w, g u v w ∨ g v u w → u = a ∨ u = b) (e : trim g v x y c) :
    g x y c ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  rcases e with ⟨_, _, hxy, e | ⟨_, _, ex, ey, _⟩⟩
  · exact Or.inl e
  · rcases h _ _ (Or.inl ex) with hx | hx <;>
      rcases h _ _ (Or.inr ey) with hy | hy
    · exact (hxy (hx.trans hy.symm)).elim
    · exact Or.inr (Or.inl ⟨hx, hy⟩)
    · exact Or.inr (Or.inr ⟨hx, hy⟩)
    · exact (hxy (hx.trans hy.symm)).elim

def trimMany (g : Graph V) : List V → Graph V
  | [] => g
  | v :: vs => trimMany (trim g v) vs

theorem trimMany_within_iff (g : Graph V) (hp : Positive g) (hl : LoopFree g)
    (removed : List V) (s t : V) (hs : s ∉ removed) (ht : t ∉ removed) (budget : ℕ) :
    Within (trimMany g removed) s t budget ↔ Within g s t budget := by
  induction removed generalizing g with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.mem_cons, not_or] at hs ht
    exact (ih (trim g v) (trim_positive hp) (trim_loopFree g v) hs.2 ht.2).trans
      (trim_within_iff hp hl hs.1 ht.1 budget)

theorem trimMany_expand (g : Graph V) (removed : List V) {s t : V} {c : ℕ}
    (path : Walk (trimMany g removed) s t c) : Walk g s t c := by
  induction removed generalizing g with
  | nil => exact path
  | cons v vs ih => exact trim_expand (ih (trim g v) path)

theorem trimMany_shortest_iff (g : Graph V) (hp : Positive g) (hl : LoopFree g)
    (removed : List V) (s t : V) (hs : s ∉ removed) (ht : t ∉ removed) (c : ℕ) :
    Shortest (trimMany g removed) s t c ↔ Shortest g s t c := by
  constructor
  · intro h
    refine ⟨trimMany_expand g removed h.1, fun d path => ?_⟩
    obtain ⟨e, he, pe⟩ := (trimMany_within_iff g hp hl removed s t hs ht d).mpr
      ⟨d, le_rfl, path⟩
    exact le_trans (h.2 e pe) he
  · intro h
    obtain ⟨e, he, pe⟩ := (trimMany_within_iff g hp hl removed s t hs ht c).mpr
      ⟨c, le_rfl, h.1⟩
    have eq : e = c := le_antisymm he (h.2 _ (trimMany_expand g removed pe))
    subst e
    exact ⟨pe, fun d path => h.2 d (trimMany_expand g removed path)⟩

/-- Optional costs add, with a closure absorbing any other cost. -/
def addCost (a b : Option ℕ) : Option ℕ := do
  let x ← a
  let y ← b
  pure (x + y)

def costs (weights : List (Option ℕ)) : Option ℕ := weights.foldr addCost (some 0)

@[simp] theorem addCost_assoc (a b c : Option ℕ) :
    addCost (addCost a b) c = addCost a (addCost b c) := by
  cases a <;> cases b <;> cases c <;> simp [addCost, Nat.add_assoc]

theorem costs_append (a b : List (Option ℕ)) : costs (a ++ b) = addCost (costs a) (costs b) := by
  induction a with
  | nil =>
    change costs b = addCost (some 0) (costs b)
    cases costs b <;> simp [addCost]
  | cons x xs ih =>
    change addCost x (costs (xs ++ b)) = addCost (addCost x (costs xs)) (costs b)
    rw [ih, addCost_assoc]

theorem costs_none_iff (w : List (Option ℕ)) : costs w = none ↔ none ∈ w := by
  induction w with
  | nil => simp [costs]
  | cons e es ih =>
    change addCost e (costs es) = none ↔ none ∈ e :: es
    cases e <;> cases he : costs es <;> simp_all [addCost]

def originalCost (edges : List (ℕ × Option ℕ)) : ℕ := (edges.map Prod.fst).sum

def denseCost (edges : List (ℕ × Option ℕ)) : Option ℕ :=
  costs (edges.map (fun (w, patch) => patch.map (w + ·)))

def sparseCost (length : ℕ) (patches : List (Option ℕ)) : Option ℕ :=
  (costs patches).map (length + ·)

/-- No patch on a primitive edge is represented by a zero delay. Discard
these entries before query-time aggregation. -/
def listedPatches (edges : List (ℕ × Option ℕ)) : List (Option ℕ) :=
  (edges.map Prod.snd).filter (· != some 0)

theorem cost_drop_zero (d : List (Option ℕ)) :
    costs (d.filter (· != some 0)) = costs d := by
  induction d with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e = some 0
    · subst e
      change costs (es.filter (· != some 0)) = addCost (some 0) (costs es)
      rw [ih]
      cases costs es <;> simp [addCost]
    · have hb : (e != some 0) = true := by simpa using h
      simp only [List.filter_cons, hb, if_true, costs, List.foldr_cons] at ih ⊢
      rw [ih]

/-- Sorted query events need only add listed delays to the original segment
length. Any closure removes the entire link between these split endpoints. -/
theorem sparseCost_eq_denseCost (edges : List (ℕ × Option ℕ)) :
    sparseCost (originalCost edges) (listedPatches edges) = denseCost edges := by
  unfold sparseCost listedPatches
  rw [cost_drop_zero]
  induction edges with
  | nil => rfl
  | cons edge rest ih =>
    rcases edge with ⟨w, delay⟩
    change (addCost delay (costs (rest.map Prod.snd))).map
      ((w + originalCost rest) + ·) =
        addCost (delay.map (w + ·)) (denseCost rest)
    rw [← ih]
    cases delay <;> cases costs (rest.map Prod.snd) <;>
      simp [addCost, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem split_costs (edges : List (Option ℕ)) (terminal : ℕ) :
    costs edges = addCost (costs (edges.take terminal)) (costs (edges.drop terminal)) := by
  rw [← costs_append, List.take_append_drop]

/-- The triangle inequalities written without truncated subtraction. -/
def Lipschitz (g : Graph V) (f : V → ℕ) : Prop :=
  ∀ ⦃u v w⦄, g u v w → f u ≤ f v + w ∧ f v ≤ f u + w

theorem Lipschitz.walk {g : Graph V} {f : V → ℕ} (h : Lipschitz g f)
    {s t : V} {c : ℕ} (path : Walk g s t c) :
    f s ≤ f t + c ∧ f t ≤ f s + c := by
  induction path with
  | nil => simp
  | step e _ ih =>
    obtain ⟨h₁, h₂⟩ := h e
    omega

theorem Lipschitz.trimMany {g : Graph V} {f : V → ℕ} (h : Lipschitz g f) (vs : List V) :
    Lipschitz (trimMany g vs) f := by
  intro u v w e
  exact h.walk (trimMany_expand g vs (by simpa using Walk.step e (.nil v)))

def gap (d : V → ℕ) (t u : V) : ℕ := max (d u - d t) (d t - d u)

private theorem gap_le_gap_add (a b t w : ℕ) (h₁ : a ≤ b + w) (h₂ : b ≤ a + w) :
    max (a - t) (t - a) ≤ max (b - t) (t - b) + w := by
  have hb₁ := le_max_left (b - t) (t - b)
  have hb₂ := le_max_right (b - t) (t - b)
  exact max_le (by omega) (by omega)

theorem gap_lipschitz {g : Graph V} {d : V → ℕ} (h : Lipschitz g d) (t : V) :
    Lipschitz g (gap d t) := by
  intro u v w e
  obtain ⟨h₁, h₂⟩ := h e
  exact ⟨gap_le_gap_add _ _ _ _ h₁ h₂, gap_le_gap_add _ _ _ _ h₂ h₁⟩

def heuristic (landmarks : List (V → ℕ)) (t u : V) : ℕ :=
  landmarks.foldr (fun d h => max (gap d t u) h) 0

theorem heuristic_lipschitz {g : Graph V} (ds : List (V → ℕ))
    (hd : ∀ d ∈ ds, Lipschitz g d) (t : V) : Lipschitz g (heuristic ds t) := by
  induction ds with
  | nil => intro u v w _; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | cons d ds ih =>
    intro u v w e
    obtain ⟨h₁, h₂⟩ := gap_lipschitz (hd d (by simp)) t e
    obtain ⟨h₃, h₄⟩ := ih (fun d hm => hd d (by simp [hm])) e
    change max (gap d t u) (heuristic ds t u) ≤ max (gap d t v) (heuristic ds t v) + w ∧
      max (gap d t v) (heuristic ds t v) ≤ max (gap d t u) (heuristic ds t u) + w
    exact ⟨max_le
      (le_trans h₁ (Nat.add_le_add_right (le_max_left _ _) _))
      (le_trans h₃ (Nat.add_le_add_right (le_max_right _ _) _)),
      max_le
      (le_trans h₂ (Nat.add_le_add_right (le_max_left _ _) _))
      (le_trans h₄ (Nat.add_le_add_right (le_max_right _ _) _))⟩

def potential (ds : List (V → ℕ)) (s t u : V) : ℤ :=
  (heuristic ds t u : ℤ) - heuristic ds s u

def reweighted (g : Graph V) (potential : V → ℤ) : Graph V :=
  fun u v c => ∃ w, g u v w ∧ (c : ℤ) = 2 * w + potential v - potential u

theorem reweight_nonnegative {g : Graph V} {ds : List (V → ℕ)}
    (hd : ∀ d ∈ ds, Lipschitz g d) (s t : V) {u v : V} {w : ℕ} (e : g u v w) :
    0 ≤ 2 * (w : ℤ) + potential ds s t v - potential ds s t u := by
  obtain ⟨h₁, _⟩ := heuristic_lipschitz ds hd t e
  obtain ⟨_, h₂⟩ := heuristic_lipschitz ds hd s e
  unfold potential
  omega

theorem reweight_walk {g : Graph V} {ds : List (V → ℕ)} (hd : ∀ d ∈ ds, Lipschitz g d)
    (s t : V) {u v : V} {c : ℕ} (path : Walk g u v c) :
    ∃ d, Walk (reweighted g (potential ds s t)) u v d ∧
      (d : ℤ) = 2 * c + potential ds s t v - potential ds s t u := by
  induction path with
  | nil => exact ⟨0, .nil _, by omega⟩
  | @step x y z w _ e _ ih =>
    obtain ⟨d, walk, eq⟩ := ih
    let w' := (2 * (w : ℤ) + potential ds s t y - potential ds s t x).toNat
    have hcast : (w' : ℤ) = 2 * (w : ℤ) + potential ds s t y - potential ds s t x :=
      Int.toNat_of_nonneg (reweight_nonnegative hd s t e)
    refine ⟨w' + d, .step ⟨w, e, hcast⟩ walk, ?_⟩
    omega

theorem reweight_unwalk {g : Graph V} {p : V → ℤ} {u v : V} {d : ℕ}
    (path : Walk (reweighted g p) u v d) :
    ∃ c, Walk g u v c ∧ (d : ℤ) = 2 * c + p v - p u := by
  induction path with
  | nil => exact ⟨0, .nil _, by omega⟩
  | step e _ ih =>
    obtain ⟨w, e, eq₁⟩ := e
    obtain ⟨c, path, eq₂⟩ := ih
    exact ⟨w + c, .step e path, by omega⟩

/-- Transfer an exact search result in either direction. The endpoint
potential difference is a constant across all competing walks. -/
theorem reweight_shortest_iff {g : Graph V} {ds : List (V → ℕ)}
    (hd : ∀ d ∈ ds, Lipschitz g d) (s t : V) (c d : ℕ)
    (eq : (d : ℤ) = 2 * c + potential ds s t t - potential ds s t s) :
    Shortest (reweighted g (potential ds s t)) s t d ↔ Shortest g s t c := by
  constructor
  · intro h
    obtain ⟨c', path, e⟩ := reweight_unwalk h.1
    have : c' = c := by omega
    subst c'
    refine ⟨path, fun w hw => ?_⟩
    obtain ⟨v, newPath, e⟩ := reweight_walk hd s t hw
    have := h.2 v newPath
    omega
  · intro h
    obtain ⟨d', path, e⟩ := reweight_walk hd s t h.1
    have : d' = d := by omega
    subst d'
    refine ⟨path, fun w hw => ?_⟩
    obtain ⟨v, oldPath, e⟩ := reweight_unwalk hw
    have := h.2 v oldPath
    omega

section Search

abbrev Labels (V : Type*) := V → Option ℕ

def LabelLE (d : Labels V) (v : V) (cap : ℕ) : Prop :=
  ∃ n, d v = some n ∧ n ≤ cap

/-- The mathematical state of one Dijkstra search. Missing labels are
unreachable so far. A settled label is exact, with every edge relaxed. -/
structure Frontier (g : Graph V) (s : V) (settled : V → Prop) (d : Labels V) : Prop where
  feasible : ∀ ⦃v c⦄, d v = some c → Walk g s v c
  seed : d s = some 0
  exact_label : ∀ ⦃v c⦄, settled v → Walk g s v c → LabelLE d v c
  relaxed : ∀ ⦃u v w c⦄, settled u → g u v w → d u = some c → LabelLE d v (c + w)

def IsMinimum (settled : V → Prop) (d : Labels V) (bound : ℕ) : Prop :=
  ∀ ⦃v c⦄, ¬settled v → d v = some c → bound ≤ c

theorem initial_frontier [DecidableEq V] (g : Graph V) (s : V) :
    Frontier g s (fun _ => False) (fun v => if v = s then some 0 else none) := by
  constructor
  · intro v c eq
    by_cases h : v = s
    · subst v
      simp at eq
      subst c
      exact .nil _
    · simp [h] at eq
  · simp
  · intro v c h _
    exact h.elim
  · intro u v w c h _ _
    exact h.elim

private theorem outside_from_settled {g : Graph V} {s : V} {f : V → Prop} {d : Labels V}
    (inv : Frontier g s f d) {u t : V} {a b : ℕ} (pu : Walk g s u a) (hu : f u)
    (path : Walk g u t b) (ht : ¬f t) :
    ∃ v n m, n + m = a + b ∧ ¬f v ∧ LabelLE d v n ∧ Walk g v t m := by
  induction path generalizing a with
  | nil => exact (ht hu).elim
  | @step x y z w c e tail ih =>
    by_cases hy : f y
    · have ey : Walk g x y w := by simpa using Walk.step e (.nil y)
      obtain ⟨v, n, m, eq, hv, label, pv⟩ := ih (pu.append ey) hy ht
      exact ⟨v, n, m, by omega, hv, label, pv⟩
    · obtain ⟨dist, hd, bound⟩ := inv.exact_label hu pu
      obtain ⟨k, hk, le⟩ := inv.relaxed hu e hd
      exact ⟨y, a + w, c, by omega, hy, ⟨k, hk, by omega⟩, tail⟩

theorem first_outside {g : Graph V} {s t : V} {f : V → Prop} {d : Labels V}
    (inv : Frontier g s f d) {c : ℕ} (path : Walk g s t c) (ht : ¬f t) :
    ∃ v n m, n + m = c ∧ ¬f v ∧ LabelLE d v n ∧ Walk g v t m := by
  by_cases hs : f s
  · simpa using outside_from_settled inv (.nil s) hs path ht
  · exact ⟨s, 0, c, by simp, hs, ⟨0, inv.seed, le_rfl⟩, path⟩

theorem pop_minimum_exact {g : Graph V} {s v : V} {f : V → Prop} {d : Labels V}
    (inv : Frontier g s f d) (hv : ¬f v) {c : ℕ} (label : d v = some c)
    (hmin : IsMinimum f d c) : Shortest g s v c := by
  refine ⟨inv.feasible label, fun w path => ?_⟩
  obtain ⟨u, a, b, eq, hu, ⟨k, hk, hka⟩, _⟩ := first_outside inv path hv
  have := hmin hu hk
  omega

/-- A relaxation step may only lower a finite label and must realize every
finite new label as a walk. All outgoing edges of the popped vertex are
included. These are the operations implemented by the reference relaxation. -/
theorem settle_preserves_frontier {g : Graph V} {s v : V} {f : V → Prop}
    {d d' : Labels V} {c : ℕ} (inv : Frontier g s f d) (hv : ¬f v) (label : d v = some c)
    (hmin : IsMinimum f d c)
    (monotone : ∀ u a, d u = some a → LabelLE d' u a)
    (feasible : ∀ ⦃u a⦄, d' u = some a → Walk g s u a)
    (relax : ∀ u w, g v u w → LabelLE d' u (c + w)) :
    Frontier g s (fun u => f u ∨ u = v) d' := by
  have exactV := pop_minimum_exact inv hv label hmin
  constructor
  · exact feasible
  · obtain ⟨a, eq, ha⟩ := monotone s 0 inv.seed
    rwa [Nat.le_zero.mp ha] at eq
  · intro u w hu path
    rcases hu with old | rfl
    · obtain ⟨a, ha, le⟩ := inv.exact_label old path
      obtain ⟨b, hb, hab⟩ := monotone u a ha
      exact ⟨b, hb, le_trans hab le⟩
    · obtain ⟨a, ha, le⟩ := monotone _ _ label
      exact ⟨a, ha, le_trans le (exactV.2 _ path)⟩
  · intro u z w a hu edge updated
    rcases hu with old | rfl
    · obtain ⟨b, hb, hba⟩ := inv.exact_label old (feasible updated)
      obtain ⟨k, hk, hkb⟩ := inv.relaxed old edge hb
      obtain ⟨m, hm, hm'⟩ := monotone _ _ hk
      exact ⟨m, hm, by omega⟩
    · obtain ⟨k, hk, le⟩ := relax z w edge
      exact ⟨k, hk, Nat.le_trans le (Nat.add_le_add_right (exactV.2 a (feasible updated)) _)⟩

def labelMin : Option ℕ → Option ℕ → Option ℕ
  | none, y => y
  | x, none => x
  | some x, some y => some (min x y)

private theorem labelMin_left (a : ℕ) (b : Option ℕ) :
    ∃ c, labelMin (some a) b = some c ∧ c ≤ a := by
  cases b with
  | none => exact ⟨a, rfl, le_rfl⟩
  | some b => exact ⟨min a b, rfl, min_le_left _ _⟩

private theorem labelMin_right (a : Option ℕ) (b : ℕ) :
    ∃ c, labelMin a (some b) = some c ∧ c ≤ b := by
  cases a with
  | none => exact ⟨b, rfl, le_rfl⟩
  | some a => exact ⟨min a b, rfl, min_le_right _ _⟩

private theorem labelMin_origin {a b : Option ℕ} {n : ℕ} (eq : labelMin a b = some n) :
    a = some n ∨ b = some n := by
  cases a with
  | none => cases b <;> exact Or.inr eq
  | some a =>
    cases b with
    | none => exact Or.inl eq
    | some b =>
      change some (min a b) = some n at eq
      by_cases h : a ≤ b
      · rw [min_eq_left h] at eq
        exact Or.inl eq
      · rw [min_eq_right (by omega)] at eq
        exact Or.inr eq

/-- One executable step on the distance-label function. For parallel arcs
the adjacency function supplies the cheapest present arc. -/
def relaxLabels (d : Labels V) (edge : V → V → Option ℕ) (v : V) (cost : ℕ) : Labels V :=
  fun u => labelMin (d u) ((edge v u).map (cost + ·))

theorem relaxLabels_preserves {g : Graph V} {s v : V} {f : V → Prop}
    {d : Labels V} {c : ℕ} (inv : Frontier g s f d) (hv : ¬f v) (label : d v = some c)
    (hmin : IsMinimum f d c) (edge : V → V → Option ℕ)
    (sound : ∀ u w, edge v u = some w → g v u w)
    (minimal : ∀ u w, g v u w → ∃ b, edge v u = some b ∧ b ≤ w) :
    Frontier g s (fun u => f u ∨ u = v) (relaxLabels d edge v c) := by
  apply settle_preserves_frontier inv hv label hmin
  · intro u a eq
    change ∃ w, labelMin (d u) ((edge v u).map (c + ·)) = some w ∧ w ≤ a
    rw [eq]
    exact labelMin_left _ _
  · intro u a eq
    rcases labelMin_origin eq with old | extended
    · exact inv.feasible old
    · cases he : edge v u with
      | none => simp [he] at extended
      | some w =>
        simp [he] at extended
        subst a
        have last : Walk g v u w := by simpa using Walk.step (sound u w he) (.nil u)
        exact (inv.feasible label).append last
  · intro u w he
    obtain ⟨b, hb, le⟩ := minimal u w he
    have opt := labelMin_right (d u) (c + b)
    obtain ⟨k, hk, hkb⟩ := opt
    exact ⟨k, by simpa [relaxLabels, hb] using hk, by omega⟩

theorem meeting_feasible {g : Graph V} {s t v : V} {fs bs : V → Prop}
    {f b : Labels V} (fi : Frontier g s fs f) (bi : Frontier (flip g) t bs b)
    {a c : ℕ} (ha : f v = some a) (hc : b v = some c) : Walk g s t (a + c) :=
  (fi.feasible ha).append (bi.feasible hc).reverse

/-- No finite unpopped label means every reachable vertex has been settled. -/
theorem exhausted_frontier {g : Graph V} {s t : V} {f : V → Prop}
    {d : Labels V} (inv : Frontier g s f d)
    (empty : ∀ ⦃v c⦄, ¬f v → d v ≠ some c) {w : ℕ} (path : Walk g s t w) : f t := by
  by_contra ht
  obtain ⟨u, _, _, _, hu, ⟨k, hk, _⟩, _⟩ := first_outside inv path ht
  exact empty (c := k) hu hk

/-- Every meeting of two finite labels is represented by an incumbent at
least as good as that meeting. The incumbent itself must be feasible. -/
def CoversMeetings (f b : Labels V) (best : Option ℕ) : Prop :=
  ∀ ⦃v a c⦄, f v = some a → b v = some c → ∃ score, best = some score ∧ score ≤ a + c

private theorem cover_lower {f b : Labels V} {best : Option ℕ} (cover : CoversMeetings f b best)
    {v : V} {u w : ℕ} (hf : LabelLE f v u) (hb : LabelLE b v w) :
    ∃ c, best = some c ∧ c ≤ u + w := by
  obtain ⟨x, hx, le₁⟩ := hf
  obtain ⟨y, hy, le₂⟩ := hb
  obtain ⟨c, eq, le⟩ := cover hx hy
  exact ⟨c, eq, by omega⟩

theorem initial_meetings [DecidableEq V] {s t : V} (hst : s ≠ t) :
    CoversMeetings (fun v => if v = s then some 0 else none)
      (fun v => if v = t then some 0 else none) none := by
  intro v a c ha hc
  by_cases h : v = s
  · subst v
    simp [hst] at hc
  · simp [h] at ha

/-- Update the incumbent whenever a successful relaxation changes a label.
Unchanged meetings are still covered by monotonicity of the incumbent. -/
theorem cover_after_relax {f f' b : Labels V} {oldBest best : Option ℕ}
    (prev : CoversMeetings f b oldBest)
    (nonincrease : ∀ a, oldBest = some a → ∃ c, best = some c ∧ c ≤ a)
    (new : ∀ v a c, f v ≠ some a → f' v = some a → b v = some c →
      ∃ score, best = some score ∧ score ≤ a + c) :
    CoversMeetings f' b best := by
  intro v a c ha hc
  by_cases h : f v = some a
  · obtain ⟨score, eq, le⟩ := prev h hc
    obtain ⟨score', eq', le'⟩ := nonincrease score eq
    exact ⟨score', eq', le_trans le' le⟩
  · exact new v a c h ha hc

/-- Every competing walk either supplies a meeting valued at most its cost,
or costs at least the sum of the two minimum queue keys. -/
theorem two_frontiers_bound {g : Graph V} {s t : V} {fs bs : V → Prop}
    {f b : Labels V} {best : Option ℕ} (fi : Frontier g s fs f)
    (bi : Frontier (flip g) t bs b) (cover : CoversMeetings f b best)
    {fm bm : ℕ} (hf : IsMinimum fs f fm) (hb : IsMinimum bs b bm)
    {w : ℕ} (path : Walk g s t w) :
    (∃ c, best = some c ∧ c ≤ w) ∨ fm + bm ≤ w := by
  by_cases ht : fs t
  · have le := cover_lower cover (fi.exact_label ht path) ⟨0, bi.seed, le_rfl⟩
    exact Or.inl (by simpa using le)
  · obtain ⟨v, a, c, eq, fv, fd, tail⟩ := first_outside fi path ht
    by_cases bv : bs v
    · obtain ⟨score, hscore, le⟩ := cover_lower cover fd (bi.exact_label bv tail.reverse)
      exact Or.inl ⟨score, hscore, by omega⟩
    · obtain ⟨x, i, j, eq', bx, ⟨bd, hbd, hdi⟩, _⟩ :=
        first_outside bi tail.reverse bv
      obtain ⟨l, hl, hla⟩ := fd
      have := hf fv hl
      have := hb bx hbd
      exact Or.inr (by omega)

theorem bidirectional_stop {g : Graph V} {s t : V} {fs bs : V → Prop}
    {f b : Labels V} {fm bm score : ℕ} (fi : Frontier g s fs f)
    (bi : Frontier (flip g) t bs b) (cover : CoversMeetings f b (some score))
    (hf : IsMinimum fs f fm) (hb : IsMinimum bs b bm)
    (stop : score ≤ fm + bm) (incumbent : Walk g s t score) :
    Shortest g s t score := by
  refine ⟨incumbent, fun w path => ?_⟩
  rcases two_frontiers_bound fi bi cover hf hb path with ⟨c, hc, le⟩ | le
  · cases hc
    exact le
  · exact le_trans stop le

/-- If either queue is exhausted, every reachable walk is bounded below by
a covered meeting. With no incumbent the target is unreachable. -/
theorem bidirectional_exhaustion {g : Graph V} {s t : V} {fs bs : V → Prop}
    {f b : Labels V} {best : Option ℕ} (fi : Frontier g s fs f)
    (bi : Frontier (flip g) t bs b) (cover : CoversMeetings f b best)
    (empty : (∀ ⦃v c⦄, ¬fs v → f v ≠ some c) ∨ (∀ ⦃v c⦄, ¬bs v → b v ≠ some c))
    {w : ℕ} (path : Walk g s t w) : ∃ c, best = some c ∧ c ≤ w := by
  rcases empty with ff | bb
  · have ht := exhausted_frontier fi ff path
    simpa using cover_lower cover (fi.exact_label ht path) ⟨0, bi.seed, le_rfl⟩
  · have hs := exhausted_frontier bi bb path.reverse
    simpa using cover_lower cover ⟨0, fi.seed, le_rfl⟩ (bi.exact_label hs path.reverse)

end Search

/-- A complete distance certificate for the original graph: any certified
shortest answer after trimming and ALT reweighting decodes to the original
shortest answer, provided source and target were retained. -/
theorem query_distance {g : Graph V} (hp : Positive g) (hl : LoopFree g)
    (removed : List V) (s t : V) (hs : s ∉ removed) (ht : t ∉ removed)
    (ds : List (V → ℕ)) (hd : ∀ f ∈ ds, Lipschitz g f)
    (c score : ℕ) (decode : (score : ℤ) = 2 * c + potential ds s t t - potential ds s t s) :
    Shortest (reweighted (trimMany g removed) (potential ds s t)) s t score ↔
      Shortest g s t c :=
  (reweight_shortest_iff (fun f hm => (hd f hm).trimMany removed) s t c score decode).trans
    (trimMany_shortest_iff g hp hl removed s t hs ht c)

/-- Every returned key distance has an integer decoding, witnessed by
expansion, and the decoded value is the original shortest distance. -/
theorem query_decode {g : Graph V} (hp : Positive g) (hl : LoopFree g)
    (removed : List V) (s t : V) (hs : s ∉ removed) (ht : t ∉ removed)
    (ds : List (V → ℕ)) (hd : ∀ f ∈ ds, Lipschitz g f) {score : ℕ}
    (result : Shortest (reweighted (trimMany g removed) (potential ds s t)) s t score) :
    ∃ c, Shortest g s t c ∧ (score : ℤ) = 2 * c + potential ds s t t - potential ds s t s := by
  obtain ⟨c, _, decode⟩ := reweight_unwalk result.1
  exact ⟨c, (query_distance hp hl removed s t hs ht ds hd c score decode).mp result, decode⟩

theorem query_reachable {g : Graph V} (hp : Positive g) (hl : LoopFree g)
    (removed : List V) (s t : V) (hs : s ∉ removed) (ht : t ∉ removed)
    (ds : List (V → ℕ)) (hd : ∀ f ∈ ds, Lipschitz g f) :
    (∃ score, Walk (reweighted (trimMany g removed) (potential ds s t)) s t score) ↔
      ∃ c, Walk g s t c := by
  constructor
  · rintro ⟨d, path⟩
    obtain ⟨c, old, _⟩ := reweight_unwalk path
    exact ⟨c, trimMany_expand g removed old⟩
  · rintro ⟨c, path⟩
    obtain ⟨_, _, short⟩ := (trimMany_within_iff g hp hl removed s t hs ht c).mpr
      ⟨c, le_rfl, path⟩
    obtain ⟨d, result, _⟩ := reweight_walk (fun f hm => (hd f hm).trimMany removed) s t short
    exact ⟨d, result⟩

end RoadRouting
