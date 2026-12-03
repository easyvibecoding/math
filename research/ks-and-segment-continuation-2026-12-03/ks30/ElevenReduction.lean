import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace KS30

variable {V K : Type*}

def OrthogonalTriple (R : V → V → Prop) (a b c : V) : Prop :=
  R a b ∧ R a c ∧ R b c

def CoveredByTriple (R : V → V → Prop) (a : V) : Prop :=
  ∃ b c, OrthogonalTriple R a b c

def Colouring010 (R : V → V → Prop) (chosen : V → Prop) : Prop :=
  (∀ a b, R a b → chosen a → chosen b → False) ∧
    ∀ a b c, OrthogonalTriple R a b c → chosen a ∨ chosen b ∨ chosen c

/-- A colouring of the covered rays extends by selecting no uncovered ray. -/
theorem extend_colouring_from_covered {R : V → V → Prop} (symm : Symmetric R)
    (chosen : Subtype (CoveredByTriple R) → Prop)
    (h : Colouring010 (fun a b : Subtype (CoveredByTriple R) => R a.val b.val) chosen) :
    Colouring010 R (fun v => ∃ hv : CoveredByTriple R v, chosen ⟨v, hv⟩) := by
  constructor
  · rintro a b ab ⟨ha, sa⟩ ⟨hb, sb⟩
    exact h.1 ⟨a, ha⟩ ⟨b, hb⟩ ab sa sb
  · rintro a b c ⟨ab, ac, bc⟩
    have ha : CoveredByTriple R a := ⟨b, c, ab, ac, bc⟩
    have hb : CoveredByTriple R b := ⟨a, c, symm ab, bc, ac⟩
    have hc : CoveredByTriple R c := ⟨a, b, symm ac, symm bc, ab⟩
    rcases h.2 ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ⟨ab, ac, bc⟩ with sa | sb | sc
    · exact Or.inl ⟨ha, sa⟩
    · exact Or.inr (Or.inl ⟨hb, sb⟩)
    · exact Or.inr (Or.inr ⟨hc, sc⟩)

def NoCommonPair (R : V → V → Prop) : Prop :=
  ∀ a b c d, a ≠ b → c ≠ d → R a c → R b c → R a d → R b d → False

/-- Four-cycle freeness forces at most one cross edge for two disjoint triples. -/
theorem unique_cross_slot {R : V → V → Prop} (symm : Symmetric R) (noFour : NoCommonPair R)
    {A B : Fin 3 → V} (injA : Function.Injective A) (injB : Function.Injective B)
    (orthA : ∀ i j, i ≠ j → R (A i) (A j)) (orthB : ∀ i j, i ≠ j → R (B i) (B j))
    (disjoint : ∀ i j, A i ≠ B j)
    {u u' v v' : Fin 3} (first : R (A u) (B v)) (second : R (A u') (B v')) :
    u = u' ∧ v = v' := by
  have third : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  by_cases hu : u = u'
  · subst u'
    refine ⟨rfl, ?_⟩
    by_contra hv
    obtain ⟨k, vk, v'k⟩ := third v v' hv
    exact noFour (B v) (B v') (A u) (B k) (fun h => hv (injB h)) (disjoint u k)
      (symm first) (symm second) (orthB v k vk) (orthB v' k v'k)
  · by_cases hv : v = v'
    · subst v'
      obtain ⟨k, uk, u'k⟩ := third u u' hu
      exact False.elim (noFour (A u) (A u') (B v) (A k) (fun h => hu (injA h))
        (disjoint k v).symm first second (orthA u k uk) (orthA u' k u'k))
    · exact False.elim (noFour (A u) (B v') (B v) (A u') (disjoint u v')
        (disjoint u' v).symm first (orthB v' v (fun eq => hv eq.symm)) (orthA u u' hu) (symm second))

/-- On disjoint labelled bases the colour clauses enumerate every independent
one-ray-per-basis selection. The no-extra-triples premise is explicit. -/
theorem colouring_iff_transversal {R : (K × Fin 3) → (K × Fin 3) → Prop}
    (irrefl : Irreflexive R)
    (allFrames : ∀ i, OrthogonalTriple R (i, 0) (i, 1) (i, 2))
    (onlyFrames : ∀ a b c, OrthogonalTriple R a b c → a.1 = b.1 ∧ a.1 = c.1) :
    (∃ chosen, Colouring010 R chosen) ↔
    ∃ f : K → Fin 3, ∀ i j, i ≠ j → ¬ R (i, f i) (j, f j) := by
  constructor
  · rintro ⟨chosen, h⟩
    have each : ∀ i, ∃ a : Fin 3, chosen (i, a) := by
      intro i
      rcases h.2 (i, 0) (i, 1) (i, 2) (allFrames i) with h0 | h1 | h2
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
      · exact ⟨2, h2⟩
    choose f hf using each
    exact ⟨f, fun i j _ edge => h.1 _ _ edge (hf i) (hf j)⟩
  · rintro ⟨f, safe⟩
    refine ⟨fun v => v.2 = f v.1, ?_, ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ edge s t
      change a = f i at s
      change b = f j at t
      subst a
      subst b
      by_cases eq : i = j
      · subst j
        exact irrefl _ edge
      · exact safe i j eq edge
    · rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ tri
      obtain ⟨ij, ik⟩ := onlyFrames _ _ _ tri
      change i = j at ij
      change i = k at ik
      subst j
      subst k
      have ab : a ≠ b := fun eq => by subst b; exact irrefl _ tri.1
      have ac : a ≠ c := fun eq => by subst c; exact irrefl _ tri.2.1
      have bc : b ≠ c := fun eq => by subst c; exact irrefl _ tri.2.2
      exact (by decide : ∀ a b c d : Fin 3,
        a ≠ b → a ≠ c → b ≠ c → a = d ∨ b = d ∨ c = d) a b c (f i) ab ac bc

/-- Listing all complete triples gives exactly the set of covered rays. -/
theorem mem_listed_bases_iff_covered {R : V → V → Prop} [DecidableEq V]
    (symm : Symmetric R) (bases : Finset (Finset V))
    (complete : ∀ S, S ∈ bases ↔ ∃ a b c, OrthogonalTriple R a b c ∧ S = {a, b, c})
    (v : V) : v ∈ bases.biUnion id ↔ CoveredByTriple R v := by
  constructor
  · intro member
    obtain ⟨S, hS, memS⟩ := Finset.mem_biUnion.mp member
    obtain ⟨a, b, c, ⟨ab, ac, bc⟩, rfl⟩ := (complete S).mp hS
    rcases (show v = a ∨ v = b ∨ v = c by simpa using memS) with rfl | rfl | rfl
    · exact ⟨b, c, ab, ac, bc⟩
    · exact ⟨a, c, symm ab, bc, ac⟩
    · exact ⟨a, b, symm ac, symm bc, ab⟩
  · rintro ⟨b, c, orth⟩
    exact Finset.mem_biUnion.mpr ⟨{v, b, c}, (complete _).mpr ⟨v, b, c, orth, rfl⟩, by simp⟩

/-- If at most ten triples cover more than 29 rays, every incidence has a
  different ray. The two colouring premises are the geometric inputs. -/
theorem eleven_basis_lower_bound_of {R : V → V → Prop} [DecidableEq V]
    (symm : Symmetric R) (irrefl : Irreflexive R) (bases : Finset (Finset V))
    (complete : ∀ S, S ∈ bases ↔ ∃ a b c, OrthogonalTriple R a b c ∧ S = {a, b, c})
    (small : (bases.biUnion id).card ≤ 29 →
      ∃ chosen : Subtype (CoveredByTriple R) → Prop,
        Colouring010 (fun a b : Subtype (CoveredByTriple R) => R a.val b.val) chosen)
    (ten : bases.card = 10 → bases.toSet.PairwiseDisjoint id →
      ∃ chosen, Colouring010 R chosen)
    (uncolourable : ¬ ∃ chosen, Colouring010 R chosen) :
    11 ≤ bases.card := by
  classical
  by_contra count
  have atMost : bases.card ≤ 10 := by omega
  by_cases few : (bases.biUnion id).card ≤ 29
  · obtain ⟨chosen, h⟩ := small few
    exact uncolourable ⟨_, extend_colouring_from_covered symm chosen h⟩
  let incidence := bases.sigma (fun S => S)
  let ray : (Σ _ : Finset V, V) → V := fun x => x.2
  have incidenceCount : incidence.card = bases.card * 3 := by
    rw [Finset.card_sigma]
    apply Finset.sum_const_nat
    intro S hS
    obtain ⟨a, b, c, ⟨ab, ac, bc⟩, rfl⟩ := (complete S).mp hS
    have hab : a ≠ b := fun h => irrefl a (h ▸ ab)
    have hac : a ≠ c := fun h => irrefl a (h ▸ ac)
    have hbc : b ≠ c := fun h => irrefl b (h ▸ bc)
    simp [hab, hac, hbc]
  have cover : incidence.image ray = bases.biUnion id := by
    ext v
    simp only [incidence, ray, Finset.mem_image, Finset.mem_sigma, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨S, y⟩, hS, rfl⟩
      exact ⟨S, hS.1, hS.2⟩
    · rintro ⟨S, hS, hv⟩
      exact ⟨⟨S, v⟩, ⟨hS, hv⟩, rfl⟩
  have le := Finset.card_image_le (s := incidence) (f := ray)
  rw [cover, incidenceCount] at le
  have exactly : bases.card = 10 := by omega
  have imageSame : (incidence.image ray).card = incidence.card := by
    rw [cover, incidenceCount]
    omega
  have rayInjective := Finset.card_image_iff.mp imageSame
  have disjoint : bases.toSet.PairwiseDisjoint id := by
    intro S hS T hT different
    apply Finset.disjoint_left.mpr
    intro v hvS hvT
    have s : (⟨S, v⟩ : Σ _ : Finset V, V) ∈ incidence := Finset.mem_sigma.mpr ⟨hS, hvS⟩
    have t : (⟨T, v⟩ : Σ _ : Finset V, V) ∈ incidence := Finset.mem_sigma.mpr ⟨hT, hvT⟩
    exact different (congrArg Sigma.fst (rayInjective s t rfl))
  exact uncolourable (ten exactly disjoint)

/-- The orthogonality graph of real projective rays in dimension three. -/
abbrev RealSpace3 := EuclideanSpace ℝ (Fin 3)

abbrev RealRay := {U : Submodule ℝ RealSpace3 // Module.finrank ℝ U = 1}

open scoped InnerProductSpace in
def rayOrthogonal (a b : RealRay) : Prop := b.val ≤ a.valᗮ

open scoped InnerProductSpace in
theorem rayOrthogonal_symm : Symmetric rayOrthogonal := by
  intro a b h
  change b.val ≤ a.valᗮ at h
  exact (Submodule.le_orthogonal_orthogonal a.val).trans (Submodule.orthogonal_le h)

open scoped InnerProductSpace in
theorem rayOrthogonal_irrefl : Irreflexive rayOrthogonal := by
  intro a h
  have zero : a.val ≤ ⊥ := by
    simpa only [Submodule.inf_orthogonal_eq_bot] using
      (le_inf le_rfl h : a.val ≤ a.val ⊓ a.valᗮ)
  have rank := a.property
  rw [le_bot_iff.mp zero, finrank_bot] at rank
  omega

open scoped InnerProductSpace in
theorem rayOrthogonal_noCommonPair : NoCommonPair rayOrthogonal := by
  intro a b c d hab hcd ac bc ad bd
  let span := a.val ⊔ b.val
  have ra := a.property
  have rb := b.property
  have rs : 2 ≤ Module.finrank ℝ span := by
    by_contra below
    have ea : a.val = span := Submodule.eq_of_le_of_finrank_le le_sup_left (by omega)
    have eb : b.val = span := Submodule.eq_of_le_of_finrank_le le_sup_right (by omega)
    exact hab (Subtype.ext (ea.trans eb.symm))
  have dim := span.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at dim
  have rc := c.property
  have rd := d.property
  have hc : c.val ≤ spanᗮ := by
    change c.val ≤ (a.val ⊔ b.val)ᗮ
    rw [← Submodule.inf_orthogonal]
    exact le_inf ac bc
  have hd : d.val ≤ spanᗮ := by
    change d.val ≤ (a.val ⊔ b.val)ᗮ
    rw [← Submodule.inf_orthogonal]
    exact le_inf ad bd
  have ec := Submodule.eq_of_le_of_finrank_le hc (by omega)
  have ed := Submodule.eq_of_le_of_finrank_le hd (by omega)
  exact hcd (Subtype.ext (ec.trans ed.symm))

/-- A cross edge between intersecting orthogonal triples has an endpoint
in both triples. -/
theorem overlapping_basis_edge {R : V → V → Prop} [DecidableEq V] (noFour : NoCommonPair R)
    {A B : Finset V} (size : A.card = 3)
    (orthA : A.toSet.Pairwise R) (orthB : B.toSet.Pairwise R)
    (overlap : ¬ Disjoint A B) {u v : V} (hu : u ∈ A) (hv : v ∈ B) (edge : R u v) :
    u ∈ B ∨ v ∈ A := by
  by_contra! h
  obtain ⟨r, hrA, hrB⟩ : ∃ r, r ∈ A ∧ r ∈ B := by
    by_contra! none
    exact overlap (Finset.disjoint_left.mpr fun r hA hB => none r hA hB)
  have ur : u ≠ r := fun eq => h.1 (eq ▸ hrB)
  have rv : r ≠ v := fun eq => h.2 (eq ▸ hrA)
  have hu' := Finset.mem_erase.mpr ⟨ur, hu⟩
  have nonempty : ((A.erase r).erase u).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hu', Finset.card_erase_of_mem hrA, size]
    decide
  obtain ⟨w, hw⟩ := nonempty
  obtain ⟨wu, hw'⟩ := Finset.mem_erase.mp hw
  obtain ⟨wr, hwA⟩ := Finset.mem_erase.mp hw'
  exact noFour u r v w ur (fun eq => h.2 (eq ▸ hwA)) edge
    (orthB hrB hv rv) (orthA hu hwA wu.symm) (orthA hrA hwA wr.symm)

/-- The input list is in decreasing order. Recursing on the tail first
processes the candidates from smallest to largest. -/
def greedyKeep [DecidableEq V] (R : V → V → Prop) [DecidableRel R] : List V → Finset V
  | [] => ∅
  | v :: tail =>
    let earlier := greedyKeep R tail
    if (earlier.filter (fun u => R u v)).Nonempty then earlier else insert v earlier

theorem greedyKeep_spec {R : V → V → Prop} [LinearOrder V] [DecidableRel R]
    (symm : Symmetric R) (irrefl : Irreflexive R) (xs : List V) (decreasing : xs.Pairwise (· > ·)) :
    (∀ v ∈ greedyKeep R xs, v ∈ xs) ∧
    (∀ a ∈ greedyKeep R xs, ∀ b ∈ greedyKeep R xs, ¬ R a b) ∧
    (∀ v ∈ xs, v ∈ greedyKeep R xs ∨ ∃ u ∈ greedyKeep R xs, u < v ∧ R u v) := by
  induction xs with
  | nil => simp [greedyKeep]
  | cons v tail ih =>
    obtain ⟨before, sortedTail⟩ := List.pairwise_cons.mp decreasing
    obtain ⟨members, independent, witness⟩ := ih sortedTail
    simp only [greedyKeep]
    by_cases blocked : ((greedyKeep R tail).filter (fun u => R u v)).Nonempty
    · rw [if_pos blocked]
      refine ⟨fun u hu => List.mem_cons_of_mem v (members u hu), independent, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | ht
      · obtain ⟨u, hu⟩ := blocked
        obtain ⟨kept, edge⟩ := Finset.mem_filter.mp hu
        exact Or.inr ⟨u, kept, before u (members u kept), edge⟩
      · exact witness w ht
    · rw [if_neg blocked]
      have clear : ∀ u ∈ greedyKeep R tail, ¬ R u v :=
        fun u kept edge => blocked ⟨u, Finset.mem_filter.mpr ⟨kept, edge⟩⟩
      have lift {u : V} (hu : u ∈ greedyKeep R tail) : u ∈ insert v (greedyKeep R tail) :=
        Finset.mem_insert_of_mem hu
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        rcases Finset.mem_insert.mp hu with eq | kept
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons_of_mem v (members u kept)
      · intro a ha b hb edge
        rcases Finset.mem_insert.mp ha with ea | ha
        · subst a
          rcases Finset.mem_insert.mp hb with eb | hb
          · subst b
            exact irrefl _ edge
          · exact clear _ hb (symm edge)
        · rcases Finset.mem_insert.mp hb with eb | hb
          · subst b
            exact clear _ ha edge
          · exact independent _ ha _ hb edge
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | ht
        · exact Or.inl (Finset.mem_insert_self _ _)
        · rcases witness w ht with kept | ⟨u, kept, earlier, edge⟩
          · exact Or.inl (lift kept)
          · exact Or.inr ⟨u, lift kept, earlier, edge⟩

/-- If disjoint bases have compatible tentative maxima, the ascending
greedy set is independent and meets every basis, including overlapping ones. -/
theorem greedy_overlapping_transversal {R : V → V → Prop} [LinearOrder V] [DecidableRel R]
    (symm : Symmetric R) (irrefl : Irreflexive R) (noFour : NoCommonPair R)
    (bases : Finset (Finset V)) (pick : Finset V → V)
    (size : ∀ B ∈ bases, B.card = 3) (orth : ∀ B ∈ bases, B.toSet.Pairwise R)
    (pick_mem : ∀ B ∈ bases, pick B ∈ B) (largest : ∀ B ∈ bases, ∀ v ∈ B, v ≤ pick B)
    (safe : ∀ A ∈ bases, ∀ B ∈ bases, Disjoint A B → ¬ R (pick A) (pick B)) :
    let kept := greedyKeep R ((bases.image pick).sort (· ≥ ·))
    (∀ a ∈ kept, ∀ b ∈ kept, ¬ R a b) ∧
    ∀ B ∈ bases, ∃! v, v ∈ kept ∧ v ∈ B := by
  let choices := bases.image pick
  let order := choices.sort (· ≥ ·)
  let kept := greedyKeep R order
  change (∀ a ∈ kept, ∀ b ∈ kept, ¬ R a b) ∧ ∀ B ∈ bases, ∃! v, v ∈ kept ∧ v ∈ B
  obtain ⟨members, independent, witness⟩ := greedyKeep_spec symm irrefl order choices.sort_sorted_gt
  refine ⟨independent, ?_⟩
  intro B hB
  have hit : ∃ v ∈ kept, v ∈ B := by
    have picked : pick B ∈ order := (Finset.mem_sort (· ≥ ·)).mpr (Finset.mem_image_of_mem pick hB)
    rcases witness (pick B) picked with h | ⟨u, keptU, earlier, edge⟩
    · exact ⟨pick B, h, pick_mem B hB⟩
    · have cameFrom : u ∈ choices := (Finset.mem_sort (· ≥ ·)).mp (members u keptU)
      obtain ⟨A, hA, eq⟩ := Finset.mem_image.mp cameFrom
      subst u
      have overlap : ¬ Disjoint A B := fun h => safe A hA B hB h edge
      rcases overlapping_basis_edge noFour (size A hA) (orth A hA) (orth B hB) overlap
        (pick_mem A hA) (pick_mem B hB) edge with here | there
      · exact ⟨pick A, keptU, here⟩
      · exact (not_lt_of_ge (largest A hA (pick B) there) earlier).elim
  obtain ⟨v, kv, vb⟩ := hit
  refine ⟨v, ⟨kv, vb⟩, ?_⟩
  rintro u ⟨ku, ub⟩
  by_contra unequal
  exact independent u ku v kv (orth B hB ub vb unequal)

/-- After the sphere certificate supplies a safe family of maxima, the
greedy set gives a colouring of every complete triple of the ray set. -/
theorem eleven_basis_lower_bound_from_picks {R : V → V → Prop} [LinearOrder V] [DecidableRel R]
    (symm : Symmetric R) (irrefl : Irreflexive R) (noFour : NoCommonPair R)
    (bases : Finset (Finset V))
    (cover : ∀ a b c, OrthogonalTriple R a b c → {a, b, c} ∈ bases)
    (size : ∀ B ∈ bases, B.card = 3) (orth : ∀ B ∈ bases, B.toSet.Pairwise R)
    (certificate : bases.card ≤ 10 → ∃ pick : Finset V → V,
      (∀ B ∈ bases, pick B ∈ B) ∧
      (∀ B ∈ bases, ∀ v ∈ B, v ≤ pick B) ∧
      (∀ A ∈ bases, ∀ B ∈ bases, Disjoint A B → ¬ R (pick A) (pick B)))
    (uncolourable : ¬ ∃ chosen, Colouring010 R chosen) : 11 ≤ bases.card := by
  by_contra count
  obtain ⟨pick, pickMem, largest, safe⟩ := certificate (by omega)
  let kept := greedyKeep R ((bases.image pick).sort (· ≥ ·))
  obtain ⟨independent, every⟩ := greedy_overlapping_transversal symm irrefl noFour
    bases pick size orth pickMem largest safe
  refine uncolourable ⟨fun v => v ∈ kept, ?_, ?_⟩
  · exact fun a b edge ha hb => independent a ha b hb edge
  · intro a b c triple
    obtain ⟨v, keptV, inside⟩ := (every {a, b, c} (cover a b c triple)).exists
    rcases (show v = a ∨ v = b ∨ v = c by simpa using inside) with rfl | rfl | rfl
    · exact Or.inl keptV
    · exact Or.inr (Or.inl keptV)
    · exact Or.inr (Or.inr keptV)

section RationalControl

private def controlRay (i : Fin 5) : ℚ × ℚ × ℚ :=
  match i.val with
  | 0 => (1, 0, 0)
  | 1 => (0, 1, 0)
  | 2 => (0, 0, 1)
  | 3 => (1, 1, 0)
  | _ => (1, -1, 0)

private def controlDot (u v : ℚ × ℚ × ℚ) : ℚ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

private def controlEdge (a b : Fin 5) : Prop := controlDot (controlRay a) (controlRay b) = 0

local instance : DecidableRel controlEdge := fun a b =>
  inferInstanceAs (Decidable (controlDot (controlRay a) (controlRay b) = 0))

private def controlScore (a : Fin 5) : ℚ :=
  (controlDot (controlRay a) (3, 3, 4)) ^ 2 / (34 * controlDot (controlRay a) (controlRay a))

-- The frames are (0, 1, 2) and (2, 3, 4), both with one high maximum.
example : OrthogonalTriple controlEdge 0 1 2 ∧ OrthogonalTriple controlEdge 2 3 4 := by
  norm_num [OrthogonalTriple, controlEdge, controlRay, controlDot]
example : List.ofFn controlScore = [9/34, 9/34, 8/17, 9/17, 0] := by
  norm_num [List.ofFn_succ, controlScore, controlRay, controlDot]
example : (93/200 : ℚ) < 8/17 ∧ (8/17 : ℚ) < 9/17 := by norm_num

-- Processing 2 first covers both frames. Processing 3 first misses the first one.
example : greedyKeep controlEdge [3, 2] = {2} ∧ greedyKeep controlEdge [2, 3] = {3} := by
  norm_num [greedyKeep, Finset.filter_singleton, controlEdge, controlDot, controlRay]

end RationalControl

end KS30

#print axioms KS30.extend_colouring_from_covered
#print axioms KS30.unique_cross_slot
#print axioms KS30.colouring_iff_transversal
#print axioms KS30.mem_listed_bases_iff_covered
#print axioms KS30.eleven_basis_lower_bound_of
#print axioms KS30.rayOrthogonal_noCommonPair
#print axioms KS30.overlapping_basis_edge
#print axioms KS30.greedy_overlapping_transversal
#print axioms KS30.eleven_basis_lower_bound_from_picks
