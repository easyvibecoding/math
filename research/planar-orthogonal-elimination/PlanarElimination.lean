import OrthogonalEmbeddability

namespace PlanarElimination

open Matrix OrthogonalEmbeddability
open scoped Matrix

universe u v w

inductive Step (V : Type u)
  | free
  | once (a : V)
  | twice (a b : V)

def Step.parents {V : Type u} : Step V → List V
  | .free => []
  | .once a => [a]
  | .twice a b => [a, b]

def Step.eval {V : Type u} {R : Type v} [CommRing R]
    (assignment : V → VecOver R) (seed : VecOver R) : Step V → VecOver R
  | .free => seed
  | .once a => assignment a ×₃ seed
  | .twice a b => assignment a ×₃ assignment b

theorem parents_perpendicular {V : Type u} {R : Type v} [CommRing R]
    (assignment : V → VecOver R) (seed : VecOver R) (step : Step V)
    {u : V} (hu : u ∈ step.parents) : assignment u ⬝ᵥ step.eval assignment seed = 0 := by
  cases step with
  | free => simp [Step.parents] at hu
  | once a =>
    have hua : u = a := by simpa [Step.parents] using hu
    subst u
    exact dot_self_cross _ _
  | twice a b =>
    simp only [Step.parents, List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl
    · exact dot_self_cross _ _
    · exact dot_cross_self _ _

theorem circuit_edges {V : Type u} {R : Type v} [CommRing R] {G : SimpleGraph V}
    (assignment : V → VecOver R) (seed : V → VecOver R) (step : V → Step V)
    (hstep : ∀ v, assignment v = (step v).eval assignment (seed v))
    (hcover : ∀ a b, G.Adj a b → a ∈ (step b).parents ∨ b ∈ (step a).parents) :
    ∀ a b, G.Adj a b → assignment a ⬝ᵥ assignment b = 0 := by
  intro a b hab
  rcases hcover a b hab with ha | hb
  · exact (hstep b) ▸ parents_perpendicular assignment (seed b) (step b) ha
  · rw [dotProduct_comm]
    exact (hstep a) ▸ parents_perpendicular assignment (seed a) (step a) hb

theorem cross_preimage {K : Type v} [Field K] {p q : VecOver K}
    (hp : p ≠ 0) (hpq : p ⬝ᵥ q = 0) : ∃ u, p ×₃ u = q := by
  have h : ∃ i : Fin 3, p i ≠ 0 := by
    by_contra! hzero
    exact hp (funext hzero)
  obtain ⟨i, hi⟩ := h
  let e : VecOver K := Pi.single i 1
  have hpe : p ⬝ᵥ e = p i := by
    classical
    exact dotProduct_single_one p i
  refine ⟨q ×₃ ((p i)⁻¹ • e), ?_⟩
  rw [cross_triple, hpq, zero_smul, sub_zero, dotProduct_smul, hpe]
  simp [hi]

theorem forced_direction {K : Type v} [Field K] {a b c : VecOver K}
    (hab : a ×₃ b ≠ 0) (hc : c ≠ 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0) :
    ∃ t : K, t ≠ 0 ∧ c = t • (a ×₃ b) := by
  obtain ⟨t, ht⟩ := (cross_zero_iff_multiple hab).mp
    (common_normals_parallel hab (dot_self_cross _ _) hac (dot_cross_self _ _) hbc)
  exact ⟨t, fun htzero => hc (by simp [ht, htzero]), ht⟩

theorem map_cross {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : VecOver R) :
    (fun j => f ((a ×₃ b) j)) = (fun j => f (a j)) ×₃ (fun j => f (b j)) := by
  funext j
  fin_cases j <;> simp [cross_apply]

theorem map_dot {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : VecOver R) :
    f (a ⬝ᵥ b) = (fun j => f (a j)) ⬝ᵥ (fun j => f (b j)) := by
  simp [dotProduct, map_sum]

/-- A checked ring reduction suffices to prove nonvanishing over the original ring.
    The exact edge equalities follow separately from the cross-product circuit. -/
theorem embedding_lifts {V : Type u} {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    {G : SimpleGraph V} (f : R →+* S) (a : V → VecOver R)
    (he : ∀ i j, G.Adj i j → a i ⬝ᵥ a j = 0)
    (hm : IsEmbedding G (fun i j => f (a i j))) : IsEmbedding G a := by
  refine ⟨?_, ?_, he⟩
  · intro i hi
    exact hm.nonzero i (by funext k; simp [hi])
  · intro i j hij hz
    apply hm.distinct i j hij
    rw [← map_cross, hz]
    funext k
    simp

theorem nonedges_lift {V : Type u} {R : Type v} {S : Type w} [CommRing R] [CommRing S]
    {G : SimpleGraph V} (f : R →+* S) (a : V → VecOver R)
    (hm : ∀ i j, i ≠ j → ¬ G.Adj i j → (fun k => f (a i k)) ⬝ᵥ (fun k => f (a j k)) ≠ 0) :
    ∀ i j, i ≠ j → ¬ G.Adj i j → a i ⬝ᵥ a j ≠ 0 := by
  intro i j hd hn hz
  exact hm i j hd hn (by rw [← map_dot, hz, map_zero])

def pappusLine {R : Type v} [CommRing R] (a b : R) : VecOver R := ![-a, -b, 1]

def pappusIntersection {R : Type v} [CommRing R] (a b c d : R) : VecOver R :=
  pappusLine a d ×₃ pappusLine c b

theorem pappus_sum {R : Type v} [CommRing R] (a b c d e f : R) :
    pappusIntersection a b c d + pappusIntersection c d e f = pappusIntersection a b e f := by
  funext j
  fin_cases j <;> simp [pappusIntersection, pappusLine, cross_apply] <;> ring

def moment {R : Type v} [CommRing R] (s : R) : VecOver R := ![1, s, s * s]

def secant {R : Type v} [CommRing R] (a b : R) : VecOver R := ![a * b, -(a + b), 1]

theorem moment_secant {R : Type v} [CommRing R] (s a b : R) :
    moment s ⬝ᵥ secant a b = (s - a) * (s - b) := by
  simp [moment, secant, vec3_dotProduct]
  ring

theorem moment_distinct {K : Type v} [Field K] {a b : K} (h : a ≠ b) :
    moment a ×₃ moment b ≠ 0 := by
  intro hz
  have z := congrFun hz 2
  simp [moment, cross_apply] at z
  exact h (sub_eq_zero.mp z).symm

theorem secant_separation {s a b : ℚ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b) :
    moment s ×₃ secant a b ≠ 0 := by
  intro hz
  have z := congrFun hz 2
  simp [moment, secant, cross_apply] at z
  have hmul : 0 < s * (a * b) := mul_pos hs (mul_pos ha hb)
  linarith

theorem moments_nonorthogonal {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    moment a ⬝ᵥ moment b ≠ 0 := by
  apply ne_of_gt
  simp [moment, vec3_dotProduct]
  positivity

theorem secants_nonorthogonal {a b c d : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    secant a b ⬝ᵥ secant c d ≠ 0 := by
  have h : secant a b ⬝ᵥ secant c d = (a * b) * (c * d) + (a + b) * (c + d) + 1 := by
    simp [secant, vec3_dotProduct]
    ring
  rw [h]
  exact ne_of_gt (by positivity)

theorem distinct_secants {K : Type v} [Field K] {a b c d : K}
    (hab : a ≠ b) (h : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    secant a b ×₃ secant c d ≠ 0 := by
  intro hz
  have hn : secant a b ≠ 0 := by
    intro hzero
    have z := congrFun hzero 2
    simp [secant] at z
  obtain ⟨t, heq⟩ := (cross_zero_iff_multiple hn).mp hz
  have ht : t = 1 := by
    have z := congrFun heq 2
    simpa [secant, Pi.smul_apply] using z.symm
  have ha : moment a ⬝ᵥ secant c d = 0 := by rw [heq, ht, one_smul, moment_secant, sub_self, zero_mul]
  have hb : moment b ⬝ᵥ secant c d = 0 := by rw [heq, ht, one_smul, moment_secant, sub_self, mul_zero]
  rw [moment_secant, mul_eq_zero] at ha hb
  apply h
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm))
  · exact Or.inl ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · exact Or.inr ⟨sub_eq_zero.mp ha, sub_eq_zero.mp hb⟩
  · exact False.elim (hab ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm))

#print axioms circuit_edges
#print axioms cross_preimage
#print axioms forced_direction
#print axioms embedding_lifts
#print axioms nonedges_lift
#print axioms pappus_sum
#print axioms moment_secant
#print axioms distinct_secants

end PlanarElimination
