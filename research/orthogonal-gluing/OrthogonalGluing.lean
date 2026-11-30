import OrthogonalEmbeddability
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace OrthogonalGluing

open OrthogonalEmbeddability Matrix
open scoped Matrix

abbrev Colour := Bool × Bool
abbrev Slot (E : Type*) := E × Bool

def sign (b : Bool) : ℝ := if b then -1 else 1

@[simp] theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by
  cases b <;> norm_num [sign]

@[simp] theorem abs_sign (b : Bool) : |sign b| = 1 := by
  cases b <;> norm_num [sign]

theorem sign_ne_zero (b : Bool) : sign b ≠ 0 := by
  cases b <;> norm_num [sign]

theorem sign_injective : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> norm_num [sign] at h ⊢

private theorem sign_xor (a b : Bool) : sign (xor a b) = sign a * sign b := by
  cases a <;> cases b <;> norm_num [sign, xor]

@[local simp] private theorem vec_at_two {K : Type*} (x y z : K) :
    (![x, y, z] : Fin 3 → K) 2 = z := rfl

def axis0 : Vec := ![1, 0, 0]
def axis1 : Vec := ![0, 1, 0]
def axis2 : Vec := ![0, 0, 1]

def flip (c : Colour) (u : Vec) : Vec :=
  ![u 0, sign c.1 * u 1, sign c.2 * u 2]

@[simp] theorem flip_dot (c : Colour) (u v : Vec) :
    flip c u ⬝ᵥ flip c v = u ⬝ᵥ v := by
  simp only [flip, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, vec_at_two]
  calc
    _ = u 0 * v 0 + sign c.1 ^ 2 * (u 1 * v 1) +
        sign c.2 ^ 2 * (u 2 * v 2) := by ring
    _ = _ := by simp

def flipLinear (c : Colour) : Vec →ₗ[ℝ] Vec where
  toFun := flip c
  map_add' u v := by
    funext i
    fin_cases i <;> simp [flip, mul_add]
  map_smul' r u := by
    funext i
    fin_cases i <;> simp [flip, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- A map preserving dot products and the first two labelled coordinate rays. -/
structure BoundaryIsometry where
  act : Vec →ₗ[ℝ] Vec
  dot_preserved : ∀ u v, act u ⬝ᵥ act v = u ⬝ᵥ v
  keeps_axis0 : ∃ a : ℝ, act axis0 = a • axis0
  keeps_axis1 : ∃ b : ℝ, act axis1 = b • axis1

def BoundaryIsometry.ofColour (c : Colour) : BoundaryIsometry where
  act := flipLinear c
  dot_preserved := flip_dot c
  keeps_axis0 := ⟨1, by funext i; fin_cases i <;> simp [flipLinear, flip, axis0]⟩
  keeps_axis1 := ⟨sign c.1, by funext i; fin_cases i <;> simp [flipLinear, flip, axis1]⟩

private theorem sign_of_sq_eq_one {a : ℝ} (h : a ^ 2 = 1) : ∃ b, a = sign b := by
  have goal : (a - 1) * (a + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp goal with h | h
  · exact ⟨false, by simp only [sign, Bool.false_eq_true, ↓reduceIte]; linarith⟩
  · exact ⟨true, by simp only [sign, ↓reduceIte]; linarith⟩

/-- Four projective sign choices exhaust the isometries with these two axes fixed. -/
theorem BoundaryIsometry.projective_flip (T : BoundaryIsometry) :
    ∃ (overall : Bool) (c : Colour), ∀ u, T.act u = sign overall • flip c u := by
  obtain ⟨a, a_axis⟩ := T.keeps_axis0
  obtain ⟨b, b_axis⟩ := T.keeps_axis1
  have aa := T.dot_preserved axis0 axis0
  have bb := T.dot_preserved axis1 axis1
  rw [a_axis] at aa
  rw [b_axis] at bb
  have a_sq : a ^ 2 = 1 := by
    simpa [axis0, vec3_dotProduct, Pi.smul_apply, smul_eq_mul, pow_two] using aa
  have b_sq : b ^ 2 = 1 := by
    simpa [axis1, vec3_dotProduct, Pi.smul_apply, smul_eq_mul, pow_two] using bb
  obtain ⟨a_sign, rfl⟩ := sign_of_sq_eq_one a_sq
  obtain ⟨b_sign, rfl⟩ := sign_of_sq_eq_one b_sq
  have a2 := T.dot_preserved axis0 axis2
  have b2 := T.dot_preserved axis1 axis2
  rw [a_axis] at a2
  rw [b_axis] at b2
  have third0 : T.act axis2 0 = 0 := by
    have h : sign a_sign * T.act axis2 0 = 0 := by
      simpa [axis0, axis2, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] using a2
    exact (mul_eq_zero.mp h).resolve_left (sign_ne_zero _)
  have third1 : T.act axis2 1 = 0 := by
    have h : sign b_sign * T.act axis2 1 = 0 := by
      simpa [axis1, axis2, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul] using b2
    exact (mul_eq_zero.mp h).resolve_left (sign_ne_zero _)
  have cc := T.dot_preserved axis2 axis2
  have c_sq : T.act axis2 2 ^ 2 = 1 := by
    simpa [vec3_dotProduct, third0, third1, pow_two] using cc.trans (by
      simp [axis2, vec3_dotProduct])
  obtain ⟨c_sign, cs⟩ := sign_of_sq_eq_one c_sq
  have c_axis : T.act axis2 = sign c_sign • axis2 := by
    funext i
    fin_cases i
    · simpa [axis2] using third0
    · simpa [axis2] using third1
    · simpa [axis2] using cs
  refine ⟨a_sign, (xor a_sign b_sign, xor a_sign c_sign), fun u => ?_⟩
  have decompose : u = u 0 • axis0 + u 1 • axis1 + u 2 • axis2 := by
    funext i
    fin_cases i <;> simp [axis0, axis1, axis2, Pi.smul_apply, smul_eq_mul]
  have image : T.act u = u 0 • T.act axis0 + u 1 • T.act axis1 + u 2 • T.act axis2 := by
    conv_lhs => rw [decompose]
    simp
  have square : sign a_sign * sign a_sign = 1 := by simpa [pow_two] using sign_sq a_sign
  have cancel (b x : ℝ) : sign a_sign * (sign a_sign * b * x) = x * b := calc
    _ = (sign a_sign * sign a_sign) * (x * b) := by ring
    _ = _ := by rw [square, one_mul]
  rw [image, a_axis, b_axis, c_axis]
  funext i
  fin_cases i <;>
    simp [flip, axis0, axis1, axis2, Pi.smul_apply, smul_eq_mul, sign_xor, cancel]
  exact mul_comm _ _

def level (n : ℕ) : ℝ := (n : ℝ) + 2

theorem level_pos (n : ℕ) : 0 < level n := by
  unfold level
  positivity

theorem level_ge (n : ℕ) : 2 ≤ level n := by
  exact le_add_of_nonneg_left (Nat.cast_nonneg n)

theorem level_injective : Function.Injective level := by
  intro a b same
  exact_mod_cast (add_right_cancel same : (a : ℝ) = (b : ℝ))

def terminalRay (n : ℕ) : Vec := ![1, level n, level n ^ 2]

theorem terminal_parallel_iff (a b : ℕ) (x y : Colour) :
    flip x (terminalRay a) ×₃ flip y (terminalRay b) = 0 ↔ a = b ∧ x = y := by
  constructor
  · intro parallel
    have nonzero : flip x (terminalRay a) ≠ 0 := by
      intro eq
      have at0 := congrFun eq (0 : Fin 3)
      norm_num [flip, terminalRay] at at0
    obtain ⟨r, eq⟩ := (cross_zero_iff_multiple nonzero).mp parallel
    have first := congrFun eq (0 : Fin 3)
    have r_one : r = 1 := by simpa [flip, terminalRay, Pi.smul_apply, smul_eq_mul] using first.symm
    have hm : flip y (terminalRay b) = flip x (terminalRay a) := by simpa [r_one] using eq
    have sec := congrFun hm (1 : Fin 3)
    have third := congrFun hm (2 : Fin 3)
    simp only [flip, terminalRay, cons_val_zero, cons_val_one, vec_at_two] at sec third
    have levels : level b = level a := by
      simpa [abs_mul, abs_of_pos (level_pos a), abs_of_pos (level_pos b)] using
        congrArg abs sec
    have same := (level_injective levels).symm
    subst b
    refine ⟨rfl, Prod.ext ?_ ?_⟩
    · exact (sign_injective ((mul_right_cancel₀ (level_pos a).ne') sec)).symm
    · exact (sign_injective ((mul_right_cancel₀ (pow_ne_zero _ (level_pos a).ne')) third)).symm
  · rintro ⟨rfl, rfl⟩
    exact cross_self _

/-- An edge colouring labels intersecting edges by different pairs of bits. -/
def ProperColouring {E : Type*} (endpoint : Slot E → ℕ) (colour : E → Colour) : Prop :=
  ∀ a b : Slot E, a.1 ≠ b.1 → endpoint a = endpoint b → colour a.1 ≠ colour b.1

theorem terminal_rayInjective_iff {E : Type*} (endpoint : Slot E → ℕ)
    (ends_distinct : ∀ e, endpoint (e, false) ≠ endpoint (e, true)) (colour : E → Colour) :
    RayInjective (fun a : Slot E => flip (colour a.1) (terminalRay (endpoint a))) ↔
      ProperColouring endpoint colour := by
  constructor
  · intro inj a b diff same equal
    refine inj a b (fun h => diff (congrArg Prod.fst h)) ?_
    exact (terminal_parallel_iff _ _ _ _).mpr ⟨same, equal⟩
  · intro proper a b diff parallel
    obtain ⟨same, equal⟩ := (terminal_parallel_iff _ _ _ _).mp parallel
    by_cases e : a.1 = b.1
    · have s : a.2 = b.2 := by
        rcases a with ⟨i, iSide⟩
        rcases b with ⟨j, jSide⟩
        dsimp only at e
        subst j
        cases iSide <;> cases jSide
        · rfl
        · exact (ends_distinct i same).elim
        · exact (ends_distinct i same.symm).elim
        · rfl
      exact diff (Prod.ext e s)
    · exact proper a b e same equal


inductive Role
  | bend | join | terminal
  deriving DecidableEq, Fintype

abbrev Vertex (E : Type*) := Bool ⊕ (Slot E × Role)

def anchor : Bool → Vec
  | false => axis0
  | true => axis1

/-- Each slot attaches a path of length three to the first shared axis. -/
def template (n : ℕ) (s : ℝ) : Role → Vec
  | .bend => ![0, 1, s]
  | .join => ![(s - level n) * level n, -s, 1]
  | .terminal => terminalRay n

def Role.link : Role → Role → Prop
  | .bend, .join | .join, .bend | .join, .terminal | .terminal, .join => True
  | _, _ => False

def gluedTree (E : Type*) : SimpleGraph (Vertex E) where
  Adj
    | .inl a, .inl b => a ≠ b
    | .inl a, .inr (_, r) => a = false ∧ r = .bend
    | .inr (_, r), .inl a => a = false ∧ r = .bend
    | .inr (a, r), .inr (b, s) => a = b ∧ r.link s
  symm := by
    rintro (a | ⟨a, r⟩) (b | ⟨b, s⟩) edge
    · exact Ne.symm edge
    · exact edge
    · exact edge
    · refine ⟨edge.1.symm, ?_⟩
      cases r <;> cases s <;> exact edge.2
  loopless := by
    rintro (a | ⟨a, r⟩) edge
    · exact edge rfl
    · cases r <;> exact edge.2

private theorem anchor_nonzero (a : Bool) : anchor a ≠ 0 := by
  cases a <;> intro eq
  · have h := congrFun eq (0 : Fin 3)
    norm_num [anchor, axis0] at h
  · have h := congrFun eq (1 : Fin 3)
    norm_num [anchor, axis1] at h

private theorem template_z_ne (n : ℕ) (s : ℝ) (large : level n + 1 ≤ s) (r : Role) :
    template n s r 2 ≠ 0 := by
  have spos : 0 < s := by linarith [level_pos n]
  cases r <;> simp [template, terminalRay, spos.ne', (level_pos n).ne']

private noncomputable def ratio (v : Vec) (i : Fin 3) : ℝ := |v i| / |v 2|

private theorem ratio_flip (c : Colour) (v : Vec) (i : Fin 3) : ratio (flip c v) i = ratio v i := by
  fin_cases i <;> simp [ratio, flip, abs_mul]

private theorem ratio_parallel {u v : Vec} (uz : u 2 ≠ 0) (vz : v 2 ≠ 0)
    (parallel : u ×₃ v = 0) (i : Fin 3) : ratio u i = ratio v i := by
  have unz : u ≠ 0 := fun eq => uz (by simp [eq])
  obtain ⟨c, eq⟩ := (cross_zero_iff_multiple unz).mp parallel
  have cnz : c ≠ 0 := fun zero => vz (by simp [eq, zero])
  rw [eq]
  simp only [ratio, Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_div_mul_left _ _ (abs_ne_zero.mpr cnz)).symm

private def Role.band (r : Role) (v : ℝ) : Prop :=
  match r with
  | .bend => v = 0
  | .join => 1 < v
  | .terminal => 0 < v ∧ v < 1

private theorem ratio_band (n : ℕ) (s : ℝ) (large : level n + 1 ≤ s) (r : Role) :
    r.band (ratio (template n s r) 0) := by
  have hdiff : 1 ≤ s - level n := by linarith
  have d : 2 ≤ (s - level n) * level n := by
    exact (level_ge n).trans (by
      simpa using mul_le_mul_of_nonneg_right hdiff (level_pos n).le)
  have t_sq : 1 < level n ^ 2 := by nlinarith [level_ge n]
  cases r
  · simp [Role.band, ratio, template]
  · simpa [Role.band, ratio, template, abs_of_nonneg (by linarith : 0 ≤ (s - level n) * level n)]
      using (show 1 < (s - level n) * level n by linarith)
  · simp only [Role.band, ratio, template, terminalRay, cons_val_zero, vec_at_two, abs_one]
    rw [abs_of_pos (by linarith : 0 < level n ^ 2)]
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr t_sq⟩

private theorem role_of_band {r r' : Role} {v : ℝ} (h : r.band v) (h' : r'.band v) : r = r' := by
  cases r <;> cases r' <;> simp [Role.band] at h h' <;> first | rfl | exfalso; linarith

private theorem private_parallel {n n' : ℕ} {s s' : ℝ} {c c' : Colour} {r r' : Role}
    (large : level n + 1 ≤ s) (large' : level n' + 1 ≤ s')
    (h : flip c (template n s r) ×₃ flip c' (template n' s' r') = 0) :
    r = r' ∧ (r = .terminal → n = n' ∧ c = c') ∧ (r ≠ .terminal → s = s') := by
  have ratio_eq (i : Fin 3) : ratio (template n s r) i = ratio (template n' s' r') i := by
    have z : flip c (template n s r) 2 ≠ 0 :=
      mul_ne_zero (sign_ne_zero _) (template_z_ne _ _ large _)
    have z' : flip c' (template n' s' r') 2 ≠ 0 :=
      mul_ne_zero (sign_ne_zero _) (template_z_ne _ _ large' _)
    simpa only [ratio_flip] using ratio_parallel z z' h i
  have roles : r = r' := role_of_band (ratio_band n s large r)
    ((ratio_eq 0).symm ▸ ratio_band n' s' large' r')
  subst r'
  refine ⟨rfl, ?_, ?_⟩
  · rintro rfl
    exact (terminal_parallel_iff _ _ _ _).mp h
  · intro different
    have sp : 0 < s := by linarith [level_pos n]
    have sp' : 0 < s' := by linarith [level_pos n']
    have eq := ratio_eq 1
    cases r
    · have divided : 1 / s = 1 / s' := by
        simpa [ratio, template, abs_of_pos sp, abs_of_pos sp'] using eq
      have times := (div_eq_div_iff sp.ne' sp'.ne').mp divided
      simpa using times.symm
    · simpa [ratio, template, abs_of_pos sp, abs_of_pos sp'] using eq
    · exact (different rfl).elim

def placement {E : Type*} (endpoint : Slot E → ℕ) (parameter : Slot E → ℝ)
    (colour : E → Colour) : Vertex E → Vec
  | .inl a => anchor a
  | .inr (slot, r) => flip (colour slot.1) (template (endpoint slot) (parameter slot) r)

private theorem axis_private_not_parallel (a : Bool) (n : ℕ) (s : ℝ) (r : Role)
    (large : level n + 1 ≤ s) (c : Colour) :
    anchor a ×₃ flip c (template n s r) ≠ 0 := by
  intro parallel
  obtain ⟨t, eq⟩ := (cross_zero_iff_multiple (anchor_nonzero a)).mp parallel
  have z := congrFun eq (2 : Fin 3)
  have az : anchor a 2 = 0 := by cases a <;> rfl
  rw [Pi.smul_apply, az, smul_zero] at z
  exact mul_ne_zero (sign_ne_zero _) (template_z_ne _ _ large _) z

theorem placement_iff_proper {E : Type*} (endpoint : Slot E → ℕ) (parameter : Slot E → ℝ)
    (ends_distinct : ∀ e, endpoint (e, false) ≠ endpoint (e, true))
    (large : ∀ a, level (endpoint a) + 1 ≤ parameter a)
    (distinct_parameters : Function.Injective parameter) (colour : E → Colour) :
    IsEmbedding (gluedTree E) (placement endpoint parameter colour) ↔
      ProperColouring endpoint colour := by
  constructor
  · intro h
    apply (terminal_rayInjective_iff endpoint ends_distinct colour).mp
    intro a b diff parallel
    exact h.distinct (.inr (a, .terminal)) (.inr (b, .terminal))
      (fun same => diff (congrArg Prod.fst (Sum.inr.inj same))) parallel
  · intro proper
    refine ⟨?_, ?_, ?_⟩
    · rintro (a | ⟨slot, r⟩)
      · exact anchor_nonzero a
      · intro zero
        have bad := congrFun zero (2 : Fin 3)
        exact mul_ne_zero (sign_ne_zero _) (template_z_ne _ _ (large slot) _) bad
    · rintro (a | ⟨slot, r⟩) (b | ⟨slot', r'⟩) diff
      · cases a <;> cases b
        · exact (diff rfl).elim
        · intro eq
          have h := congrFun eq (2 : Fin 3)
          norm_num [placement, anchor, axis0, axis1, cross_apply] at h
        · intro eq
          have h := congrFun eq (2 : Fin 3)
          norm_num [placement, anchor, axis0, axis1, cross_apply] at h
        · exact (diff rfl).elim
      · exact axis_private_not_parallel a _ _ _ (large slot') _
      · intro parallel
        apply axis_private_not_parallel b _ _ _ (large slot) (colour slot.1)
        change flip _ (template _ _ _) ×₃ anchor b = 0 at parallel
        rw [← cross_anticomm, parallel, neg_zero]
      · intro parallel
        obtain ⟨sameRole, terminalEq, otherEq⟩ :=
          private_parallel (large slot) (large slot') parallel
        subst r'
        have sameSlot : slot = slot' := by
          by_cases ht : r = .terminal
          · exact Classical.byContradiction (fun different =>
              (terminal_rayInjective_iff endpoint ends_distinct colour).mpr proper
                slot slot' different ((terminal_parallel_iff _ _ _ _).mpr (terminalEq ht)))
          · exact distinct_parameters (otherEq ht)
        exact diff (by rw [sameSlot])
    · rintro (a | ⟨slot, r⟩) (b | ⟨slot', r'⟩) edge
      · cases a <;> cases b
        · exact (edge rfl).elim
        · norm_num [placement, anchor, axis0, axis1, vec3_dotProduct]
        · norm_num [placement, anchor, axis0, axis1, vec3_dotProduct]
        · exact (edge rfl).elim
      · obtain ⟨rfl, rfl⟩ := edge
        simp [placement, anchor, axis0, flip, template, vec3_dotProduct]
      · obtain ⟨rfl, rfl⟩ := edge
        simp [placement, anchor, axis0, flip, template, vec3_dotProduct]
      · obtain ⟨rfl, related⟩ := edge
        change flip _ (template _ _ _) ⬝ᵥ flip _ (template _ _ _) = 0
        rw [flip_dot]
        cases r <;> cases r' <;>
          simp [Role.link, template, terminalRay, vec3_dotProduct] at related ⊢ <;> ring

def isometricPlacement {E : Type*} (endpoint : Slot E → ℕ) (parameter : Slot E → ℝ)
    (motion : E → BoundaryIsometry) : Vertex E → Vec
  | .inl a => anchor a
  | .inr (slot, r) => (motion slot.1).act (template (endpoint slot) (parameter slot) r)

private theorem cross_scaled (a b : ℝ) (x y : Vec) :
    (a • x) ×₃ (b • y) = (a * b) • (x ×₃ y) := by
  funext i
  fin_cases i <;> (simp [cross_apply, Pi.smul_apply, smul_eq_mul]; ring)

private theorem unscale_embedding {V : Type*} {G : SimpleGraph V} {w : V → Vec}
    (scale : V → ℝ) (nonzero : ∀ i, scale i ≠ 0)
    (h : IsEmbedding G (fun i => scale i • w i)) : IsEmbedding G w := by
  refine ⟨?_, ?_, ?_⟩
  · intro i zero
    exact h.nonzero i (by simp [zero])
  · intro i j diff parallel
    exact h.distinct i j diff (by rw [cross_scaled, parallel, smul_zero])
  · intro i j edge
    have eq := h.orthogonal i j edge
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at eq
    exact (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (nonzero j))).resolve_left
      (nonzero i)

/-- The tree templates can be assembled by boundary-fixing real
isometries exactly when the input edges have a proper four-edge colouring. -/
theorem isometric_assembly_iff {E : Type*} (endpoint : Slot E → ℕ) (parameter : Slot E → ℝ)
    (ends_distinct : ∀ e, endpoint (e, false) ≠ endpoint (e, true))
    (large : ∀ a, level (endpoint a) + 1 ≤ parameter a)
    (distinct_parameters : Function.Injective parameter) :
    (∃ motion, IsEmbedding (gluedTree E) (isometricPlacement endpoint parameter motion)) ↔
      ∃ colour, ProperColouring endpoint colour := by
  constructor
  · rintro ⟨motion, h⟩
    have frames := fun e => (motion e).projective_flip
    choose overall colour act using frames
    let scale : Vertex E → ℝ
      | .inl _ => 1
      | .inr (slot, _) => sign (overall slot.1)
    have hs (i : Vertex E) : scale i ≠ 0 := by
      rcases i with a | ⟨slot, r⟩
      · exact one_ne_zero
      · exact sign_ne_zero _
    have same : isometricPlacement endpoint parameter motion =
        fun i => scale i • placement endpoint parameter colour i := by
      funext i
      rcases i with a | ⟨slot, r⟩
      · exact (one_smul ℝ (anchor a)).symm
      · exact act slot.1 _
    rw [same] at h
    exact ⟨colour, (placement_iff_proper endpoint parameter ends_distinct large
      distinct_parameters colour).mp (unscale_embedding scale hs h)⟩
  · rintro ⟨colour, proper⟩
    exact ⟨fun e => BoundaryIsometry.ofColour (colour e),
      (placement_iff_proper endpoint parameter ends_distinct large distinct_parameters colour).mpr
        proper⟩

private def treeEdge {E : Type*} : Unit ⊕ (Slot E × Role) → (gluedTree E).edgeSet
  | .inl _ => ⟨s(.inl false, .inl true), by change false ≠ true; decide⟩
  | .inr (a, .bend) => ⟨s(.inl false, .inr (a, .bend)), ⟨rfl, rfl⟩⟩
  | .inr (a, .join) => ⟨s(.inr (a, .bend), .inr (a, .join)), ⟨rfl, trivial⟩⟩
  | .inr (a, .terminal) => ⟨s(.inr (a, .join), .inr (a, .terminal)), ⟨rfl, trivial⟩⟩

private theorem treeEdge_surjective (E : Type*) : Function.Surjective (@treeEdge E) := by
  rintro ⟨edge, mem⟩
  induction edge using Sym2.inductionOn with
  | _ u v =>
    change (gluedTree E).Adj u v at mem
    rcases u with a | ⟨a, r⟩ <;> rcases v with b | ⟨b, s⟩
    · cases a <;> cases b
      · exact (mem rfl).elim
      · exact ⟨.inl (), rfl⟩
      · exact ⟨.inl (), Subtype.ext Sym2.eq_swap⟩
      · exact (mem rfl).elim
    · obtain ⟨rfl, rfl⟩ := mem
      exact ⟨.inr (b, .bend), rfl⟩
    · obtain ⟨rfl, rfl⟩ := mem
      exact ⟨.inr (a, .bend), Subtype.ext Sym2.eq_swap⟩
    · obtain ⟨rfl, allowed⟩ := mem
      cases r <;> cases s <;> simp [Role.link] at allowed
      · exact ⟨.inr (a, .join), rfl⟩
      · exact ⟨.inr (a, .join), Subtype.ext Sym2.eq_swap⟩
      · exact ⟨.inr (a, .terminal), rfl⟩
      · exact ⟨.inr (a, .terminal), Subtype.ext Sym2.eq_swap⟩

theorem gluedTree_isTree (E : Type*) [Finite E] : (gluedTree E).IsTree := by
  have conn : (gluedTree E).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.inl false, ?_⟩
    rintro (a | ⟨slot, r⟩)
    · cases a
      · exact SimpleGraph.Reachable.refl _
      · exact (show (gluedTree E).Adj (.inl false) (.inl true) from
          by change false ≠ true; decide).reachable
    · have bend : (gluedTree E).Reachable (.inl false) (.inr (slot, .bend)) :=
        (show (gluedTree E).Adj (.inl false) (.inr (slot, .bend)) from ⟨rfl, rfl⟩).reachable
      have join : (gluedTree E).Reachable (.inl false) (.inr (slot, .join)) := bend.trans
        (show (gluedTree E).Adj (.inr (slot, .bend)) (.inr (slot, .join))
          from ⟨rfl, trivial⟩).reachable
      cases r
      · exact bend
      · exact join
      · exact join.trans
          (show (gluedTree E).Adj (.inr (slot, .join)) (.inr (slot, .terminal))
            from ⟨rfl, trivial⟩).reachable
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨conn, ?_⟩
  have upper := Nat.card_le_card_of_surjective _ (treeEdge_surjective E)
  have lower := conn.card_vert_le_card_edgeSet_add_one
  have bool_card : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  have unit_card : Nat.card Unit = 1 := by simp [Nat.card_eq_fintype_card]
  rw [Nat.card_sum, unit_card] at upper
  change Nat.card (Bool ⊕ (Slot E × Role)) ≤ _ at lower
  rw [Nat.card_sum, bool_card] at lower
  change _ = Nat.card (Bool ⊕ (Slot E × Role))
  rw [Nat.card_sum, bool_card]
  omega

end OrthogonalGluing
