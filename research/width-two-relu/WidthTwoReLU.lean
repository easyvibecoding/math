import Mathlib

namespace WidthTwoReLU

abbrev Point := ℝ × ℝ

def relu (x : ℝ) : ℝ := max 0 x

structure AffineLayer where
  a₁ : ℝ
  a₂ : ℝ
  b₁ : ℝ
  b₂ : ℝ
  c₁ : ℝ
  c₂ : ℝ

def AffineLayer.affine (A : AffineLayer) (p : Point) : Point :=
  (A.a₁ * p.1 + A.a₂ * p.2 + A.c₁, A.b₁ * p.1 + A.b₂ * p.2 + A.c₂)

def AffineLayer.eval (A : AffineLayer) (p : Point) : Point :=
  (relu (A.affine p).1, relu (A.affine p).2)

structure Carrier where
  base : Point
  direction : Point

def Carrier.at (C : Carrier) (t : ℝ) : Point :=
  (C.base.1 + t * C.direction.1, C.base.2 + t * C.direction.2)

def Carrier.affineImage (C : Carrier) (A : AffineLayer) : Carrier :=
  ⟨A.affine C.base,
   (A.a₁ * C.direction.1 + A.a₂ * C.direction.2,
    A.b₁ * C.direction.1 + A.b₂ * C.direction.2)⟩

private theorem Carrier.affineImage_at (C : Carrier) (A : AffineLayer) (t : ℝ) :
    (C.affineImage A).at t = A.affine (C.at t) := by
  ext <;> simp [Carrier.at, Carrier.affineImage, AffineLayer.affine] <;> ring

def horizontal : Carrier := ⟨(0, 0), (1, 0)⟩
def vertical : Carrier := ⟨(0, 0), (0, 1)⟩

def carriers (C : Carrier) : List AffineLayer → List Carrier
  | [] => [C]
  | A :: rest => (carriers C rest).map (·.affineImage A) ++ [horizontal, vertical]

def evaluate (C : Carrier) (t : ℝ) : List AffineLayer → Point
  | [] => C.at t
  | A :: rest => A.eval (evaluate C t rest)

theorem carrier_count (C : Carrier) (layers : List AffineLayer) :
    (carriers C layers).length = 1 + 2 * layers.length := by
  induction layers with
  | nil => rfl
  | cons A rest ih =>
    simp only [carriers, List.length_append, List.length_map, List.length_cons,
      List.length_nil, ih]
    omega

theorem evaluate_on_carrier (C : Carrier) (t : ℝ) (layers : List AffineLayer) :
    ∃ K ∈ carriers C layers, ∃ u, evaluate C t layers = K.at u := by
  induction layers with
  | nil => exact ⟨C, by simp [carriers], t, rfl⟩
  | cons A rest ih =>
    rcases ih with ⟨K, hK, u, eq⟩
    let q := A.affine (evaluate C t rest)
    by_cases hx : q.1 ≤ 0
    · refine ⟨vertical, by simp [carriers], relu q.2, ?_⟩
      change (relu q.1, relu q.2) = vertical.at (relu q.2)
      simp [relu, vertical, Carrier.at, max_eq_left hx]
    by_cases hy : q.2 ≤ 0
    · refine ⟨horizontal, by simp [carriers], relu q.1, ?_⟩
      change (relu q.1, relu q.2) = horizontal.at (relu q.1)
      simp [relu, horizontal, Carrier.at, max_eq_left hy]
    · refine ⟨K.affineImage A, ?_, u, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨K, hK, rfl⟩)
      · change (relu q.1, relu q.2) = (K.affineImage A).at u
        rw [Carrier.affineImage_at, ← eq]
        change (relu q.1, relu q.2) = q
        rw [relu, max_eq_right (le_of_not_ge hx), relu, max_eq_right (le_of_not_ge hy)]

theorem continuous_evaluate (C : Carrier) (layers : List AffineLayer) :
    Continuous (fun t : ℝ => evaluate C t layers) := by
  have h : ∀ A : AffineLayer, Continuous A.eval := by
    intro A
    unfold AffineLayer.eval AffineLayer.affine relu
    fun_prop
  induction layers with
  | nil => unfold evaluate Carrier.at; fun_prop
  | cons A rest ih => exact (h A).comp ih

theorem interval_image_preconnected (C : Carrier) (layers : List AffineLayer) :
    IsPreconnected ((fun t => evaluate C t layers) '' Set.Icc (0 : ℝ) 1) :=
  isPreconnected_Icc.image _ (continuous_evaluate C layers).continuousOn

theorem closed_piece_meets_another {X I : Type*} [TopologicalSpace X] [Fintype I]
    [Nontrivial I] (piece : I → Set X) (closed : ∀ i, IsClosed (piece i))
    (nonempty : ∀ i, (piece i).Nonempty) (connected : IsPreconnected (⋃ i, piece i))
    (i : I) : ∃ j, i ≠ j ∧ (piece i ∩ piece j).Nonempty := by
  classical
  let other : Set X := ⋃ j : {j : I // j ≠ i}, piece j
  have cover : (⋃ j, piece j) ⊆ piece i ∪ other := by
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    by_cases eq : j = i
    · exact Or.inl (eq ▸ hj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j, eq⟩, hj⟩)
  obtain ⟨x, hx⟩ := nonempty i
  obtain ⟨j, ne⟩ := exists_ne i
  obtain ⟨y, hy⟩ := nonempty j
  obtain ⟨z, _, hz, hother⟩ := isPreconnected_closed_iff.mp connected (piece i) other
    (closed i) (isClosed_iUnion_of_finite fun j => closed j) cover
    ⟨x, Set.mem_iUnion_of_mem i hx, hx⟩
    ⟨y, Set.mem_iUnion_of_mem j hy, Set.mem_iUnion_of_mem ⟨j, ne⟩ hy⟩
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hother
  exact ⟨k, Ne.symm k.property, ⟨z, hz, hk⟩⟩

/-- Ordered pairs of carriers bound the number of merged pieces. -/
theorem closed_piece_count {X I L : Type*} [TopologicalSpace X] [Fintype I]
    [Fintype L] [Nontrivial I] (piece : I → Set X) (line : L → Set X) (support : I → L)
    (closed : ∀ i, IsClosed (piece i)) (nonempty : ∀ i, (piece i).Nonempty)
    (connected : IsPreconnected (⋃ i, piece i))
    (contained : ∀ i, piece i ⊆ line (support i))
    (apart : ∀ i j, i ≠ j → support i = support j → Disjoint (piece i) (piece j))
    (meet : ∀ l m, l ≠ m → (line l ∩ line m).Subsingleton) :
    Fintype.card I ≤ Fintype.card L * Fintype.card L := by
  classical
  choose neighbor different touching using closed_piece_meets_another piece closed nonempty connected
  have separate (i : I) : support i ≠ support (neighbor i) := by
    intro eq
    obtain ⟨p, hp, hq⟩ := touching i
    exact Set.disjoint_left.mp (apart i _ (different i) eq) hp hq
  let f (i : I) : L × L := (support i, support (neighbor i))
  have injective : Function.Injective f := by
    intro i j eq
    have first : support i = support j := congrArg Prod.fst eq
    have second : support (neighbor i) = support (neighbor j) := congrArg Prod.snd eq
    by_contra ne
    obtain ⟨p, hp, hp'⟩ := touching i
    obtain ⟨q, hq, hq'⟩ := touching j
    have p_on : p ∈ line (support i) ∩ line (support (neighbor i)) :=
      ⟨contained i hp, contained _ hp'⟩
    have q_on : q ∈ line (support i) ∩ line (support (neighbor i)) :=
      ⟨first.symm ▸ contained j hq, second.symm ▸ contained _ hq'⟩
    have same := meet _ _ (separate i) p_on q_on
    exact Set.disjoint_left.mp (apart i j ne first) hp (same.symm ▸ hq)
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f injective

def AllActive (p : Point) : List AffineLayer → Prop
  | [] => True
  | A :: rest =>
      0 ≤ (A.affine p).1 ∧ 0 ≤ (A.affine p).2 ∧ AllActive (A.affine p) rest

theorem AllActive.affine_eval {p : Point} {layers : List AffineLayer}
    (h : AllActive p layers) :
    layers.foldl (fun q A => A.eval q) p = layers.foldl (fun q A => A.affine q) p := by
  induction layers generalizing p with
  | nil => rfl
  | cons A rest ih =>
    obtain ⟨h₁, h₂, hr⟩ := h
    have heq : A.eval p = A.affine p := by
      simp [AffineLayer.eval, relu, max_eq_right h₁, max_eq_right h₂]
    simpa only [List.foldl_cons, heq] using ih hr

/-- The first layer with a strictly negative raw coordinate is preceded
by an affine branch. Earlier zero coordinates can be left active. -/
theorem all_active_or_first_exit (p : Point) (layers : List AffineLayer) :
    AllActive p layers ∨
      ∃ pre A post, layers = pre ++ A :: post ∧ AllActive p pre ∧
        (let q := A.affine (pre.foldl (fun y B => B.affine y) p)
         q.1 < 0 ∨ q.2 < 0) := by
  induction layers generalizing p with
  | nil => exact Or.inl trivial
  | cons A rest ih =>
    by_cases h : 0 ≤ (A.affine p).1 ∧ 0 ≤ (A.affine p).2
    · rcases ih (A.affine p) with hr | ⟨pre, B, post, eq, hp, hexit⟩
      · exact Or.inl ⟨h.1, h.2, hr⟩
      · exact Or.inr ⟨A :: pre, B, post, congrArg (List.cons A) eq, ⟨h.1, h.2, hp⟩, hexit⟩
    · push_neg at h
      have hexit : (A.affine p).1 < 0 ∨ (A.affine p).2 < 0 := by
        by_cases h₁ : 0 ≤ (A.affine p).1
        · exact Or.inr (h h₁)
        · exact Or.inl (lt_of_not_ge h₁)
      exact Or.inr ⟨[], A, rest, rfl, trivial, hexit⟩

theorem run_through_first_exit (p : Point) (pre post : List AffineLayer)
    (A : AffineLayer) (h : AllActive p pre) :
    (pre ++ A :: post).foldl (fun q B => B.eval q) p =
      post.foldl (fun q B => B.eval q) (A.eval (pre.foldl (fun q B => B.affine q) p)) := by
  rw [List.foldl_append, h.affine_eval]
  rfl

theorem affineLayer_eval_on_axis {p : Point} {A : AffineLayer}
    (h : (A.affine p).1 ≤ 0 ∨ (A.affine p).2 ≤ 0) :
    (A.eval p).1 = 0 ∨ (A.eval p).2 = 0 := by
  rcases h with h | h
  · exact Or.inl (by simp [AffineLayer.eval, relu, max_eq_left h])
  · exact Or.inr (by simp [AffineLayer.eval, relu, max_eq_left h])

def clip (x : ℝ) : ℝ := min 1 (relu x)

private theorem relu_sub_relu (x : ℝ) : relu x - relu (x - 1) = clip x := by
  rcases le_total x 0 with h | h
  · have h' : x - 1 ≤ 0 := by linarith
    simp [relu, clip, max_eq_left h, max_eq_left h']
  rcases le_total x 1 with h' | h'
  · have h'' : x - 1 ≤ 0 := by linarith
    simp [relu, clip, max_eq_right h, max_eq_left h'', min_eq_right h']
  · have h'' : 0 ≤ x - 1 := by linarith
    simp [relu, clip, max_eq_right h, max_eq_right h'', min_eq_left h']

noncomputable def digitStep (g x : ℝ) : ℝ :=
  clip (max (4*x - 3 + g) (min (4*x - 1) (1 + 4*(g-1)*(x-1/2))))

def digitLayers (g : ℝ) (p : Point) : Point :=
  let q : Point := (relu p.1, relu ((8-4*g)*p.1 + 2*g - 4))
  let r : Point := (relu q.1, relu (2 - g - q.2))
  let z : Point := (relu (4*r.1 + r.2 + g - 3), relu (4*r.1 + r.2 + g - 4))
  (relu (z.1 - z.2), 0)

private theorem sub_relu_min (u v : ℝ) : u - relu (u - v) = min u v := by
  rcases le_total u v with h | h
  · rw [relu, max_eq_left (by linarith), min_eq_left h]
    ring
  · rw [relu, max_eq_right (by linarith), min_eq_right h]
    ring

private theorem add_relu_max (u v : ℝ) : u + relu (v - u) = max u v := by
  rcases le_total u v with h | h
  · rw [relu, max_eq_right (by linarith), max_eq_right h]
    ring
  · rw [relu, max_eq_left (by linarith), max_eq_left h]
    ring

theorem digitLayers_eq (g z w : ℝ) (nonneg : 0 ≤ z) :
    digitLayers g (z, w) = (digitStep g z, 0) := by
  let u := 4*z - 1
  let v := 1 + 4*(g-1)*(z-1/2)
  let a := 4*z - 3 + g
  have first : (8-4*g)*z + 2*g - 4 = u-v := by dsimp [u,v]; ring
  have second : 2-g-relu (u-v) = (u-relu (u-v))-a := by dsimp [u,a]; ring
  have carry : relu z = z := max_eq_right nonneg
  let m := min u v
  have third (r : ℝ) : 4*z + r + g - 3 = a + r := by dsimp [a]; ring
  have fourth (r : ℝ) : 4*z + r + g - 4 = a + r - 1 := by dsimp [a]; ring
  unfold digitLayers digitStep
  dsimp only [Prod.fst, Prod.snd]
  rw [carry, carry, first, second, sub_relu_min, third, fourth, add_relu_max, relu_sub_relu]
  change (relu (clip (max a m)), 0) = (clip (max a m), 0)
  rw [show relu (clip (max a m)) = clip (max a m)
      from max_eq_right (le_min (by norm_num) (le_max_left _ _))]

theorem left_branch {g z : ℝ} (hg : g ≤ 1) (lo : 1/4 ≤ z) (hi : z ≤ 1/2) :
    digitStep g z = 4*z-1 := by
  unfold digitStep clip relu
  have h : 0 ≤ (g-1)*(z-1/2) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have first : 4*z-1 ≤ 1 + 4*(g-1)*(z-1/2) := by nlinarith
  have second : 4*z-3+g ≤ 4*z-1 := by linarith
  have third : 0 ≤ 4*z-1 := by linarith
  have fourth : 4*z-1 ≤ 1 := by linarith
  rw [min_eq_left first, max_eq_right second, max_eq_right third, min_eq_right fourth]

theorem right_branch {g z : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (lo : 3/4 ≤ z)
    (hi : 4*z-3+g ≤ 1) : digitStep g z = 4*z-3+g := by
  unfold digitStep clip relu
  have h : (g-1)*(z-3/4) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [max_eq_left (le_trans (min_le_right _ _) (by nlinarith)),
      max_eq_right (by linarith), min_eq_right hi]

noncomputable def digits : List (Bool × ℝ) → ℝ
  | [] => 0
  | (choose, _) :: tail => ((if choose then 3 else 1) + digits tail) / 4

def weightSum : List (Bool × ℝ) → ℝ
  | [] => 0
  | (_, a) :: tail => a + weightSum tail

def chosenSum : List (Bool × ℝ) → ℝ
  | [] => 0
  | (choose, a) :: tail => (if choose then a else 0) + chosenSum tail

def digitScale (n : ℕ) : ℝ := 4 ^ n

private theorem digitScale_pos (n : ℕ) : 0 < digitScale n := by unfold digitScale; positivity

private theorem digitScale_succ (n : ℕ) : digitScale (n+1) = 4 * digitScale n := by
  simp [digitScale, pow_succ, mul_comm]

private theorem digits_bounds (ds : List (Bool × ℝ)) :
    0 ≤ digits ds ∧ digits ds ≤ 1 - 1 / digitScale ds.length := by
  induction ds with
  | nil => simp [digits, digitScale]
  | cons d tail ih =>
    have scale := digitScale_pos tail.length
    have denom (v : ℝ) : v / (4 * digitScale tail.length) =
        (v / digitScale tail.length) / 4 := by ring
    rcases d with ⟨choose, a⟩
    cases choose <;> simp only [List.length_cons, digitScale_succ, denom, digits, Bool.false_eq_true,
      Bool.true_eq, if_false, if_true] <;> constructor <;> linarith [ih.1, ih.2]

private theorem weightSum_nonneg (ds : List (Bool × ℝ)) (h : ∀ d ∈ ds, 0 ≤ d.2) :
    0 ≤ weightSum ds := by
  induction ds with
  | nil => simp [weightSum]
  | cons head tail ih =>
    rcases head with ⟨choose, a⟩
    exact add_nonneg (h (choose, a) (by simp)) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

noncomputable def runDigits : List ℝ → ℝ → ℝ
  | [], z => z
  | a :: as, z => runDigits as (digitLayers (a / digitScale as.length) (z, 0)).1

/-- The selection digits appear only in the specification, never in the network. -/
theorem runDigits_correct (ds : List (Bool × ℝ)) (charge : ℝ)
    (hw : ∀ d ∈ ds, 0 ≤ d.2) (hc : 0 ≤ charge) (budget : charge + weightSum ds ≤ 1) :
    runDigits (ds.map Prod.snd) (digits ds + charge / digitScale ds.length) =
      charge + chosenSum ds := by
  induction ds generalizing charge with
  | nil => simp [runDigits, digits, digitScale, chosenSum]
  | cons head tail ih =>
    rcases head with ⟨choose, a⟩
    let q := digitScale tail.length
    let v := digits tail + charge/q
    let w := digits tail + (charge+a)/q
    let g := a/q
    have qpos : 0 < q := digitScale_pos _
    have qone : 1 ≤ q := by
      change 1 ≤ (4 : ℝ)^tail.length
      exact one_le_pow₀ (by norm_num)
    have ha : 0 ≤ a := hw (choose, a) (by simp)
    have ht : ∀ d ∈ tail, 0 ≤ d.2 := fun d hd => hw d (List.mem_cons_of_mem _ hd)
    have hsum := weightSum_nonneg tail ht
    have charge_le : charge + a ≤ 1 := by
      have hb : charge + (a + weightSum tail) ≤ 1 := budget
      linarith
    have bv0 : 0 ≤ v := add_nonneg (digits_bounds tail).1 (div_nonneg hc qpos.le)
    have digits_le : digits tail ≤ 1 - 1 / q := (digits_bounds tail).2
    have bv1 : v ≤ 1 := by
      change digits tail + charge / q ≤ 1
      have h := (div_le_div_iff_of_pos_right qpos).mpr (show charge ≤ 1 by linarith)
      linarith only [digits_le, h]
    have bw1 : w ≤ 1 := by
      change digits tail + (charge + a) / q ≤ 1
      have h := (div_le_div_iff_of_pos_right qpos).mpr charge_le
      linarith only [digits_le, h]
    have hg0 : 0 ≤ g := div_nonneg ha qpos.le
    have hg1 : g ≤ 1 := (div_le_one qpos).mpr (by linarith)
    have vw : v + g = w := by dsimp [v,g,w]; rw [add_div]; ring
    have scale (c : ℝ) : c / digitScale (tail.length+1) = (c/q)/4 := by
      rw [digitScale_succ]
      change c / (4 * q) = c / q / 4
      ring
    cases choose
    · change runDigits (tail.map Prod.snd)
        (digitLayers (a / digitScale (tail.map Prod.snd).length)
          ((1 + digits tail)/4 + charge / digitScale (tail.length+1), 0)).1 =
        charge + (0 + chosenSum tail)
      rw [List.length_map, scale]
      have input : (1 + digits tail)/4 + charge/q/4 = (1+v)/4 := by dsimp [v]; ring
      have lower : (1 : ℝ)/4 ≤ (1+v)/4 :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right bv0) (by norm_num)
      have upper : (1+v)/4 ≤ 1/2 := calc
        _ ≤ (1+1)/4 := div_le_div_of_nonneg_right (add_le_add_left bv1 1) (by norm_num)
        _ = _ := by norm_num
      have nonneg : 0 ≤ (1+v)/4 := (by norm_num : (0 : ℝ) ≤ 1/4).trans lower
      rw [input, digitLayers_eq _ _ _ nonneg, left_branch hg1 lower upper]
      simp only [Prod.fst, zero_add]
      rw [show 4 * ((1+v)/4) - 1 = v by ring]
      exact ih charge ht hc (by
        have hb : charge + (a + weightSum tail) ≤ 1 := budget
        linarith)
    · change runDigits (tail.map Prod.snd)
        (digitLayers (a / digitScale (tail.map Prod.snd).length)
          ((3 + digits tail)/4 + charge / digitScale (tail.length+1), 0)).1 =
        charge + (a + chosenSum tail)
      rw [List.length_map, scale]
      have input : (3 + digits tail)/4 + charge/q/4 = (3+v)/4 := by dsimp [v]; ring
      have branch : 4 * ((3+v)/4) - 3 + g = w := by
        rw [show 4 * ((3+v)/4) - 3 = v by ring, vw]
      have lower : (3 : ℝ)/4 ≤ (3+v)/4 :=
        div_le_div_of_nonneg_right (le_add_of_nonneg_right bv0) (by norm_num)
      have nonneg : 0 ≤ (3+v)/4 := (by norm_num : (0 : ℝ) ≤ 3/4).trans lower
      rw [input, digitLayers_eq _ _ _ nonneg, right_branch hg0 hg1 lower
        (by rw [branch]; exact bw1), Prod.fst, branch]
      rw [ih (charge+a) ht (by linarith) (by
        have hb : charge + (a + weightSum tail) ≤ 1 := budget
        linarith)]
      ring

theorem digit_zero_iff (ds : List (Bool × ℝ)) (target : ℝ)
    (nonneg : ∀ d ∈ ds, 0 ≤ d.2) (budget : weightSum ds ≤ 1) :
    runDigits (ds.map Prod.snd) (digits ds) - target = 0 ↔ chosenSum ds = target := by
  have spec := runDigits_correct ds 0 nonneg le_rfl (by simpa using budget)
  simp only [zero_div, add_zero, zero_add] at spec
  rw [spec, sub_eq_zero]

#print axioms WidthTwoReLU.evaluate_on_carrier
#print axioms WidthTwoReLU.closed_piece_count
#print axioms WidthTwoReLU.runDigits_correct
#print axioms WidthTwoReLU.digit_zero_iff

end WidthTwoReLU
