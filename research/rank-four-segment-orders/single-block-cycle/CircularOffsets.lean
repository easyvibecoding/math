import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

namespace RankFourCircularOffsets

open Real

theorem twoEndpointParameters
    (a b c s : ℝ) (hs : 0 < s) (hab : b < c*a) (hba : c*b < a) :
    (b-c*a)/s < 0 ∧ (a-c*b)/(-s) < 0 := by
  exact ⟨div_neg_of_neg_of_pos (sub_neg.mpr hab) hs,
    div_neg_of_pos_of_neg (sub_pos.mpr hba) (neg_lt_zero.mpr hs)⟩

theorem cosineShift (y t : ℝ) :
    cos y-cos (y+2*t) = 2*sin (y+t)*sin t := by
  have left : (y+t)-t = y := by ring
  have right : (y+t)+t = y+2*t := by ring
  calc
    cos y-cos (y+2*t) = cos ((y+t)-t)-cos ((y+t)+t) := by rw [left,right]
    _ = 2*sin (y+t)*sin t := by simp only [Real.cos_sub,Real.cos_add]; ring

theorem longPositiveChordOrder {x y t : ℝ}
    (ht : 0 < t) (hx : 4*t ≤ x) (hy : t ≤ y) (hxy : x+y ≤ π/2) :
    cos (x+y) < cos (y+2*t)*cos x := by
  have xpos : 0 < x := by linarith
  have ypos : 0 < y := by linarith
  have xsmall : x < π/2 := by linarith
  have ysmall : y < π/2 := by linarith
  have tsmall : t < π/2 := by linarith
  have sy : 0 < sin y := sin_pos_of_pos_of_lt_pi ypos (by linarith [pi_pos])
  have st : 0 < sin t := sin_pos_of_pos_of_lt_pi ht (by linarith [pi_pos])
  have cx : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],xsmall⟩
  have sim : sin t ≤ sin y := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos]) ysmall.le hy
  have sumbound : sin (y+t) ≤ 2*sin y := by
    rw [Real.sin_add]
    have l := mul_le_mul_of_nonneg_left (cos_le_one t) sy.le
    have r := mul_le_mul_of_nonneg_right (cos_le_one y) st.le
    linarith
  have tr : 4*sin t < tan x := by
    linarith [Real.sin_lt ht, Real.lt_tan xpos xsmall]
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ cx] at tr
  have differ : cos y-cos (y+2*t) ≤ 4*sin y*sin t := by
    rw [cosineShift]
    nlinarith [mul_le_mul_of_nonneg_right sumbound st.le]
  have a := mul_le_mul_of_nonneg_right differ cx.le
  have b := mul_lt_mul_of_pos_right tr sy
  rw [Real.cos_add]
  nlinarith [a,b]

end RankFourCircularOffsets

namespace RankFourBlockReturn

/-- At a pivot on the common middle support, the two returns can be made
    to intersect strictly beyond the pivot, away from the remote returns. -/
theorem returnOutsideBoth (a α b β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hne : a / α ≠ b / β) :
    ∀ ε : ℝ, 0 < ε →
      ∃ s x y : ℝ, 0 < |s| ∧ |s| < ε ∧ y < 0 ∧ y < α ∧ y < β ∧
        x = (a / α) * y ∧ x = s + ((b - s) / β) * y := by
  intro ε hε
  let d := a / α - b / β
  have hd : d ≠ 0 := sub_ne_zero.mpr hne
  let u := min (ε / 2) (|d| * β / 2)
  have hu : 0 < u := lt_min (by positivity) (by positivity)
  have hε' : u < ε := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have huβ : u ≤ |d| * β / 2 := min_le_right ..
  by_cases h : 0 < d
  · let s := -u
    have hs : |s| = u := by simp [s, abs_of_pos hu]
    have hden : 0 < d + s / β := by
      have H := (div_le_iff₀ hβ).2 (show u ≤ (d/2)*β by
        rw [abs_of_pos h] at huβ; nlinarith)
      dsimp [s]
      rw [neg_div]
      calc
        0 < d/2 := half_pos h
        _ = d + -(d/2) := by ring
        _ ≤ d + -(u/β) := add_le_add_left (neg_le_neg H) d
    let y := s / (d + s / β)
    have eq : (d + s / β) * y = s := by
      dsimp [y]
      exact mul_div_cancel₀ _ (ne_of_gt hden)
    have hy : y < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hu) hden
    refine ⟨s, (a/α)*y, y, by rwa [hs], by rwa [hs], hy, hy.trans hα,
      hy.trans hβ, rfl, ?_⟩
    have k : d+s/β = a/α-(b-s)/β := by dsimp [d]; rw [sub_div]; ring
    rw [k] at eq
    nlinarith only [eq]
  · have hd' : d < 0 := lt_of_le_of_ne (le_of_not_gt h) hd
    let s := u
    have hs : |s| = u := abs_of_pos hu
    have hden : d + s/β < 0 := by
      have H := (div_le_iff₀ hβ).2 (show u ≤ ((-d)/2)*β by
        rw [abs_of_neg hd'] at huβ; nlinarith)
      dsimp [s]
      calc
        d + u/β ≤ d + -d/2 := add_le_add_left H d
        _ = d/2 := by ring
        _ < 0 := div_neg_of_neg_of_pos hd' (by norm_num)
    let y := s / (d+s/β)
    have eq : (d+s/β) * y = s := by
      dsimp [y]
      exact mul_div_cancel₀ _ (ne_of_lt hden)
    have hy : y < 0 := div_neg_of_pos_of_neg hu hden
    refine ⟨s, (a/α)*y, y, by rwa [hs], by rwa [hs], hy, hy.trans hα,
      hy.trans hβ, rfl, ?_⟩
    have k : d+s/β = a/α-(b-s)/β := by dsimp [d]; rw [sub_div]; ring
    rw [k] at eq
    nlinarith only [eq]

def Separated (a x b c : ℝ) : Prop :=
    (a < b ∧ a < c ∧ x < b ∧ x < c) ∨
    (b < a ∧ c < a ∧ b < x ∧ c < x)

theorem exteriorTriangleCoordinates
    (lo mid hi : ℝ) (hlo : 0 < lo) (hlm : lo < mid) (hmh : mid < hi) :
    0 < hi/(hi-mid) ∧ -lo/(mid-lo) < 0 := by
  constructor
  · exact div_pos (by linarith) (sub_pos.mpr hmh)
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hlo) (sub_pos.mpr hlm)

theorem incompatibleTriangleReturns
    (l₁ h₁ l₂ h₂ x : ℝ) (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (hh₂ : h₂ < 0) :
    ¬ (Separated l₁ x 0 h₁ ∧ Separated h₂ x l₂ 0) := by
  intro ⟨a, b⟩
  rcases a with ⟨ha, _, _, _⟩ | ⟨_, _, _, hx⟩
  · linarith
  · rcases b with ⟨_, _, _, hx'⟩ | ⟨_, hb, _, _⟩ <;> linarith

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem intervalPoleChoice (a b q : ℝ) (h : q < a ∨ b < q) (same : Bool) :
    ∃ s d : ℝ, (d = 1 ∨ d = -1) ∧
      (∀ z : ℝ, a ≤ z → z ≤ b → 0 < d * (z - s)) ∧
      (if same then 0 < d * (q - s) else d * (q - s) < 0) := by
  cases same
  · rcases h with ha | hb
    · refine ⟨(q + a)/2, 1, Or.inl rfl, ?_, ?_⟩
      · intro z hz _
        simp only [one_mul]
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
        linarith
    · refine ⟨(q + b)/2, -1, Or.inr rfl, ?_, ?_⟩
      · intro z _ hz
        simp only [neg_mul, one_mul]
        linarith
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
        linarith
  · refine ⟨min a q - 1, 1, Or.inl rfl, ?_, ?_⟩
    · intro z hz _
      simp only [one_mul]
      linarith [min_le_left a q]
    · simp only [↓reduceIte, one_mul]
      linarith [min_le_right a q]

theorem jointPoleChoices {ι : Type*} (a b q : ι → ℝ)
    (h : ∀ i, q i < a i ∨ b i < q i) (same : ι → Bool) :
    ∃ s d : ι → ℝ, ∀ i, (d i = 1 ∨ d i = -1) ∧
      (∀ z : ℝ, a i ≤ z → z ≤ b i → 0 < d i * (z - s i)) ∧
      (if same i then 0 < d i * (q i - s i) else d i * (q i - s i) < 0) := by
  choose s d spec using fun i => intervalPoleChoice (a i) (b i) (q i) (h i) (same i)
  exact ⟨s, d, spec⟩

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem disjointContactIntervals (center₁ center₂ radius₁ radius₂ x y : ℝ)
    (h : center₁+radius₁ < center₂-radius₂)
    (hx : |x-center₁| < radius₁) (hy : |y-center₂| < radius₂) : x < y := by
  have a := (abs_lt.mp hx).2
  have b := (abs_lt.mp hy).1
  linarith

/-- The two differences with the alias forms vanish only at their
    own prescribed endpoints, at the level of restrictions to the guide. -/
theorem aliasInterpolation (x₀ x₁ a b : ℝ)
    (h : x₀ ≠ x₁) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ m t : ℝ, m*x₀+t-a = 0 ∧ m*x₁+t+b = 0 ∧
      m*x₁+t-b ≠ 0 ∧ m*x₀+t+a ≠ 0 := by
  let m := (-b-a)/(x₁-x₀)
  have hx : x₁-x₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have eq : m*(x₁-x₀) = -b-a := div_mul_cancel₀ _ hx
  use m, a-m*x₀
  constructor
  · ring
  constructor
  · nlinarith only [eq]
  constructor
  · intro he
    apply hb
    nlinarith only [eq,he]
  · intro he
    apply ha
    linarith

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem twoCenterOffsets (x y a b : ℝ) (h : x ≠ y) :
    ∃ m c : ℝ, m*x+c = a ∧ m*y+c = b := by
  let m := (b-a)/(y-x)
  have eq : m*(y-x) = b-a := div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm h))
  refine ⟨m,a-m*x,by ring,?_⟩
  nlinarith only [eq]

theorem threeDirectionsScales (a b A B : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ s*a = A ∧ t*b = B := by
  exact ⟨A/a,B/b,div_ne_zero hA ha,div_ne_zero hB hb,
    div_mul_cancel₀ _ ha,div_mul_cancel₀ _ hb⟩

theorem fiveDirectionsSubstitution (x y : ℝ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hx' : x ≠ 1) :
    let r := 1-1/y
    let s := 1/x
    1-y/x = (1-r-s)/(1-r) ∧
    (y-1)/(x-1) = r*s/((1-r)*(1-s)) ∧
    (x-y)/(y*(x-1)) = (1-r-s)/(1-s) := by
  dsimp only
  have u : 1-1/x ≠ 0 := by
    intro h
    apply hx'
    have eq : 1/x = 1 := by linarith only [h]
    simpa only [eq, one_mul] using (div_mul_cancel₀ (1 : ℝ) hx)
  have v : 1-(1-1/y) = 1/y := by ring
  rw [v]
  have hu : x-1 ≠ 0 := sub_ne_zero.mpr hx'
  constructor
  · field_simp [hx,hy]
    ring
  constructor
  · field_simp [hx,hy,hu,u]
  · field_simp [hx,hy,hu,u]; ring

theorem openDirectionObstruction (r : ℝ)
    (h : 2/5 < r) (h' : r < 3/5) : (1-r)^2 < r := by
  have g : 0 ≤ (3/5-(1-r))*(3/5+(1-r)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem fourDirectionViewpoint (r y : ℝ)
    (hr : r ≠ 0) (hr' : r ≠ 1) (hy : y ≠ 0) (hy' : y ≠ 1)
    (hden : 1-r*y ≠ 0) :
    ∃ x : ℝ, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ y ∧ (y-x)/(y*(1-x)) = r := by
  let x := y*(1-r)/(1-r*y)
  have hx : x ≠ 0 :=
    div_ne_zero (mul_ne_zero hy (sub_ne_zero.mpr (Ne.symm hr'))) hden
  have eq : x*(1-r*y) = y*(1-r) := div_mul_cancel₀ _ hden
  have h1 : x-1 = (y-1)/(1-r*y) := by
    apply (eq_div_iff hden).2
    nlinarith only [eq]
  have h2 : x-y = (r*y*(y-1))/(1-r*y) := by
    apply (eq_div_iff hden).2
    nlinarith only [eq]
  have hx' : x ≠ 1 := sub_ne_zero.mp (h1 ▸ by
    exact div_ne_zero (sub_ne_zero.mpr hy') hden)
  have hxy : x ≠ y := sub_ne_zero.mp (h2 ▸ by
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hr hy) (sub_ne_zero.mpr hy')) hden)
  refine ⟨x,hx,hx',hxy,?_⟩
  apply (div_eq_iff (mul_ne_zero hy (sub_ne_zero.mpr (Ne.symm hx')))).2
  nlinarith only [eq]

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem secondViewpointOnLine (r u v w : ℝ) (hr : r ≠ 0)
    (hr' : r ≠ 1) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ x y z : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧
      u*x+v*y+w*z=0 ∧ -z/y*(w/v)=r := by
  refine ⟨(r-1)*v*w, u*w, -r*u*v, ?_, mul_ne_zero hu hw, ?_, by ring, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hr') hv) hw
  · exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr) hu) hv
  · field_simp [hu,hv,hw]; ring

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem guideCrossRatio (a b c d : ℝ) (hb : b ≠ 0) (hc : c ≠ 0) :
    1-(a*d-b*c)/(-b*c) = a*d/(b*c) := by
  field_simp [hb,hc]
  ring

theorem threeGuideCancellation (p q r : ℝ)
    (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    (q/p)*(r/q)*(p/r) = 1 := by
  field_simp [hp,hq,hr]
  ring

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem threeRayIntervalsIncompatible (x y a b c : ℝ)
    (ha : -1/10 < a ∧ a < 1/10) (hb : -11/10 < b ∧ b < -9/10)
    (hc : 9/10 < c) (h₁ : y = a*x) (h₂ : y = 1+b*x) :
    y ≠ c*(x-3) := by
  have hm : 4/5 < a-b := by linarith [ha.1,hb.2]
  have eq : (a-b)*x=1 := by nlinarith only [h₁,h₂]
  have hx : 0 < x := pos_of_mul_pos_right (by rw [eq]; norm_num) (by linarith : 0 ≤ a-b)
  have xmax : x < 5/4 := by
    have h := mul_lt_mul_of_pos_right hm hx
    linarith only [h,eq]
  have yh : -1/8 < y := by
    have h := mul_lt_mul_of_pos_right ha.1 hx
    nlinarith only [h,xmax,h₁]
  have hneg : x-3 < 0 := by linarith
  have upper : c*(x-3) < -63/40 := by
    have h := mul_lt_mul_of_neg_right hc hneg
    linarith only [h,xmax]
  intro he
  linarith only [he,yh,upper]

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem twoCompanionsOutside (a b c d : ℝ)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hdc : d < c) :
    -a/(b-a) < 0 ∧ 1 < -c/(d-c) := by
  constructor
  · exact div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (sub_pos.mpr hab)
  · apply (lt_div_iff_of_neg (sub_neg.mpr hdc)).2
    linarith

end RankFourBlockReturn

namespace RankFourBlockReturn

theorem switchParameterDifference (a b c d : ℝ) (h₁ : b - a ≠ 0) (h₂ : d - c ≠ 0) :
    (-c/(d-c) - (-a/(b-a))) * ((b-a)*(d-c)) = a*d-b*c := by
  field_simp
  ring

theorem normalizedSwitchOrder (a b c d : ℝ) (ha : a < 0) (hb : 0 < b)
    (hc : c < 0) (hd : 0 < d) :
    -a/(b-a) < -c/(d-c) ↔ (-a)*d < b*(-c) := by
  have hab : 0 < b-a := sub_pos.mpr (lt_trans ha hb)
  have hcd : 0 < d-c := sub_pos.mpr (lt_trans hc hd)
  have hdenom : 0 < (b-a)*(d-c) := mul_pos hab hcd
  have hdiff := switchParameterDifference a b c d hab.ne' hcd.ne'
  constructor
  · intro h
    have hmul := mul_pos (sub_pos.mpr h) hdenom
    linarith only [hmul, hdiff]
  · intro h
    have hmul : 0 < (-c/(d-c) - (-a/(b-a))) * ((b-a)*(d-c)) := by
      linarith only [h, hdiff]
    exact sub_pos.mp (pos_of_mul_pos_left hmul hdenom.le)

end RankFourBlockReturn
