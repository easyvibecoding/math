import Mathlib.Tactic

namespace RankFourQuarticSections

abbrev Triple := ℝ × ℝ × ℝ

def dot (u v : Triple) : ℝ :=
  u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

def cross (u v : Triple) : Triple :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)

def smul (a : ℝ) (u : Triple) : Triple :=
  (a*u.1, a*u.2.1, a*u.2.2)

def add (u v : Triple) : Triple :=
  (u.1+v.1, u.2.1+v.2.1, u.2.2+v.2.2)

theorem sectionRay (u v r : Triple) :
    cross (cross u v) r = add (smul (dot u r) v) (smul (-dot v r) u) := by
  ext <;> simp [cross,add,smul,dot] <;> ring

theorem sectionIsInPencil (u v r : Triple) : dot (cross (cross u v) r) r = 0 := by
  simp [cross,dot]
  ring

theorem sectionOrientation (e f r : Triple) :
    cross (cross e r) (cross f r) = smul (dot (cross e f) r) r := by
  ext <;> simp [cross,smul,dot] <;> ring

theorem sharedReceiverComparison (p q l r : Triple) (k : ℝ)
    (intersection : cross p q = smul k r) :
    dot p (cross q l) = k*dot l r := by
  calc
    dot p (cross q l) = dot l (cross p q) := by simp [cross,dot]; ring
    _ = k*dot l r := by rw [intersection]; simp [smul,dot]; ring

theorem beyondWindowIsImpossible (d e : ℝ)
    (opposite : d*e < 0) (above : -1 < d) :
    -1 < d*(e+2)/(e-2*d) := by
  have hsign : e*(e-2*d)>0 := by
    nlinarith [sq_nonneg e]
  have nonzero : e-2*d ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at hsign
    exact (lt_irrefl _ hsign)
  have identity : d*(e+2)/(e-2*d)+1 = e*(d+1)/(e-2*d) := by
    field_simp
    ring
  have positive : 0 < e*(d+1)/(e-2*d) := by
    have ratio : 0 < e/(e-2*d) := div_pos_iff.mpr (mul_pos_iff.mp hsign)
    have shifted : 0 < d+1 := by linarith
    calc
      0 < (e/(e-2*d))*(d+1) := mul_pos ratio shifted
      _ = e*(d+1)/(e-2*d) := by ring
  linarith


theorem fromOnePoint (s a b : Triple) :
    cross (cross s a) (cross s b) = smul (dot (cross a b) s) s := by
  ext <;> simp [cross,smul,dot] <;> ring

theorem fromOnePointThree (s a b c : Triple) :
    dot (cross (cross s a) (cross s b)) (cross s c) = 0 := by
  rw [fromOnePoint]
  simp [cross,smul,dot]
  ring

theorem openExtremeThreshold
    (a₀ a₁ d₀ d₁ b c : ℝ) (ha : a₀ < a₁) (hd : d₀ < d₁)
    (hb : 0 < b) (hc : c < 1) :
    (∃ a d : ℝ, a₀ < a ∧ a < a₁ ∧ d₀ < d ∧ d < d₁ ∧
      a*(1-c) < b*(d-c)) ↔ a₀*(1-c) < b*(d₁-c) := by
  have unit : 0 < 1-c := by linarith
  constructor
  · rintro ⟨a,d,ha₀,_,_,hd₁,comparison⟩
    have left : a₀*(1-c) < a*(1-c) := mul_lt_mul_of_pos_right ha₀ unit
    have right : b*(d-c) < b*(d₁-c) := mul_lt_mul_of_pos_left (by linarith) hb
    exact left.trans (comparison.trans right)
  · intro lim
    let slack : ℝ := b*(d₁-c)-a₀*(1-c)
    let cap : ℝ := b+(1-c)
    have hslack : 0 < slack := sub_pos.mpr lim
    have hcap : 0 < cap := add_pos hb unit
    let δ : ℝ := min (min (a₁-a₀) (d₁-d₀)) (slack/cap)/2
    have hδ : 0 < δ := div_pos
      (lt_min (lt_min (sub_pos.mpr ha) (sub_pos.mpr hd)) (div_pos hslack hcap)) (by norm_num)
    have haδ : 2*δ ≤ a₁-a₀ := by dsimp [δ]; linarith [min_le_left (min (a₁-a₀) (d₁-d₀)) (slack/cap), min_le_left (a₁-a₀) (d₁-d₀)]
    have hdδ : 2*δ ≤ d₁-d₀ := by dsimp [δ]; linarith [min_le_left (min (a₁-a₀) (d₁-d₀)) (slack/cap), min_le_right (a₁-a₀) (d₁-d₀)]
    have bound : 2*δ ≤ slack/cap := by dsimp [δ]; linarith [min_le_right (min (a₁-a₀) (d₁-d₀)) (slack/cap)]
    have scaled : 2*δ*cap ≤ slack := (le_div_iff₀ hcap).mp bound
    refine ⟨a₀+δ,d₁-δ,by linarith,by linarith,by linarith,by linarith,?_⟩
    dsimp [cap,slack] at scaled
    nlinarith [mul_pos hδ hcap]

theorem leafFirstQuadrantExcluded (x y a b : ℝ) (ha : 1 < a) (hb : 1 < b)
    (negativeX : x < 0) (onLine : x/a+y/b=1) : 1 < y := by
  have negative : x/a < 0 := div_neg_of_neg_of_pos negativeX (by linarith)
  have above : 1 < y/b := by linarith
  have pos : b>0 := by linarith
  have shifted := (lt_div_iff₀ pos).mp above
  linarith

theorem reciprocalPortRows (b c C M N : ℝ) (hb : b ≠ 0) (hc : 1-c ≠ 0) :
    (1/b)*(C+M*(b/(1-c))+N*(-b*c/(1-c))) =
      C*(1/b)+(M-N)*(1/(1-c))+N := by
  field_simp
  ring

theorem noSecondCommonInfinity (u v : ℝ)
  (first : 2*u-3*v+1=0) (second : 3*u-4*v+1=0) (third : 3*u-3*v+1=0) :
  False := by
  linarith

end RankFourQuarticSections
