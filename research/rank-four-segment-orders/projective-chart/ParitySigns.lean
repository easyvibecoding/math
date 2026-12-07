import Mathlib.Tactic

namespace RankFourParitySigns

abbrev Vec3 := ℝ × ℝ × ℝ

def cross (u v : Vec3) : Vec3 :=
  (u.2.1*v.2.2-u.2.2*v.2.1, u.2.2*v.1-u.1*v.2.2, u.1*v.2.1-u.2.1*v.1)

def dot (u v : Vec3) : ℝ := u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

def scale (c : ℝ) (u : Vec3) : Vec3 := (c*u.1, c*u.2.1, c*u.2.2)

def det (u v w : Vec3) : ℝ := dot u (cross v w)

theorem crossingOrientation (line one two : Vec3) :
    cross (cross line one) (cross line two) =
      scale (det line one two) line := by
  rcases line with ⟨l₀, l₁, l₂⟩
  rcases one with ⟨a₀, a₁, a₂⟩
  rcases two with ⟨b₀, b₁, b₂⟩
  simp only [cross, det, scale, dot, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem threeTermIdentity (v a b c d : Vec3) :
    det v a b * det v c d - det v a c * det v b d + det v a d * det v b c = 0 := by
  rcases v with ⟨v₀, v₁, v₂⟩
  rcases a with ⟨a₀, a₁, a₂⟩
  rcases b with ⟨b₀, b₁, b₂⟩
  rcases c with ⟨c₀, c₁, c₂⟩
  rcases d with ⟨d₀, d₁, d₂⟩
  simp only [det, dot, cross]
  ring

theorem cannotSumToZero (a b c : ℝ) (h : a+b+c=0) :
    ¬ ((0<a ∧ 0<b ∧ 0<c) ∨ (a<0 ∧ b<0 ∧ c<0)) := by
  rintro (⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩) <;> linarith

theorem reorientThreeTerms (a b c d v : Bool) :
    (((v ^^ a) ^^ b) ^^ ((v ^^ c) ^^ d)) =
      (((v ^^ a) ^^ c) ^^ ((v ^^ b) ^^ d)) ∧
    (((v ^^ a) ^^ b) ^^ ((v ^^ c) ^^ d)) =
      (((v ^^ a) ^^ d) ^^ ((v ^^ b) ^^ c)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases v <;> decide

theorem commonXorPreservesMixedSigns (a b c offset : Bool) :
    ((a ^^ offset ≠ b ^^ offset) ∨ (a ^^ offset ≠ c ^^ offset)) ↔
      (a ≠ b ∨ a ≠ c) := by
  cases a <;> cases b <;> cases c <;> cases offset <;> decide

end RankFourParitySigns
