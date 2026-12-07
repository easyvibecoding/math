import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourOneSidedInsertion

inductive Singleton
  | common
  | remote
  | mutual

def Outside (p q r : ℝ) : Prop := (p < q ∧ p < r) ∨ (q < p ∧ r < p)

def Allowed : Singleton → ℝ → ℝ → ℝ → Prop
  | .common, d, c, a => Outside d c a
  | .remote, d, c, a => Outside c d a
  | .mutual, d, c, a => Outside a d c

/-- If the two returning marks are in different blocks, the two surviving
marks leave overlapping half-lines. No choice of a singleton on the support
being tilted prevents an order of its limiting three contacts. -/
theorem oppositeHalfLines {l u c : ℝ} (gap : l < u) (kind : Singleton) :
    ∃ a d : ℝ, a < u ∧ l < d ∧ a < d ∧ a ≠ c ∧ d ≠ c ∧ Allowed kind d c a := by
  have separate : ∃ a d : ℝ, a < u ∧ l < d ∧ a < c ∧ c < d := by
    refine ⟨min u c - 1, max l c + 1, ?_, ?_, ?_, ?_⟩
    · linarith [min_le_left u c]
    · linarith [le_max_left l c]
    · linarith [min_le_right u c]
    · linarith [le_max_right l c]
  rcases kind with _ | _ | _
  · obtain ⟨a, d, hu, hl, ac, cd⟩ := separate
    exact ⟨a, d, hu, hl, ac.trans cd, ac.ne, cd.ne', Or.inr ⟨cd, ac.trans cd⟩⟩
  · by_cases hlc : l < c
    · let d := (l+c)/2
      let a := min u d - 1
      have al : a < u := by dsimp [a]; linarith [min_le_left u d]
      have ld : l < d := by dsimp [d]; linarith
      have ad : a < d := by dsimp [a]; linarith [min_le_right u d]
      have dc : d < c := by dsimp [d]; linarith
      exact ⟨a, d, al, ld, ad, (ad.trans dc).ne, dc.ne, Or.inr ⟨dc, ad.trans dc⟩⟩
    · let a := (u+c)/2
      let d := max l a + 1
      have cu : c < u := (le_of_not_gt hlc).trans_lt gap
      have au : a < u := by dsimp [a]; linarith
      have ca : c < a := by dsimp [a]; linarith
      have ld : l < d := by dsimp [d]; linarith [le_max_left l a]
      have ad : a < d := by dsimp [d]; linarith [le_max_right l a]
      exact ⟨a, d, au, ld, ad, ca.ne', (ca.trans ad).ne', Or.inl ⟨ca.trans ad, ca⟩⟩
  · obtain ⟨a, d, hu, hl, ac, cd⟩ := separate
    exact ⟨a, d, hu, hl, ac.trans cd, ac.ne, cd.ne', Or.inl ⟨ac.trans cd, ac⟩⟩

/-- Both returning marks in one block can be put in a common open half-line. -/
theorem sameLowerHalfLine (u c : ℝ) (kind : Singleton) :
    ∃ a d : ℝ, a < u ∧ d < u ∧ a ≠ d ∧ a ≠ c ∧ d ≠ c ∧ Allowed kind d c a := by
  let x := min u c - 2
  let y := min u c - 1
  have xy : x < y := by dsimp [x, y]; linarith
  have yu : y < u := by dsimp [y]; linarith [min_le_left u c]
  have yc : y < c := by dsimp [y]; linarith [min_le_right u c]
  rcases kind with _ | _ | _
  · exact ⟨y, x, yu, xy.trans yu, xy.ne', yc.ne, (xy.trans yc).ne,
      Or.inl ⟨xy.trans yc, xy⟩⟩
  · exact ⟨x, y, xy.trans yu, yu, xy.ne, (xy.trans yc).ne, yc.ne,
      Or.inr ⟨yc, xy.trans yc⟩⟩
  · exact ⟨x, y, xy.trans yu, yu, xy.ne, (xy.trans yc).ne, yc.ne,
      Or.inl ⟨xy, xy.trans yc⟩⟩

noncomputable def pParameter (a d b h : ℝ) : ℝ := h*(a-d)/(b+h*a)

noncomputable def remoteX (d h : ℝ) : ℝ := (1+h*d)/(1+h)

theorem exactOneSidedContacts {a d b h : ℝ} (denP : b+h*a ≠ 0) (denZ : 1+h ≠ 0) :
    b*pParameter a d b h = h*(a*(1-pParameter a d b h)-d) ∧
    1-remoteX d h = h*(remoteX d h-d) := by
  unfold pParameter remoteX
  constructor
  · field_simp [denP]
    ring
  · field_simp [denZ]
    ring

theorem singletonOnFixedSupport {t : ℝ} (small : t < 1) :
    (Outside 0 1 t ↔ 0 < t) ∧ Outside 1 0 t ∧ (Outside t 0 1 ↔ t < 0) := by
  unfold Outside
  constructor
  · constructor
    · rintro (⟨_, positive⟩ | ⟨impossible, _⟩)
      · exact positive
      · linarith
    · intro positive
      exact Or.inl ⟨zero_lt_one, positive⟩
  · constructor
    · exact Or.inr ⟨zero_lt_one, small⟩
    · constructor
      · rintro (⟨negative, _⟩ | ⟨_, impossible⟩)
        · exact negative
        · linarith
      · intro negative
        exact Or.inl ⟨negative, small⟩

theorem endpointSignProduct {a d b h : ℝ} (denP : b+h*a ≠ 0) (denZ : 1+h ≠ 0) :
    pParameter a d b h * (remoteX d h - 1) = h^2*(a-d)*(d-1)/((b+h*a)*(1+h)) := by
  unfold pParameter remoteX
  field_simp [denP, denZ]
  ring

theorem rationalFarCornerWitness :
    pParameter (3/2) 3 2 (-1/32) = 3/125 ∧ remoteX 3 (-1/32) = 29/31 := by
  norm_num [pParameter, remoteX]

#print axioms oppositeHalfLines
#print axioms sameLowerHalfLine
#print axioms exactOneSidedContacts
#print axioms singletonOnFixedSupport
#print axioms endpointSignProduct
#print axioms rationalFarCornerWitness

end RankFourOneSidedInsertion
