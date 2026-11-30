import Mathlib.Data.List.Basic
import Mathlib.Tactic

namespace QutritContexts

abbrev Literal := Nat × Bool

structure Basis where
  a : Nat
  b : Nat
  c : Nat
  deriving DecidableEq

def Basis.first (b : Basis) : List Literal := [(b.a, true), (b.b, false), (b.c, false)]
def Basis.second (b : Basis) : List Literal := [(b.a, false), (b.b, true), (b.c, false)]
def Basis.third (b : Basis) : List Literal := [(b.a, false), (b.b, false), (b.c, true)]

def Agrees (colouring : Nat → Bool) (known : List Literal) : Prop :=
  ∀ entry ∈ known, colouring entry.1 = entry.2

def Basis.Holds (b : Basis) (colouring : Nat → Bool) : Prop :=
  Agrees colouring b.first ∨ Agrees colouring b.second ∨ Agrees colouring b.third

def Compatible (known option : List Literal) : Bool :=
  !(option.any fun entry => known.contains (entry.1, !entry.2))

private theorem agreement_compatible {colouring : Nat → Bool} {known option : List Literal}
    (hk : Agrees colouring known) (ho : Agrees colouring option) :
    Compatible known option = true := by
  simp only [Compatible, Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro incorrect
  obtain ⟨entry, inOption, bad⟩ := List.any_eq_true.mp incorrect
  have h1 := ho entry inOption
  have h2 := hk (entry.1, !entry.2) (by simpa using bad)
  cases entry.2 <;> simp_all

private theorem agrees_append {c : Nat → Bool} {left right : List Literal}
    (hl : Agrees c left) (hr : Agrees c right) : Agrees c (left ++ right) := by
  intro e h
  exact (List.mem_append.mp h).elim (hl e) (hr e)

inductive Refutation
  | blocked (basis : Basis)
  | split (basis : Basis) (first second third : Refutation)

def Refutation.check (menu : List Basis) (known : List Literal) : Refutation → Bool
  | .blocked basis =>
      menu.contains basis && !Compatible known basis.first &&
        !Compatible known basis.second && !Compatible known basis.third
  | .split basis first second third =>
      menu.contains basis && first.check menu (basis.first ++ known) &&
        second.check menu (basis.second ++ known) && third.check menu (basis.third ++ known)

theorem Refutation.sound {menu : List Basis} {colouring : Nat → Bool} (proof : Refutation)
    (model : ∀ b ∈ menu, Basis.Holds b colouring) {known : List Literal}
    (agrees : Agrees colouring known) (checked : proof.check menu known = true) : False := by
  induction proof generalizing known with
  | blocked basis =>
    simp only [Refutation.check, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨present, first⟩, second⟩, third⟩ := checked
    rcases model basis (by simpa using present) with choice | choice | choice
    · simp [agreement_compatible agrees choice] at first
    · simp [agreement_compatible agrees choice] at second
    · simp [agreement_compatible agrees choice] at third
  | split basis r₁ r₂ r₃ ih₁ ih₂ ih₃ =>
    simp only [Refutation.check, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨present, first⟩, second⟩, third⟩ := checked
    rcases model basis (by simpa using present) with choice | choice | choice
    · exact ih₁ (agrees_append choice agrees) first
    · exact ih₂ (agrees_append choice agrees) second
    · exact ih₃ (agrees_append choice agrees) third

private def Basis.test (b : Basis) (c : Nat → Bool) : Bool :=
  (c b.a && !c b.b && !c b.c) || (!c b.a && c b.b && !c b.c) ||
    (!c b.a && !c b.b && c b.c)

private theorem Basis.test_reflect (b : Basis) (c : Nat → Bool) :
    b.test c = true ↔ b.Holds c := by
  simp [Basis.test, Basis.Holds, Basis.first, Basis.second, Basis.third, Agrees]
  tauto

abbrev IntRay := ℤ × ℤ × ℤ

private def dot (x y : IntRay) : ℤ := x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2

private def Basis.orthogonal (b : Basis) (rays : Array IntRay) : Bool :=
  let a := rays[b.a]!
  let c := rays[b.b]!
  let d := rays[b.c]!
  a != (0, 0, 0) && c != (0, 0, 0) && d != (0, 0, 0) &&
    dot a c == 0 && dot a d == 0 && dot c d == 0

/-- An integer realization of the 36-context Bub configuration. -/
def witnessRays : Array IntRay := #[
  (0, 0, 1), (0, 1, -1), (0, 1, 0), (0, 1, 1), (1, -5, -2),
  (1, -5, 2), (1, -2, -5), (1, -2, -1), (1, -2, 0), (1, -2, 1),
  (1, -2, 5), (1, -1, -2), (1, -1, -1), (1, -1, 0), (1, -1, 1),
  (1, -1, 2), (1, 0, -2), (1, 0, -1), (1, 0, 0), (1, 0, 1),
  (1, 0, 2), (1, 1, -2), (1, 1, -1), (1, 1, 0), (1, 1, 1),
  (1, 1, 2), (1, 2, -5), (1, 2, -1), (1, 2, 0), (1, 2, 1),
  (1, 2, 5), (1, 5, -2), (1, 5, 2), (2, -5, -1), (2, -5, 1),
  (2, -1, -5), (2, -1, -1), (2, -1, 0), (2, -1, 1), (2, -1, 5),
  (2, 0, -1), (2, 0, 1), (2, 1, -5), (2, 1, -1), (2, 1, 0),
  (2, 1, 1), (2, 1, 5), (2, 5, -1), (2, 5, 1)]

def witnessBases : List Basis := [
  ⟨0, 2, 18⟩, ⟨0, 8, 44⟩, ⟨0, 13, 23⟩, ⟨0, 28, 37⟩, ⟨1, 3, 18⟩,
  ⟨1, 12, 45⟩, ⟨1, 24, 36⟩, ⟨2, 16, 41⟩, ⟨2, 17, 19⟩, ⟨2, 20, 40⟩,
  ⟨3, 14, 43⟩, ⟨3, 22, 38⟩, ⟨4, 21, 41⟩, ⟨5, 25, 40⟩, ⟨6, 9, 44⟩,
  ⟨7, 10, 44⟩, ⟨7, 19, 22⟩, ⟨8, 42, 45⟩, ⟨8, 43, 46⟩, ⟨9, 17, 24⟩,
  ⟨11, 14, 23⟩, ⟨11, 31, 41⟩, ⟨12, 15, 23⟩, ⟨12, 19, 27⟩, ⟨13, 21, 24⟩,
  ⟨13, 22, 25⟩, ⟨14, 17, 29⟩, ⟨15, 32, 40⟩, ⟨16, 34, 45⟩, ⟨16, 38, 48⟩,
  ⟨20, 33, 43⟩, ⟨20, 36, 47⟩, ⟨26, 29, 37⟩, ⟨27, 30, 37⟩, ⟨28, 35, 38⟩,
  ⟨28, 36, 39⟩]

private def witnessRefutation : Refutation :=
  .split ⟨0, 2, 18⟩
    (.split ⟨0, 8, 44⟩
      (.split ⟨0, 13, 23⟩
        (.split ⟨0, 28, 37⟩
          (.split ⟨1, 3, 18⟩
            (.split ⟨1, 12, 45⟩
              (.split ⟨1, 24, 36⟩
                (.split ⟨8, 42, 45⟩
                  (.blocked ⟨8, 42, 45⟩)
                  (.split ⟨12, 15, 23⟩
                    (.blocked ⟨12, 15, 23⟩)
                    (.split ⟨13, 21, 24⟩
                      (.blocked ⟨13, 21, 24⟩)
                      (.split ⟨4, 21, 41⟩
                        (.blocked ⟨4, 21, 41⟩)
                        (.split ⟨2, 16, 41⟩
                          (.blocked ⟨2, 16, 41⟩)
                          (.split ⟨15, 32, 40⟩
                            (.split ⟨2, 20, 40⟩
                              (.blocked ⟨2, 20, 40⟩)
                              (.split ⟨16, 34, 45⟩
                                (.split ⟨16, 38, 48⟩
                                  (.split ⟨3, 22, 38⟩
                                    (.blocked ⟨3, 22, 38⟩)
                                    (.split ⟨7, 19, 22⟩
                                      (.blocked ⟨7, 19, 22⟩)
                                      (.blocked ⟨7, 19, 22⟩)
                                      (.split ⟨2, 17, 19⟩
                                        (.blocked ⟨2, 17, 19⟩)
                                        (.split ⟨7, 10, 44⟩
                                          (.blocked ⟨7, 10, 44⟩)
                                          (.split ⟨9, 17, 24⟩
                                            (.blocked ⟨9, 17, 24⟩)
                                            (.split ⟨6, 9, 44⟩
                                              (.split ⟨12, 19, 27⟩
                                                (.blocked ⟨12, 19, 27⟩)
                                                (.blocked ⟨12, 19, 27⟩)
                                                (.split ⟨13, 22, 25⟩
                                                  (.blocked ⟨13, 22, 25⟩)
                                                  (.split ⟨5, 25, 40⟩
                                                    (.split ⟨14, 17, 29⟩
                                                      (.blocked ⟨14, 17, 29⟩)
                                                      (.split ⟨3, 14, 43⟩
                                                        (.blocked ⟨3, 14, 43⟩)
                                                        (.blocked ⟨3, 14, 43⟩)
                                                        (.blocked ⟨20, 33, 43⟩))
                                                      (.blocked ⟨14, 17, 29⟩))
                                                    (.blocked ⟨5, 25, 40⟩)
                                                    (.blocked ⟨5, 25, 40⟩))
                                                  (.blocked ⟨13, 22, 25⟩)))
                                              (.blocked ⟨6, 9, 44⟩)
                                              (.blocked ⟨6, 9, 44⟩))
                                            (.blocked ⟨9, 17, 24⟩))
                                          (.blocked ⟨7, 10, 44⟩))
                                        (.blocked ⟨2, 17, 19⟩)))
                                    (.blocked ⟨3, 22, 38⟩))
                                  (.blocked ⟨16, 38, 48⟩)
                                  (.blocked ⟨16, 38, 48⟩))
                                (.blocked ⟨16, 34, 45⟩)
                                (.blocked ⟨16, 34, 45⟩))
                              (.blocked ⟨2, 20, 40⟩))
                            (.blocked ⟨15, 32, 40⟩)
                            (.blocked ⟨15, 32, 40⟩))
                          (.blocked ⟨2, 16, 41⟩))
                        (.blocked ⟨4, 21, 41⟩))
                      (.blocked ⟨13, 21, 24⟩))
                    (.blocked ⟨12, 15, 23⟩))
                  (.blocked ⟨8, 42, 45⟩))
                (.blocked ⟨1, 24, 36⟩)
                (.blocked ⟨1, 24, 36⟩))
              (.blocked ⟨1, 12, 45⟩)
              (.blocked ⟨1, 12, 45⟩))
            (.split ⟨3, 14, 43⟩
              (.split ⟨3, 22, 38⟩
                (.split ⟨8, 43, 46⟩
                  (.blocked ⟨8, 43, 46⟩)
                  (.blocked ⟨8, 43, 46⟩)
                  (.split ⟨11, 14, 23⟩
                    (.split ⟨11, 31, 41⟩
                      (.split ⟨2, 16, 41⟩
                        (.blocked ⟨2, 16, 41⟩)
                        (.split ⟨13, 22, 25⟩
                          (.blocked ⟨13, 22, 25⟩)
                          (.blocked ⟨13, 22, 25⟩)
                          (.split ⟨5, 25, 40⟩
                            (.blocked ⟨5, 25, 40⟩)
                            (.split ⟨2, 20, 40⟩
                              (.blocked ⟨2, 20, 40⟩)
                              (.split ⟨16, 34, 45⟩
                                (.split ⟨1, 12, 45⟩
                                  (.blocked ⟨1, 12, 45⟩)
                                  (.split ⟨8, 42, 45⟩
                                    (.blocked ⟨8, 42, 45⟩)
                                    (.split ⟨12, 15, 23⟩
                                      (.split ⟨12, 19, 27⟩
                                        (.split ⟨2, 17, 19⟩
                                          (.blocked ⟨2, 17, 19⟩)
                                          (.split ⟨7, 19, 22⟩
                                            (.split ⟨7, 10, 44⟩
                                              (.split ⟨9, 17, 24⟩
                                                (.blocked ⟨9, 17, 24⟩)
                                                (.split ⟨1, 24, 36⟩
                                                  (.blocked ⟨1, 24, 36⟩)
                                                  (.blocked ⟨1, 24, 36⟩)
                                                  (.blocked ⟨20, 36, 47⟩))
                                                (.blocked ⟨9, 17, 24⟩))
                                              (.blocked ⟨7, 10, 44⟩)
                                              (.blocked ⟨7, 10, 44⟩))
                                            (.blocked ⟨7, 19, 22⟩)
                                            (.blocked ⟨7, 19, 22⟩))
                                          (.blocked ⟨2, 17, 19⟩))
                                        (.blocked ⟨12, 19, 27⟩)
                                        (.blocked ⟨12, 19, 27⟩))
                                      (.blocked ⟨12, 15, 23⟩)
                                      (.blocked ⟨12, 15, 23⟩))
                                    (.blocked ⟨8, 42, 45⟩))
                                  (.blocked ⟨1, 12, 45⟩))
                                (.blocked ⟨16, 34, 45⟩)
                                (.blocked ⟨16, 34, 45⟩))
                              (.blocked ⟨2, 20, 40⟩))
                            (.blocked ⟨5, 25, 40⟩)))
                        (.blocked ⟨2, 16, 41⟩))
                      (.blocked ⟨11, 31, 41⟩)
                      (.blocked ⟨11, 31, 41⟩))
                    (.blocked ⟨11, 14, 23⟩)
                    (.blocked ⟨11, 14, 23⟩)))
                (.blocked ⟨3, 22, 38⟩)
                (.blocked ⟨3, 22, 38⟩))
              (.blocked ⟨3, 14, 43⟩)
              (.blocked ⟨3, 14, 43⟩))
            (.blocked ⟨1, 3, 18⟩))
          (.blocked ⟨0, 28, 37⟩)
          (.blocked ⟨0, 28, 37⟩))
        (.blocked ⟨0, 13, 23⟩)
        (.blocked ⟨0, 13, 23⟩))
      (.blocked ⟨0, 8, 44⟩)
      (.blocked ⟨0, 8, 44⟩))
    (.split ⟨2, 16, 41⟩
      (.split ⟨2, 17, 19⟩
        (.split ⟨2, 20, 40⟩
          (.split ⟨0, 8, 44⟩
            (.blocked ⟨0, 8, 44⟩)
            (.split ⟨8, 42, 45⟩
              (.split ⟨8, 43, 46⟩
                (.split ⟨16, 34, 45⟩
                  (.blocked ⟨16, 34, 45⟩)
                  (.split ⟨20, 33, 43⟩
                    (.blocked ⟨20, 33, 43⟩)
                    (.split ⟨0, 13, 23⟩
                      (.blocked ⟨0, 13, 23⟩)
                      (.split ⟨13, 21, 24⟩
                        (.split ⟨4, 21, 41⟩
                          (.split ⟨9, 17, 24⟩
                            (.split ⟨6, 9, 44⟩
                              (.blocked ⟨6, 9, 44⟩)
                              (.split ⟨13, 22, 25⟩
                                (.split ⟨5, 25, 40⟩
                                  (.split ⟨7, 19, 22⟩
                                    (.split ⟨7, 10, 44⟩
                                      (.split ⟨0, 28, 37⟩
                                        (.blocked ⟨0, 28, 37⟩)
                                        (.split ⟨28, 35, 38⟩
                                          (.split ⟨3, 22, 38⟩
                                            (.split ⟨1, 3, 18⟩
                                              (.blocked ⟨1, 3, 18⟩)
                                              (.split ⟨1, 12, 45⟩
                                                (.blocked ⟨1, 12, 45⟩)
                                                (.split ⟨1, 24, 36⟩
                                                  (.blocked ⟨1, 24, 36⟩)
                                                  (.blocked ⟨1, 24, 36⟩)
                                                  (.blocked ⟨28, 36, 39⟩))
                                                (.blocked ⟨1, 12, 45⟩))
                                              (.blocked ⟨1, 3, 18⟩))
                                            (.blocked ⟨3, 22, 38⟩)
                                            (.blocked ⟨3, 22, 38⟩))
                                          (.blocked ⟨28, 35, 38⟩)
                                          (.blocked ⟨28, 35, 38⟩))
                                        (.split ⟨26, 29, 37⟩
                                          (.blocked ⟨26, 29, 37⟩)
                                          (.blocked ⟨26, 29, 37⟩)
                                          (.split ⟨14, 17, 29⟩
                                            (.split ⟨3, 14, 43⟩
                                              (.blocked ⟨3, 14, 43⟩)
                                              (.split ⟨1, 3, 18⟩
                                                (.split ⟨1, 12, 45⟩
                                                  (.split ⟨1, 24, 36⟩
                                                    (.split ⟨3, 22, 38⟩
                                                      (.blocked ⟨3, 22, 38⟩)
                                                      (.blocked ⟨3, 22, 38⟩)
                                                      (.split ⟨11, 14, 23⟩
                                                        (.blocked ⟨11, 14, 23⟩)
                                                        (.split ⟨11, 31, 41⟩
                                                          (.blocked ⟨11, 31, 41⟩)
                                                          (.split ⟨12, 15, 23⟩
                                                            (.blocked ⟨12, 15, 23⟩)
                                                            (.split ⟨12, 19, 27⟩
                                                              (.blocked ⟨12, 19, 27⟩)
                                                              (.blocked ⟨12, 19, 27⟩)
                                                              (.blocked ⟨27, 30, 37⟩))
                                                            (.blocked ⟨12, 15, 23⟩))
                                                          (.blocked ⟨11, 31, 41⟩))
                                                        (.blocked ⟨11, 14, 23⟩)))
                                                    (.blocked ⟨1, 24, 36⟩)
                                                    (.blocked ⟨1, 24, 36⟩))
                                                  (.blocked ⟨1, 12, 45⟩)
                                                  (.blocked ⟨1, 12, 45⟩))
                                                (.blocked ⟨1, 3, 18⟩)
                                                (.blocked ⟨1, 3, 18⟩))
                                              (.blocked ⟨3, 14, 43⟩))
                                            (.blocked ⟨14, 17, 29⟩)
                                            (.blocked ⟨14, 17, 29⟩))))
                                      (.blocked ⟨7, 10, 44⟩)
                                      (.blocked ⟨7, 10, 44⟩))
                                    (.blocked ⟨7, 19, 22⟩)
                                    (.blocked ⟨7, 19, 22⟩))
                                  (.blocked ⟨5, 25, 40⟩)
                                  (.blocked ⟨5, 25, 40⟩))
                                (.blocked ⟨13, 22, 25⟩)
                                (.blocked ⟨13, 22, 25⟩))
                              (.blocked ⟨6, 9, 44⟩))
                            (.blocked ⟨9, 17, 24⟩)
                            (.blocked ⟨9, 17, 24⟩))
                          (.blocked ⟨4, 21, 41⟩)
                          (.blocked ⟨4, 21, 41⟩))
                        (.blocked ⟨13, 21, 24⟩)
                        (.blocked ⟨13, 21, 24⟩))
                      (.split ⟨11, 14, 23⟩
                        (.blocked ⟨11, 14, 23⟩)
                        (.blocked ⟨11, 14, 23⟩)
                        (.split ⟨3, 14, 43⟩
                          (.split ⟨1, 3, 18⟩
                            (.blocked ⟨1, 3, 18⟩)
                            (.split ⟨1, 12, 45⟩
                              (.blocked ⟨1, 12, 45⟩)
                              (.blocked ⟨12, 15, 23⟩)
                              (.blocked ⟨1, 12, 45⟩))
                            (.blocked ⟨1, 3, 18⟩))
                          (.blocked ⟨3, 14, 43⟩)
                          (.blocked ⟨3, 14, 43⟩))))
                    (.blocked ⟨20, 33, 43⟩))
                  (.blocked ⟨16, 34, 45⟩))
                (.blocked ⟨8, 43, 46⟩)
                (.blocked ⟨8, 43, 46⟩))
              (.blocked ⟨8, 42, 45⟩)
              (.blocked ⟨8, 42, 45⟩))
            (.split ⟨6, 9, 44⟩
              (.blocked ⟨6, 9, 44⟩)
              (.blocked ⟨6, 9, 44⟩)
              (.split ⟨7, 10, 44⟩
                (.blocked ⟨7, 10, 44⟩)
                (.blocked ⟨7, 10, 44⟩)
                (.split ⟨7, 19, 22⟩
                  (.blocked ⟨7, 19, 22⟩)
                  (.blocked ⟨7, 19, 22⟩)
                  (.split ⟨3, 22, 38⟩
                    (.blocked ⟨3, 22, 38⟩)
                    (.split ⟨1, 3, 18⟩
                      (.split ⟨1, 12, 45⟩
                        (.split ⟨1, 24, 36⟩
                          (.blocked ⟨9, 17, 24⟩)
                          (.blocked ⟨1, 24, 36⟩)
                          (.blocked ⟨1, 24, 36⟩))
                        (.blocked ⟨1, 12, 45⟩)
                        (.blocked ⟨1, 12, 45⟩))
                      (.blocked ⟨1, 3, 18⟩)
                      (.blocked ⟨1, 3, 18⟩))
                    (.blocked ⟨3, 22, 38⟩))))))
          (.blocked ⟨2, 20, 40⟩)
          (.blocked ⟨2, 20, 40⟩))
        (.blocked ⟨2, 17, 19⟩)
        (.blocked ⟨2, 17, 19⟩))
      (.blocked ⟨2, 16, 41⟩)
      (.blocked ⟨2, 16, 41⟩))
    (.split ⟨1, 3, 18⟩
      (.blocked ⟨1, 3, 18⟩)
      (.blocked ⟨1, 3, 18⟩)
      (.split ⟨0, 8, 44⟩
        (.blocked ⟨0, 8, 44⟩)
        (.split ⟨8, 42, 45⟩
          (.split ⟨1, 12, 45⟩
            (.blocked ⟨1, 12, 45⟩)
            (.split ⟨8, 43, 46⟩
              (.split ⟨3, 14, 43⟩
                (.blocked ⟨3, 14, 43⟩)
                (.split ⟨11, 14, 23⟩
                  (.blocked ⟨11, 14, 23⟩)
                  (.split ⟨0, 13, 23⟩
                    (.blocked ⟨0, 13, 23⟩)
                    (.split ⟨12, 15, 23⟩
                      (.split ⟨12, 19, 27⟩
                        (.split ⟨2, 17, 19⟩
                          (.blocked ⟨2, 17, 19⟩)
                          (.blocked ⟨14, 17, 29⟩)
                          (.blocked ⟨2, 17, 19⟩))
                        (.blocked ⟨12, 19, 27⟩)
                        (.blocked ⟨12, 19, 27⟩))
                      (.blocked ⟨12, 15, 23⟩)
                      (.blocked ⟨12, 15, 23⟩))
                    (.blocked ⟨0, 13, 23⟩))
                  (.blocked ⟨11, 14, 23⟩))
                (.blocked ⟨3, 14, 43⟩))
              (.blocked ⟨8, 43, 46⟩)
              (.blocked ⟨8, 43, 46⟩))
            (.blocked ⟨1, 12, 45⟩))
          (.blocked ⟨8, 42, 45⟩)
          (.blocked ⟨8, 42, 45⟩))
        (.split ⟨6, 9, 44⟩
          (.blocked ⟨6, 9, 44⟩)
          (.blocked ⟨6, 9, 44⟩)
          (.split ⟨7, 10, 44⟩
            (.blocked ⟨7, 10, 44⟩)
            (.blocked ⟨7, 10, 44⟩)
            (.split ⟨0, 13, 23⟩
              (.blocked ⟨0, 13, 23⟩)
              (.split ⟨13, 21, 24⟩
                (.split ⟨1, 24, 36⟩
                  (.blocked ⟨1, 24, 36⟩)
                  (.blocked ⟨1, 24, 36⟩)
                  (.split ⟨9, 17, 24⟩
                    (.blocked ⟨9, 17, 24⟩)
                    (.split ⟨2, 17, 19⟩
                      (.blocked ⟨2, 17, 19⟩)
                      (.split ⟨7, 19, 22⟩
                        (.blocked ⟨7, 19, 22⟩)
                        (.blocked ⟨7, 19, 22⟩)
                        (.blocked ⟨13, 22, 25⟩))
                      (.blocked ⟨2, 17, 19⟩))
                    (.blocked ⟨9, 17, 24⟩)))
                (.blocked ⟨13, 21, 24⟩)
                (.blocked ⟨13, 21, 24⟩))
              (.split ⟨11, 14, 23⟩
                (.blocked ⟨11, 14, 23⟩)
                (.blocked ⟨11, 14, 23⟩)
                (.split ⟨3, 14, 43⟩
                  (.blocked ⟨3, 14, 43⟩)
                  (.blocked ⟨3, 14, 43⟩)
                  (.split ⟨8, 43, 46⟩
                    (.blocked ⟨8, 43, 46⟩)
                    (.split ⟨12, 15, 23⟩
                      (.blocked ⟨12, 15, 23⟩)
                      (.blocked ⟨12, 15, 23⟩)
                      (.split ⟨1, 12, 45⟩
                        (.blocked ⟨1, 12, 45⟩)
                        (.blocked ⟨1, 12, 45⟩)
                        (.split ⟨8, 42, 45⟩
                          (.blocked ⟨8, 42, 45⟩)
                          (.blocked ⟨8, 42, 45⟩)
                          (.split ⟨16, 34, 45⟩
                            (.blocked ⟨16, 34, 45⟩)
                            (.blocked ⟨16, 34, 45⟩)
                            (.split ⟨2, 16, 41⟩
                              (.blocked ⟨2, 16, 41⟩)
                              (.blocked ⟨2, 16, 41⟩)
                              (.split ⟨4, 21, 41⟩
                                (.blocked ⟨4, 21, 41⟩)
                                (.blocked ⟨4, 21, 41⟩)
                                (.split ⟨11, 31, 41⟩
                                  (.blocked ⟨11, 31, 41⟩)
                                  (.blocked ⟨11, 31, 41⟩)
                                  (.split ⟨13, 21, 24⟩
                                    (.blocked ⟨13, 21, 24⟩)
                                    (.blocked ⟨13, 21, 24⟩)
                                    (.split ⟨1, 24, 36⟩
                                      (.blocked ⟨1, 24, 36⟩)
                                      (.split ⟨9, 17, 24⟩
                                        (.blocked ⟨9, 17, 24⟩)
                                        (.blocked ⟨9, 17, 24⟩)
                                        (.split ⟨2, 17, 19⟩
                                          (.blocked ⟨2, 17, 19⟩)
                                          (.blocked ⟨2, 17, 19⟩)
                                          (.split ⟨7, 19, 22⟩
                                            (.blocked ⟨7, 19, 22⟩)
                                            (.split ⟨3, 22, 38⟩
                                              (.blocked ⟨3, 22, 38⟩)
                                              (.blocked ⟨3, 22, 38⟩)
                                              (.split ⟨12, 19, 27⟩
                                                (.blocked ⟨12, 19, 27⟩)
                                                (.split ⟨13, 22, 25⟩
                                                  (.blocked ⟨13, 22, 25⟩)
                                                  (.blocked ⟨13, 22, 25⟩)
                                                  (.split ⟨5, 25, 40⟩
                                                    (.blocked ⟨5, 25, 40⟩)
                                                    (.split ⟨2, 20, 40⟩
                                                      (.blocked ⟨2, 20, 40⟩)
                                                      (.blocked ⟨20, 33, 43⟩)
                                                      (.blocked ⟨2, 20, 40⟩))
                                                    (.blocked ⟨5, 25, 40⟩)))
                                                (.blocked ⟨12, 19, 27⟩)))
                                            (.blocked ⟨7, 19, 22⟩))))
                                      (.blocked ⟨1, 24, 36⟩))))))))))
                    (.blocked ⟨8, 43, 46⟩)))))))))

private def fourCubeCatalogue : List Basis := [
  ⟨0, 5, 56⟩, ⟨0, 26, 197⟩, ⟨0, 31, 164⟩, ⟨0, 38, 119⟩, ⟨0, 47, 65⟩,
  ⟨0, 74, 106⟩, ⟨0, 81, 153⟩, ⟨0, 86, 188⟩, ⟨0, 94, 170⟩, ⟨0, 131, 147⟩,
  ⟨0, 138, 203⟩, ⟨0, 179, 182⟩, ⟨1, 22, 56⟩, ⟨2, 17, 56⟩, ⟨3, 12, 56⟩,
  ⟨4, 6, 56⟩, ⟨4, 36, 198⟩, ⟨4, 46, 120⟩, ⟨4, 66, 105⟩, ⟨4, 76, 187⟩,
  ⟨4, 91, 165⟩, ⟨4, 134, 152⟩, ⟨4, 145, 204⟩, ⟨4, 172, 181⟩, ⟨5, 52, 193⟩,
  ⟨5, 53, 159⟩, ⟨5, 54, 113⟩, ⟨5, 55, 57⟩, ⟨5, 58, 112⟩, ⟨5, 59, 158⟩,
  ⟨5, 60, 192⟩, ⟨5, 111, 160⟩, ⟨5, 114, 157⟩, ⟨5, 156, 194⟩, ⟨5, 161, 191⟩,
  ⟨6, 40, 196⟩, ⟨6, 48, 118⟩, ⟨6, 64, 107⟩, ⟨6, 72, 189⟩, ⟨6, 97, 163⟩,
  ⟨6, 128, 154⟩, ⟨6, 149, 202⟩, ⟨6, 168, 183⟩, ⟨7, 11, 56⟩, ⟨8, 16, 56⟩,
  ⟨9, 21, 56⟩, ⟨10, 18, 56⟩, ⟨13, 15, 56⟩, ⟨14, 23, 56⟩, ⟨19, 20, 56⟩,
  ⟨24, 109, 118⟩, ⟨25, 57, 117⟩, ⟨27, 55, 121⟩, ⟨28, 103, 120⟩, ⟨29, 49, 200⟩,
  ⟨30, 57, 167⟩, ⟨32, 55, 173⟩, ⟨33, 45, 201⟩, ⟨34, 107, 130⟩, ⟨35, 73, 190⟩,
  ⟨36, 108, 125⟩, ⟨37, 57, 64⟩, ⟨37, 71, 199⟩, ⟨37, 110, 169⟩, ⟨39, 55, 66⟩,
  ⟨39, 77, 195⟩, ⟨39, 102, 171⟩, ⟨40, 104, 126⟩, ⟨41, 75, 186⟩, ⟨42, 105, 132⟩,
  ⟨43, 65, 100⟩, ⟨44, 65, 142⟩, ⟨45, 48, 65⟩, ⟨45, 135, 155⟩, ⟨46, 49, 65⟩,
  ⟨46, 57, 73⟩, ⟨47, 61, 126⟩, ⟨47, 62, 176⟩, ⟨47, 63, 66⟩, ⟨47, 64, 67⟩,
  ⟨47, 68, 175⟩, ⟨47, 69, 125⟩, ⟨47, 124, 177⟩, ⟨47, 127, 174⟩, ⟨48, 55, 75⟩,
  ⟨49, 136, 151⟩, ⟨50, 65, 141⟩, ⟨51, 65, 99⟩, ⟨55, 82, 150⟩, ⟨55, 87, 108⟩,
  ⟨55, 96, 180⟩, ⟨55, 133, 139⟩, ⟨57, 80, 144⟩, ⟨57, 85, 104⟩, ⟨57, 92, 178⟩,
  ⟨57, 129, 137⟩, ⟨63, 83, 185⟩, ⟨63, 89, 166⟩, ⟨65, 98, 143⟩, ⟨65, 101, 140⟩,
  ⟨67, 79, 184⟩, ⟨67, 90, 162⟩, ⟨70, 93, 120⟩, ⟨72, 99, 121⟩, ⟨73, 123, 146⟩,
  ⟨75, 115, 148⟩, ⟨76, 100, 117⟩, ⟨78, 95, 118⟩, ⟨84, 105, 122⟩, ⟨88, 107, 116⟩]

private def fourCubeOnes : List Nat := [0, 1, 2, 3, 4, 7, 8, 9, 10, 13, 14, 19, 25, 28, 30, 34, 40, 41, 42, 44, 45, 49, 50, 51, 52, 53, 54, 55, 58, 59, 60, 61, 62, 63, 64, 68, 70, 71, 72, 73, 77, 79, 80, 84, 85, 88, 90, 92, 97, 98, 100, 101, 102, 110, 111, 114, 115, 118, 124, 125, 127, 128, 129, 149, 156, 161, 168]

private def fourCubeColour (ray : Nat) : Bool := fourCubeOnes.contains ray

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem witness_no_colouring : ¬ ∃ c, ∀ b ∈ witnessBases, Basis.Holds b c := by
  rintro ⟨_, model⟩
  have checked : witnessRefutation.check witnessBases [] = true := by decide
  exact witnessRefutation.sound model (by simp [Agrees]) checked

theorem witness_has_orthogonal_bases :
    ∀ b ∈ witnessBases, b.orthogonal witnessRays = true := by
  have h : witnessBases.all (fun b => b.orthogonal witnessRays) = true := by decide
  exact List.all_eq_true.mp h

theorem four_cube_catalogue_colours : ∀ b ∈ fourCubeCatalogue, b.Holds fourCubeColour := by
  have h : fourCubeCatalogue.all (fun b => b.test fourCubeColour) = true := by decide
  intro b hb
  exact (b.test_reflect fourCubeColour).mp (List.all_eq_true.mp h b hb)

/-- The rational certificate uses this bound after clearing denominators
at each leaf. A scenario of unit load per selected context can cover at
most one unit of cut weight per context. -/
theorem weighted_hitting_set_bound {J V : Type*} [DecidableEq V]
    (active : Finset J) (chosen : Finset V) (cut : J → Finset V)
    (weight : J → ℕ) (capacity : ℕ)
    (hits : ∀ j ∈ active, ∃ v ∈ chosen, v ∈ cut j)
    (load : ∀ v ∈ chosen, ∑ j ∈ active, (if v ∈ cut j then weight j else 0) ≤ capacity) :
    ∑ j ∈ active, weight j ≤ capacity * chosen.card := by
  calc
    ∑ j ∈ active, weight j ≤
        ∑ j ∈ active, ∑ v ∈ chosen, (if v ∈ cut j then weight j else 0) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨v, hv, hcut⟩ := hits j hj
      simpa [hcut] using
        (Finset.single_le_sum
          (f := fun v => if v ∈ cut j then weight j else 0) (fun u _ => Nat.zero_le _) hv)
    _ = ∑ v ∈ chosen, ∑ j ∈ active, (if v ∈ cut j then weight j else 0) := Finset.sum_comm
    _ ≤ ∑ _ ∈ chosen, capacity := Finset.sum_le_sum load
    _ = capacity * chosen.card := by simp [Nat.mul_comm]

end QutritContexts
