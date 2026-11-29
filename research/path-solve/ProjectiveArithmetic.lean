import OrthogonalEmbeddability

namespace ProjectiveArithmetic

open OrthogonalEmbeddability Matrix
open scoped Matrix

@[local simp] theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

def SameRay (a b : Vec) : Prop := ∃ c : ℝ, c ≠ 0 ∧ a = c • b

theorem SameRay.dot_left {a b q : Vec} (h : SameRay a b) :
    a ⬝ᵥ q = 0 ↔ b ⬝ᵥ q = 0 := by
  obtain ⟨c, hc, rfl⟩ := h
  simp [smul_dotProduct, hc]

theorem SameRay.dot_right {a b q : Vec} (h : SameRay a b) :
    q ⬝ᵥ a = 0 ↔ q ⬝ᵥ b = 0 := by
  rw [dotProduct_comm q a, dotProduct_comm q b]
  exact h.dot_left

theorem nonzero_of_coord {p : Vec} (i : Fin 3) (h : p i ≠ 0) : p ≠ 0 :=
  fun eq => h (congrFun eq i)

private theorem unique_perpendicular {p q a b : Vec} (pq : p ×₃ q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (pa : p ⬝ᵥ a = 0) (qa : q ⬝ᵥ a = 0)
    (pb : p ⬝ᵥ b = 0) (qb : q ⬝ᵥ b = 0) : SameRay a b := by
  obtain ⟨c, eq⟩ := (cross_zero_iff_multiple hb).mp
    (common_normals_parallel pq pb pa qb qa)
  exact ⟨c, fun zero => ha (by simp [eq, zero]), eq⟩

private theorem unique_intersection {p q a b : Vec} (pq : p ×₃ q ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (ap : a ⬝ᵥ p = 0) (aq : a ⬝ᵥ q = 0)
    (bp : b ⬝ᵥ p = 0) (bq : b ⬝ᵥ q = 0) : SameRay a b :=
  unique_perpendicular pq ha hb ((dotProduct_comm ..).trans ap) ((dotProduct_comm ..).trans aq)
    ((dotProduct_comm ..).trans bp) ((dotProduct_comm ..).trans bq)

inductive Operation
  | one | add | mul
  deriving DecidableEq

def Holds (op : Operation) (x y z : ℝ) : Prop :=
  match op with
  | .one => x = 1
  | .add => x + y = z
  | .mul => x * y = z

inductive Point
  | x | y | z | i | j | east | north | direction | diagonal | middle
  deriving DecidableEq

inductive Line
  | infinity | vertical | first | second | third | fourth
  deriving DecidableEq

/-- Every pair is a point and a line normal. Frame normals are shared between
gadgets, while all other line vertices and the three auxiliary point slots are private. -/
def incidences : Operation → List (Point × Line)
  | .one => [(.i, .first), (.north, .first), (.x, .first)]
  | .add => [(.j, .first), (.y, .first), (.direction, .first), (.direction, .infinity),
      (.x, .second), (.north, .second), (.middle, .second), (.j, .third),
      (.east, .third), (.middle, .third), (.middle, .fourth), (.direction, .fourth), (.z, .fourth)]
  | .mul => [(.j, .first), (.y, .first), (.direction, .first), (.direction, .infinity),
      (.i, .second), (.j, .second), (.diagonal, .second), (.diagonal, .infinity),
      (.x, .third), (.diagonal, .third), (.middle, .third), (.middle, .vertical),
      (.middle, .fourth), (.direction, .fourth), (.z, .fourth)]

def Orthogonal (op : Operation) (p : Point → Vec) (l : Line → Vec) : Prop :=
  ∀ a b, (a, b) ∈ incidences op → p a ⬝ᵥ l b = 0

noncomputable def number (x : ℝ) : Vec := ![x, 0, 1]
noncomputable def origin : Vec := ![0, 0, 1]
noncomputable def east : Vec := ![1, 0, 0]
noncomputable def north : Vec := ![0, 1, 0]
noncomputable def height : Vec := ![0, 1, 1]

noncomputable def points (x y z : ℝ) (aux : Fin 3 → Vec) : Point → Vec
  | .x => number x
  | .y => number y
  | .z => number z
  | .i => number 1
  | .j => height
  | .east => east
  | .north => north
  | .direction => aux 0
  | .diagonal => aux 1
  | .middle => aux 2

noncomputable def lines (aux : Fin 4 → Vec) : Line → Vec
  | .infinity => origin
  | .vertical => east
  | .first => aux 0
  | .second => aux 1
  | .third => aux 2
  | .fourth => aux 3

private noncomputable def direction (y : ℝ) : Vec := ![y, -1, 0]
private noncomputable def firstLine (y : ℝ) : Vec := ![1, y, -y]

private theorem direction_ray {y : ℝ} {p l : Vec} (hp : p ≠ 0) (hl : l ≠ 0)
    (jl : height ⬝ᵥ l = 0) (yl : number y ⬝ᵥ l = 0)
    (pl : p ⬝ᵥ l = 0) (pi : p ⬝ᵥ origin = 0) : SameRay p (direction y) := by
  have line : SameRay l (firstLine y) := by
    refine unique_perpendicular (nonzero_of_coord 0 ?_) hl (nonzero_of_coord 0 ?_) jl yl ?_ ?_
    · norm_num [height, number, cross_apply, vecHead, vecTail, cons_val, points, lines]
    · norm_num [firstLine]
    · simp [height, firstLine, vec3_dotProduct, cons_val]
    · simp [number, firstLine, vec3_dotProduct, cons_val]
  refine unique_intersection (nonzero_of_coord 1 ?_) hp (nonzero_of_coord 1 ?_)
    (line.dot_right.mp pl) pi ?_ ?_
  · norm_num [firstLine, origin, cross_apply, vecHead, vecTail, cons_val, points, lines]
  · norm_num [direction]
  · simp [direction, firstLine, vec3_dotProduct, cons_val]
  · simp [direction, origin, vec3_dotProduct, cons_val, points, lines]

private theorem vertical_ray {x : ℝ} {l : Vec} (hl : l ≠ 0)
    (xl : number x ⬝ᵥ l = 0) (nl : north ⬝ᵥ l = 0) : SameRay l ![1, 0, -x] := by
  refine unique_perpendicular (nonzero_of_coord 0 ?_) hl (nonzero_of_coord 0 ?_) xl nl ?_ ?_
  · norm_num [number, north, cross_apply, vecHead, vecTail, cons_val, points, lines]
  · norm_num [cons_val]
  · simp [number, vec3_dotProduct, cons_val, points, lines]
  · simp [north, vec3_dotProduct, cons_val, points, lines]

private theorem horizontal_ray {l : Vec} (hl : l ≠ 0)
    (jl : height ⬝ᵥ l = 0) (el : east ⬝ᵥ l = 0) : SameRay l ![0, 1, -1] := by
  refine unique_perpendicular (nonzero_of_coord 1 ?_) hl (nonzero_of_coord 1 ?_) jl el ?_ ?_
  · norm_num [height, east, cross_apply, vecHead, vecTail, cons_val, points, lines]
  · norm_num [cons_val]
  · norm_num [height, vec3_dotProduct, cons_val, points, lines]
  · norm_num [east, vec3_dotProduct, cons_val, points, lines]

private theorem trace_ray {p : Vec} {y t u : ℝ} (hp : p ≠ 0)
    (m : (![t, u, 1] : Vec) ⬝ᵥ p = 0) (d : direction y ⬝ᵥ p = 0) :
    SameRay p ![1, y, -(t + u * y)] := by
  refine unique_perpendicular (nonzero_of_coord 0 ?_) hp (nonzero_of_coord 0 ?_) m d ?_ ?_
  · norm_num [direction, cross_apply, vecHead, vecTail, cons_val, points, lines]
  · norm_num [cons_val]
  · simp [vec3_dotProduct, cons_val, points, lines]
  · simp [direction, vec3_dotProduct, cons_val, points, lines]

private theorem one_sound {x y z : ℝ} {p : Fin 3 → Vec} {l : Fin 4 → Vec}
    (hl : l 0 ≠ 0) (h : Orthogonal .one (points x y z p) (lines l)) : x = 1 := by
  have eq := vertical_ray (x := 1) hl (h .i .first (by simp [incidences]))
    (h .north .first (by simp [incidences]))
  have xline := eq.dot_right.mp (h .x .first (by simp [incidences]))
  simp [points, number, vec3_dotProduct, cons_val, points, lines] at xline
  linarith

private theorem add_sound {x y z : ℝ} {p : Fin 3 → Vec} {l : Fin 4 → Vec}
    (hp : ∀ a, p a ≠ 0) (hl : ∀ b, l b ≠ 0)
    (h : Orthogonal .add (points x y z p) (lines l)) : x + y = z := by
  have d := direction_ray (hp 0) (hl 0) (h .j .first (by simp [incidences]))
    (h .y .first (by simp [incidences])) (h .direction .first (by simp [incidences]))
    (h .direction .infinity (by simp [incidences]))
  have v := vertical_ray (hl 1) (h .x .second (by simp [incidences]))
    (h .north .second (by simp [incidences]))
  have u := horizontal_ray (hl 2) (h .j .third (by simp [incidences]))
    (h .east .third (by simp [incidences]))
  have m : SameRay (p 2) ![x, 1, 1] := by
    refine unique_intersection (nonzero_of_coord 2 ?_) (hp 2) (nonzero_of_coord 2 ?_)
      (v.dot_right.mp (h .middle .second (by simp [incidences])))
      (u.dot_right.mp (h .middle .third (by simp [incidences]))) ?_ ?_
    · norm_num [cross_apply, vecHead, vecTail, cons_val, points, lines]
    · norm_num [cons_val]
    · simp [vec3_dotProduct, cons_val, points, lines]
    · simp [vec3_dotProduct, cons_val, points, lines]
  have out := trace_ray (hl 3) (m.dot_left.mp (h .middle .fourth (by simp [incidences])))
    (d.dot_left.mp (h .direction .fourth (by simp [incidences])))
  have zline := out.dot_right.mp (h .z .fourth (by simp [incidences]))
  simp [points, number, vec3_dotProduct, cons_val, points, lines] at zline
  linarith

private theorem mul_sound {x y z : ℝ} {p : Fin 3 → Vec} {l : Fin 4 → Vec}
    (hp : ∀ a, p a ≠ 0) (hl : ∀ b, l b ≠ 0)
    (h : Orthogonal .mul (points x y z p) (lines l)) : x * y = z := by
  have d := direction_ray (hp 0) (hl 0) (h .j .first (by simp [incidences]))
    (h .y .first (by simp [incidences])) (h .direction .first (by simp [incidences]))
    (h .direction .infinity (by simp [incidences]))
  have base : SameRay (l 1) ![1, 1, -1] := by
    refine unique_perpendicular (nonzero_of_coord 0 ?_) (hl 1) (nonzero_of_coord 0 ?_)
      (h .i .second (by simp [incidences])) (h .j .second (by simp [incidences])) ?_ ?_
    · norm_num [number, height, cross_apply, vecHead, vecTail, cons_val, points, lines]
    · norm_num [cons_val]
    · norm_num [number, vec3_dotProduct, cons_val, points, lines]
    · norm_num [height, vec3_dotProduct, cons_val, points, lines]
  have diag : SameRay (p 1) ![-1, 1, 0] := by
    refine unique_intersection (nonzero_of_coord 0 ?_) (hp 1) (nonzero_of_coord 1 ?_)
      (base.dot_right.mp (h .diagonal .second (by simp [incidences])))
      (h .diagonal .infinity (by simp [incidences])) ?_ ?_
    · norm_num [origin, cross_apply, vecHead, vecTail, cons_val, points, lines]
    · norm_num [cons_val]
    · norm_num [vec3_dotProduct, cons_val, points, lines]
    · norm_num [origin, vec3_dotProduct, cons_val, points, lines]
  have through : SameRay (l 2) ![1, 1, -x] := by
    refine unique_perpendicular (nonzero_of_coord 0 ?_) (hl 2) (nonzero_of_coord 0 ?_)
      (h .x .third (by simp [incidences])) (diag.dot_left.mp (h .diagonal .third (by simp [incidences]))) ?_ ?_
    · norm_num [number, cross_apply, vecHead, vecTail, cons_val, points, lines]
    · norm_num [cons_val]
    · simp [number, vec3_dotProduct, cons_val, points, lines]
    · norm_num [vec3_dotProduct, cons_val, points, lines]
  have m : SameRay (p 2) ![0, x, 1] := by
    refine unique_intersection (nonzero_of_coord 2 ?_) (hp 2) (nonzero_of_coord 2 ?_)
      (through.dot_right.mp (h .middle .third (by simp [incidences])))
      (h .middle .vertical (by simp [incidences])) ?_ ?_
    · norm_num [east, cross_apply, vecHead, vecTail, cons_val, points, lines]
    · norm_num [cons_val]
    · simp [vec3_dotProduct, cons_val, points, lines]
    · simp [east, vec3_dotProduct, cons_val, points, lines]
  have out := trace_ray (hl 3) (m.dot_left.mp (h .middle .fourth (by simp [incidences])))
    (d.dot_left.mp (h .direction .fourth (by simp [incidences])))
  have zline := out.dot_right.mp (h .z .fourth (by simp [incidences]))
  simp [points, number, vec3_dotProduct, cons_val, points, lines] at zline
  linarith

theorem sound {op : Operation} {x y z : ℝ} {p : Fin 3 → Vec} {l : Fin 4 → Vec}
    (hp : ∀ a, p a ≠ 0) (hl : ∀ b, l b ≠ 0)
    (h : Orthogonal op (points x y z p) (lines l)) : Holds op x y z := by
  cases op
  · exact one_sound (hl 0) h
  · exact add_sound hp hl h
  · exact mul_sound hp hl h

theorem complete {op : Operation} {x y z : ℝ} (h : Holds op x y z) :
    ∃ p : Fin 3 → Vec, ∃ l : Fin 4 → Vec, (∀ a, p a ≠ 0) ∧ (∀ b, l b ≠ 0) ∧
      Orthogonal op (points x y z p) (lines l) := by
  cases op
  · change x = 1 at h
    subst x
    refine ⟨![origin, origin, origin], ![![1, 0, -1], east, east, east], ?_, ?_, ?_⟩
    · intro a
      fin_cases a <;> exact nonzero_of_coord 2 (by norm_num [origin, cons_val])
    · intro b
      fin_cases b <;> exact nonzero_of_coord 0 (by norm_num [east, cons_val])
    · intro a b hab
      simp [incidences] at hab
      rcases hab with eq | eq | eq <;> rcases eq with ⟨rfl,rfl⟩ <;>
        norm_num [points, lines, number, north, vec3_dotProduct, cons_val, points, lines]
  · change x + y = z at h
    subst z
    refine ⟨![direction y, origin, ![x, 1, 1]],
      ![firstLine y, ![1, 0, -x], ![0, 1, -1], ![1, y, -(x+y)]], ?_, ?_, ?_⟩
    · intro a
      fin_cases a
      · exact nonzero_of_coord 1 (by norm_num [direction, cons_val])
      · exact nonzero_of_coord 2 (by norm_num [origin, cons_val])
      · exact nonzero_of_coord 2 (by norm_num [cons_val])
    · intro b
      fin_cases b
      · exact nonzero_of_coord 0 (by norm_num [firstLine, cons_val])
      · exact nonzero_of_coord 0 (by norm_num [cons_val])
      · exact nonzero_of_coord 1 (by norm_num [cons_val])
      · exact nonzero_of_coord 0 (by norm_num [cons_val])
    · intro a b hab
      simp [incidences] at hab
      rcases hab with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;>
        rcases eq with ⟨rfl,rfl⟩ <;>
        simp [points, lines, number, north, east, height, origin, direction, firstLine, vec3_dotProduct, cons_val]
      ring
  · change x * y = z at h
    subst z
    refine ⟨![direction y, ![-1, 1, 0], ![0, x, 1]],
      ![firstLine y, ![1, 1, -1], ![1, 1, -x], ![1, y, -(x*y)]], ?_, ?_, ?_⟩
    · intro a
      fin_cases a
      · exact nonzero_of_coord 1 (by norm_num [direction, cons_val])
      · exact nonzero_of_coord 1 (by norm_num [cons_val])
      · exact nonzero_of_coord 2 (by norm_num [cons_val])
    · intro b
      fin_cases b <;> exact nonzero_of_coord 0 (by norm_num [firstLine, cons_val])
    · intro a b hab
      simp [incidences] at hab
      rcases hab with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;>
        rcases eq with ⟨rfl,rfl⟩ <;>
        simp [points, lines, number, north, east, height, origin, direction, firstLine, vec3_dotProduct, cons_val]

end ProjectiveArithmetic
