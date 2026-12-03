import OrthogonalEmbeddability

namespace IrrationalOrthogonalityMinimum
open OrthogonalEmbeddability Matrix
open scoped Matrix

variable {R : Type*} [CommRing R]

private abbrev point0 (a : R) : VecOver R := ![0, a, 1]
private abbrev point1 (b : R) : VecOver R := ![b, 1, 0]
private abbrev point2 (c : R) : VecOver R := ![c, 0, 1]
private abbrev axis10 : VecOver R := ![0, 1, 0]
private abbrev axis11 : VecOver R := ![0, 0, 1]

private abbrev point7 (a b : R) : VecOver R := point0 a ×₃ point1 b
private abbrev point8 (a c : R) : VecOver R := point0 a ×₃ point2 c
private abbrev point3 (a b : R) : VecOver R := point7 a b ×₃ axis10
private abbrev point4 (a c : R) : VecOver R := point8 a c ×₃ axis11
private abbrev point6 (b c : R) : VecOver R := point1 b ×₃ point2 c
private abbrev point9 (a b c : R) : VecOver R := point3 a b ×₃ point4 a c

@[local simp] private theorem vec3_at_two {α : Type*} (x y z : α) :
    (![x, y, z] : Fin 3 → α) 2 = z := rfl

/-- After normalizing the triangle 5,10,11, edge 6–9 forces the nonedge 7–8. -/
theorem extra_from_normalized (a b c : R)
    (edge69 : point6 b c ⬝ᵥ point9 a b c = 0) :
    point7 a b ⬝ᵥ point8 a c = 0 := by
  simp only [point9, point6, point3, point4, point7, point8, point0, point1,
    point2, axis10, axis11, cross_apply, vec3_dotProduct, cons_val_zero,
    cons_val_one, vec3_at_two] at edge69 ⊢
  linear_combination edge69

#print axioms extra_from_normalized

end IrrationalOrthogonalityMinimum
