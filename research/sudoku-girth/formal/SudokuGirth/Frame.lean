import SudokuGirth.Board
import SudokuGirth.Gadgets

/-! Transferring a precoloring through a fixed factorization of the complement.
The frame records the elementary consequences of the fixed matchings used in
the paper; it does not assert Hall's theorem or implement matching search. -/

namespace SudokuGirth

structure GraphFrame (A : Type*) where
  edge : A → A → Prop
  palette : Color ↪ A
  pin : A → A → Option Color
  fixed : A → A → A
  fixed_outside : ∀ r c, ¬ edge r c → fixed r c ∉ Set.range palette
  fixed_row_injective : ∀ r c d, ¬ edge r c → ¬ edge r d → fixed r c = fixed r d → c = d
  fixed_col_injective : ∀ c r t, ¬ edge r c → ¬ edge t c → fixed r c = fixed t c → r = t
  covers_row : ∀ r a, a ∉ Set.range palette → ∃ c, ¬ edge r c ∧ fixed r c = a

namespace GraphFrame

variable {A : Type*} (F : GraphFrame A)

abbrev Site := {p : A × A // F.edge p.1 p.2}

def Proper (colors : F.Site → Color) : Prop :=
  (∀ s t, s.val.1 = t.val.1 → colors s = colors t → s = t) ∧
  (∀ s t, s.val.2 = t.val.2 → colors s = colors t → s = t) ∧
  (∀ s k, F.pin s.val.1 s.val.2 = some k → colors s = k)

noncomputable def latinClues : PartialLatin A := by
  classical
  exact fun r c => if F.edge r c then (F.pin r c).map F.palette else some (F.fixed r c)

noncomputable def fill (colors : F.Site → Color) : Latin A := by
  classical
  exact fun r c => if h : F.edge r c then F.palette (colors ⟨(r,c), h⟩) else F.fixed r c

theorem fill_isLatin (colors : F.Site → Color) (valid : F.Proper colors) :
    IsLatin (F.fill colors) := by
  classical
  constructor
  · intro r c d he
    by_cases hc : F.edge r c <;> by_cases hd : F.edge r d <;> simp [fill, hc, hd] at he
    · have h := valid.1 ⟨(r,c),hc⟩ ⟨(r,d),hd⟩ rfl he
      exact congrArg (fun x : F.Site => x.val.2) h
    · exact (F.fixed_outside _ _ hd ⟨_, he⟩).elim
    · exact (F.fixed_outside _ _ hc ⟨_, he.symm⟩).elim
    · exact F.fixed_row_injective _ _ _ hc hd he
  · intro c r t he
    by_cases hr : F.edge r c <;> by_cases ht : F.edge t c <;> simp [fill, hr, ht] at he
    · have h := valid.2.1 ⟨(r,c),hr⟩ ⟨(t,c),ht⟩ rfl he
      exact congrArg (fun x : F.Site => x.val.1) h
    · exact (F.fixed_outside _ _ ht ⟨_, he⟩).elim
    · exact (F.fixed_outside _ _ hr ⟨_, he.symm⟩).elim
    · exact F.fixed_col_injective _ _ _ hr ht he

theorem fill_keeps_pins (colors : F.Site → Color) (valid : F.Proper colors)
    (r c d : A) (clue : F.latinClues r c = some d) : F.fill colors r c = d := by
  classical
  by_cases on : F.edge r c
  · cases hp : F.pin r c with
    | none => simp [latinClues, on, hp] at clue
    | some k =>
      simp [latinClues, on, hp] at clue
      simpa [fill, on, valid.2.2 ⟨(r,c),on⟩ k hp] using clue
  · simpa [latinClues, fill, on] using clue

theorem palette_exhaustion (L : LatinCompletions F.latinClues) (s : F.Site) :
    L.val s.val.1 s.val.2 ∈ Set.range F.palette := by
  classical
  by_contra outside
  obtain ⟨c, off, same⟩ := F.covers_row s.val.1 _ outside
  have fixed := L.property.2 s.val.1 c (F.fixed s.val.1 c) (by simp [latinClues, off])
  have eq := L.property.1.1 s.val.1 (fixed.trans same)
  exact off (eq.symm ▸ s.property)

noncomputable def read (L : LatinCompletions F.latinClues) (s : F.Site) : Color :=
  Classical.choose (F.palette_exhaustion L s)

theorem read_spec (L : LatinCompletions F.latinClues) (s : F.Site) :
    F.palette (F.read L s) = L.val s.val.1 s.val.2 := Classical.choose_spec (F.palette_exhaustion L s)

theorem read_isProper (L : LatinCompletions F.latinClues) : F.Proper (F.read L) := by
  classical
  constructor
  · intro s t row color
    have he : L.val s.val.1 s.val.2 = L.val t.val.1 t.val.2 := by
      rw [← F.read_spec L s, ← F.read_spec L t, color]
    have hc := L.property.1.1 s.val.1 (by simpa [row] using he)
    exact Subtype.ext (Prod.ext row hc)
  constructor
  · intro s t col color
    have he : L.val s.val.1 s.val.2 = L.val t.val.1 t.val.2 := by
      rw [← F.read_spec L s, ← F.read_spec L t, color]
    have hr := L.property.1.2 s.val.2 (by simpa [col] using he)
    exact Subtype.ext (Prod.ext hr col)
  · intro s k hp
    apply F.palette.injective
    rw [F.read_spec]
    exact L.property.2 _ _ _ (by simp [latinClues, s.property, hp])

noncomputable def frameEquiv : {colors : F.Site → Color // F.Proper colors} ≃
    LatinCompletions F.latinClues where
  toFun coloring := ⟨F.fill coloring.val, F.fill_isLatin coloring.val coloring.property,
    F.fill_keeps_pins coloring.val coloring.property⟩
  invFun L := ⟨F.read L, F.read_isProper L⟩
  left_inv coloring := by
    classical
    apply Subtype.ext
    funext s
    apply F.palette.injective
    change F.palette (F.read _ s) = F.palette (coloring.val s)
    rw [F.read_spec]
    change F.fill coloring.val s.val.1 s.val.2 = _
    simp [fill, s.property]
  right_inv L := by
    classical
    apply Subtype.ext
    funext r c
    change F.fill (F.read L) r c = L.val r c
    by_cases on : F.edge r c
    · simpa [fill, on] using F.read_spec L ⟨(r,c),on⟩
    · simpa [fill, on] using (L.property.2 r c _ (by simp [latinClues, on])).symm

theorem raw_choice_palette (r c d : A) (h : RawLatinChoice F.latinClues r c d) : d ∈ Set.range F.palette := by
  classical
  by_contra hn
  obtain ⟨c', off, fixed⟩ := F.covers_row r d hn
  exact h.2.1 c' (by simp [latinClues, off, fixed])

theorem latinClues_palette_iff (r c : A) (k : Color) :
    F.latinClues r c = some (F.palette k) ↔ F.edge r c ∧ F.pin r c = some k := by
  classical
  by_cases on : F.edge r c
  · cases hp : F.pin r c <;> simp [latinClues, on, hp]
  · have notEqual : F.fixed r c ≠ F.palette k :=
      fun e => F.fixed_outside r c on ⟨k, e.symm⟩
    simp [latinClues, on, notEqual]

theorem latinClues_blank_iff (r c : A) :
    F.latinClues r c = none ↔ F.edge r c ∧ F.pin r c = none := by
  classical
  by_cases on : F.edge r c <;> simp [latinClues, on]

def Available (r c : A) (k : Color) : Prop :=
  F.edge r c ∧ F.pin r c = none ∧
  (∀ j, F.edge r j → F.pin r j ≠ some k) ∧
  (∀ i, F.edge i c → F.pin i c ≠ some k)

theorem palette_availability (r c : A) (k : Color) :
    RawLatinChoice F.latinClues r c (F.palette k) ↔ F.Available r c k := by
  constructor
  · rintro ⟨blank, row, col⟩
    obtain ⟨on, hp⟩ := (F.latinClues_blank_iff r c).mp blank
    refine ⟨on, hp, ?_, ?_⟩
    · intro j hj pin
      exact row j ((F.latinClues_palette_iff r j k).mpr ⟨hj,pin⟩)
    · intro i hi pin
      exact col i ((F.latinClues_palette_iff i c k).mpr ⟨hi,pin⟩)
  · rintro ⟨on, hp, row, col⟩
    refine ⟨(F.latinClues_blank_iff r c).mpr ⟨on,hp⟩, ?_, ?_⟩
    · intro j h
      obtain ⟨hj,pin⟩ := (F.latinClues_palette_iff r j k).mp h
      exact row j hj pin
    · intro i h
      obtain ⟨hi,pin⟩ := (F.latinClues_palette_iff i c k).mp h
      exact col i hi pin

theorem native_available_iff [AddCommGroup A] [DecidableEq A] (r c lo hi : A) :
    RawChoice (nativeClues F.latinClues) (0,r) (c,0) (lo,hi) ↔
      lo = 0 ∧ ∃ k, hi = F.palette k ∧ F.Available r c k := by
  rw [raw_choices_correspond]
  constructor
  · rintro ⟨zero, h⟩
    obtain ⟨k, eq⟩ := F.raw_choice_palette r c hi h
    exact ⟨zero, k, eq.symm, (F.palette_availability r c k).mp (eq.symm ▸ h)⟩
  · rintro ⟨zero, k, rfl, available⟩
    exact ⟨zero, (F.palette_availability r c k).mpr available⟩

noncomputable def nativeCompletionEquiv [AddCommGroup A] [DecidableEq A] :
    {colors : F.Site → Color // F.Proper colors} ≃ SudokuCompletions F.latinClues :=
  F.frameEquiv.trans (embeddingEquiv F.latinClues)

end GraphFrame

end SudokuGirth
