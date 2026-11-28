import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-! A clue-preserving Latin-to-Sudoku embedding in product coordinates. -/

namespace SudokuGirth

abbrev Latin (A : Type*) := A → A → A
abbrev PartialLatin (A : Type*) := A → A → Option A
abbrev Board (A : Type*) := A × A → A × A → A × A
abbrev PartialBoard (A : Type*) := A × A → A × A → Option (A × A)

variable {A : Type*}

def IsLatin (L : Latin A) : Prop :=
  (∀ a, Function.Injective (L a)) ∧ (∀ b, Function.Injective (fun a => L a b))

def IsSudoku (S : Board A) : Prop :=
  (∀ r, Function.Injective (S r)) ∧
  (∀ c, Function.Injective (fun r => S r c)) ∧
  (∀ a b, Function.Injective (fun p : A × A => S (a, p.1) (b, p.2)))

section Embedding

variable [AddCommGroup A] [DecidableEq A]

def designated (r c : A × A) : Prop := r.1 = 0 ∧ c.2 = 0

instance (r c : A × A) : Decidable (designated r c) :=
  inferInstanceAs (Decidable (r.1 = 0 ∧ c.2 = 0))

def base (r c : A × A) : A × A := (r.1 + c.2, r.2 + c.1)

def embed (L : Latin A) : Board A := fun r c =>
  if designated r c then (0, L r.2 c.1) else base r c

@[simp] theorem embed_designated (L : Latin A) (a b : A) :
    embed L (0, a) (b, 0) = (0, L a b) := by
  simp [embed, designated]

@[simp] theorem embed_low (L : Latin A) (r c : A × A) :
    (embed L r c).1 = r.1 + c.2 := by
  unfold embed
  split
  next h => simp [h.1, h.2]
  next _ => rfl

theorem embed_valid {L : Latin A} (hL : IsLatin L) : IsSudoku (embed L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r c d h
    have low := congrArg Prod.fst h
    simp only [embed_low] at low
    have hcd : c.2 = d.2 := add_left_cancel low
    have hd : designated r c ↔ designated r d := by simp [designated, hcd]
    have high := congrArg Prod.snd h
    refine Prod.ext ?_ hcd
    by_cases hc : designated r c
    · exact hL.1 r.2 (by simpa [embed, hc, hd.mp hc] using high)
    · have hh : r.2 + c.1 = r.2 + d.1 := by simpa [embed, base, hc, mt hd.mpr hc] using high
      exact add_left_cancel hh
  · intro c r t h
    have low := congrArg Prod.fst h
    simp only [embed_low] at low
    have hrt : r.1 = t.1 := add_right_cancel low
    have ht : designated r c ↔ designated t c := by simp [designated, hrt]
    have high := congrArg Prod.snd h
    refine Prod.ext hrt ?_
    by_cases hr : designated r c
    · exact hL.2 c.1 (by simpa [embed, hr, ht.mp hr] using high)
    · have hh : r.2 + c.1 = t.2 + c.1 := by simpa [embed, base, hr, mt ht.mpr hr] using high
      exact add_right_cancel hh
  · intro a b p q h
    have low := congrArg Prod.fst h
    simp only [embed_low] at low
    have hpq : p.2 = q.2 := add_left_cancel low
    have hq : designated (a, p.1) (b, p.2) ↔ designated (a, q.1) (b, q.2) := by
      simp [designated, hpq]
    have high := congrArg Prod.snd h
    refine Prod.ext ?_ hpq
    by_cases hp : designated (a, p.1) (b, p.2)
    · exact hL.2 b (by simpa [embed, hp, hq.mp hp] using high)
    · have hh : p.1 + b = q.1 + b := by simpa [embed, base, hp, mt hq.mpr hp] using high
      exact add_right_cancel hh

def KeepsOffSlots (S : Board A) : Prop :=
  ∀ r c, ¬ designated r c → S r c = base r c

def readSlots (S : Board A) : Latin A := fun a b => (S (0, a) (b, 0)).2

omit [DecidableEq A] in
theorem slots_have_low_zero {S : Board A} (valid : IsSudoku S)
    (off : KeepsOffSlots S) (a b : A) : (S (0, a) (b, 0)).1 = 0 := by
  let value := S (0, a) (b, 0)
  change value.1 = 0
  by_contra hn
  let c : A × A := (value.2 - a, value.1)
  have hc : ¬ designated (0, a) c := by simpa [designated, c] using hn
  have eq : S (0, a) c = value := by
    rw [off _ _ hc]
    apply Prod.ext
    · simp [base, c]
    · change a + (value.2 - a) = value.2
      abel
  have eqCol : c = (b, 0) := valid.1 _ eq
  exact hn (congrArg Prod.snd eqCol)

omit [DecidableEq A] in
theorem readSlots_valid {S : Board A} (valid : IsSudoku S) (off : KeepsOffSlots S) :
    IsLatin (readSlots S) := by
  constructor
  · intro a b c h
    have he : (b, (0 : A)) = (c, 0) := valid.1 (0, a) (Prod.ext
      ((slots_have_low_zero valid off a b).trans (slots_have_low_zero valid off a c).symm) h)
    exact congrArg Prod.fst he
  · intro b a c h
    have he : ((0 : A), a) = (0, c) := valid.2.1 (b, 0) (Prod.ext
      ((slots_have_low_zero valid off a b).trans (slots_have_low_zero valid off c b).symm) h)
    exact congrArg Prod.snd he

theorem embed_readSlots {S : Board A} (valid : IsSudoku S) (off : KeepsOffSlots S) :
    embed (readSlots S) = S := by
  funext r c
  rcases r with ⟨a, i⟩
  rcases c with ⟨b, j⟩
  by_cases hs : designated (a, i) (b, j)
  · obtain ⟨ha, hj⟩ := hs
    change a = 0 at ha
    change j = 0 at hj
    subst a
    subst j
    rw [embed_designated]
    exact Prod.ext (slots_have_low_zero valid off i b).symm rfl
  · rw [embed, if_neg hs, off _ _ hs]

def LatinCompletions (P : PartialLatin A) :=
  {L : Latin A // IsLatin L ∧ ∀ a b d, P a b = some d → L a b = d}

def SudokuCompletions (P : PartialLatin A) :=
  {S : Board A // IsSudoku S ∧ KeepsOffSlots S ∧
    ∀ a b d, P a b = some d → S (0, a) (b, 0) = (0, d)}

def embeddingEquiv (P : PartialLatin A) : LatinCompletions P ≃ SudokuCompletions P where
  toFun L := ⟨embed L.val, embed_valid L.property.1,
    fun r c h => if_neg h, fun a b d h => by rw [embed_designated, L.property.2 a b d h]⟩
  invFun S := ⟨readSlots S.val, readSlots_valid S.property.1 S.property.2.1,
    fun a b d h => congrArg Prod.snd (S.property.2.2 a b d h)⟩
  left_inv L := Subtype.ext (by funext a b; simp [readSlots])
  right_inv S := Subtype.ext (embed_readSlots S.property.1 S.property.2.1)

def nativeClues (P : PartialLatin A) : PartialBoard A := fun r c =>
  if designated r c then (P r.2 c.1).map (fun d => (0,d)) else some (base r c)

@[simp] theorem nativeClues_slot (P : PartialLatin A) (a b : A) :
    nativeClues P (0, a) (b, 0) = (P a b).map (fun d => (0,d)) := by
  simp [nativeClues, designated]

theorem native_blank_is_designated {P : PartialLatin A} {r c : A × A}
    (h : nativeClues P r c = none) : designated r c := by
  by_contra off
  simp [nativeClues, off] at h

theorem box_column_blank_scope (P : PartialLatin A) (j : A) :
    {x : (A × A) × (A × A) | nativeClues P x.1 x.2 = none ∧ x.1.1 = 0 ∧ x.2.1 = j} =
    {x : (A × A) × (A × A) | nativeClues P x.1 x.2 = none ∧ x.2 = (j,0)} := by
  funext x
  apply propext
  constructor
  · rintro ⟨blank, _, col⟩
    exact ⟨blank, Prod.ext col (native_blank_is_designated blank).2⟩
  · rintro ⟨blank, col⟩
    exact ⟨blank, (native_blank_is_designated blank).1, congrArg Prod.fst col⟩

theorem native_clue_low {P : PartialLatin A} {r c : A × A} {lo hi : A}
    (h : nativeClues P r c = some (lo, hi)) : lo = r.1 + c.2 := by
  unfold nativeClues at h
  split at h
  next hs =>
    cases he : P r.2 c.1 with
    | none => simp [he] at h
    | some d => simp [he, hs.1, hs.2] at h ⊢; exact h.1.symm
  next _ =>
    exact (congrArg Prod.fst (Option.some.inj h)).symm

def RawChoice (P : PartialBoard A) (r c val : A × A) : Prop :=
  P r c = none ∧ (∀ s, P r s ≠ some val) ∧ (∀ t, P t c ≠ some val) ∧
    (∀ i j, P (r.1, i) (c.1, j) ≠ some val)

def RawLatinChoice (P : PartialLatin A) (a b d : A) : Prop :=
  P a b = none ∧ (∀ j, P a j ≠ some d) ∧ (∀ i, P i b ≠ some d)

theorem raw_choices_correspond (P : PartialLatin A) (a b lo hi : A) :
    RawChoice (nativeClues P) (0,a) (b,0) (lo,hi) ↔ lo = 0 ∧ RawLatinChoice P a b hi := by
  constructor
  · rintro ⟨empty, row, col, _⟩
    have hlo : lo = 0 := by
      by_contra hlo
      have cn : ¬ designated (0, a) (hi - a, lo) := by simp [designated, hlo]
      apply row (hi - a, lo)
      rw [nativeClues, if_neg cn]
      congr 1
      apply Prod.ext
      · simp [base]
      · change a + (hi - a) = hi
        abel
    subst lo
    refine ⟨rfl, ?_, ?_, ?_⟩
    · cases he : P a b <;> simp [he] at empty ⊢
    · intro j e
      exact row (j,0) (by simp [e])
    · intro i e
      exact col (0,i) (by simp [e])
  · rintro ⟨rfl, empty, row, col⟩
    refine ⟨by simp [empty], ?_, ?_, ?_⟩
    · rintro ⟨j,k⟩ e
      have hk : k = 0 := by simpa using (native_clue_low e).symm
      subst k
      exact row j (by cases h : P a j <;> simp [h] at e ⊢; simp [e])
    · rintro ⟨i,k⟩ e
      have hi0 : i = 0 := by simpa using (native_clue_low e).symm
      subst i
      exact col k (by cases h : P k b <;> simp [h] at e ⊢; simp [e])
    · intro i j e
      have hj : j = 0 := by simpa using (native_clue_low e).symm
      subst j
      exact col i (by cases h : P i b <;> simp [h] at e ⊢; simp [e])

def ExtendsClues (P : PartialBoard A) (S : Board A) : Prop :=
  ∀ r c value, P r c = some value → S r c = value

theorem literal_clues (P : PartialLatin A) (S : Board A) :
    ExtendsClues (nativeClues P) S ↔ KeepsOffSlots S ∧
      ∀ a b d, P a b = some d → S (0,a) (b,0) = (0,d) := by
  constructor
  · intro h
    exact ⟨fun r c ne => h r c _ (if_neg ne), fun a b d hf => h _ _ _ (by simp [hf])⟩
  · rintro ⟨off, on⟩ ⟨r,i⟩ ⟨c,j⟩ v h
    by_cases hs : designated (r,i) (c,j)
    · obtain ⟨hr, hj⟩ := hs
      change r = 0 at hr
      change j = 0 at hj
      subst r
      subst j
      rw [nativeClues_slot] at h
      cases he : P i c with
      | none => simp [he] at h
      | some d =>
        simp [he] at h
        rw [← h]
        exact on i c d he
    · rw [nativeClues, if_neg hs] at h
      exact (off _ _ hs).trans (Option.some.inj h)

end Embedding

end SudokuGirth
