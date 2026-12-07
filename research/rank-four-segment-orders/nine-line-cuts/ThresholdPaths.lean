import Mathlib.Data.EReal.Basic

namespace RankFourThresholdPaths

abbrev Patch := ℝ → ℝ → Prop

noncomputable def transfer (patch : Patch) (bound : EReal) : EReal :=
  sInf {out | ∃ y x : ℝ, bound < (y : EReal) ∧ patch y x ∧ out = (x : EReal)}

theorem transfer_lt (patch : Patch) (bound target : EReal) :
    transfer patch bound < target ↔
      ∃ y x : ℝ, bound < (y : EReal) ∧ patch y x ∧ (x : EReal) < target := by
  rw [transfer, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨y, x, hy, hp, rfl⟩, hout⟩
    exact ⟨y, x, hy, hp, hout⟩
  · rintro ⟨y, x, hy, hp, hx⟩
    exact ⟨(x : EReal), ⟨y, x, hy, hp, rfl⟩, hx⟩

def feasible : List Patch → EReal → EReal → Prop
  | [], start, finish => start < finish
  | patch :: rest, start, finish =>
      ∃ y x : ℝ, start < (y : EReal) ∧ patch y x ∧ feasible rest x finish

theorem feasible_cons (patch : Patch) (rest : List Patch) (start finish : EReal) :
    feasible (patch :: rest) start finish ↔ feasible rest (transfer patch start) finish := by
  cases rest with
  | nil =>
      simp only [feasible]
      exact (transfer_lt patch start finish).symm
  | cons next rest =>
      simp only [feasible]
      constructor
      · rintro ⟨y, x, hstart, hpatch, z, w, hz, hnext, hw⟩
        exact ⟨z, w, (transfer_lt patch start z).mpr ⟨y, x, hstart, hpatch, hz⟩, hnext, hw⟩
      · rintro ⟨z, w, hz, hnext, hw⟩
        obtain ⟨y, x, hstart, hpatch, hx⟩ := (transfer_lt patch start z).mp hz
        exact ⟨y, x, hstart, hpatch, z, w, hx, hnext, hw⟩

theorem feasible_iff_fold (patches : List Patch) (start finish : EReal) :
    feasible patches start finish ↔
      patches.foldl (fun input patch => transfer patch input) start < finish := by
  induction patches generalizing start with
  | nil => rfl
  | cons patch rest ih =>
      rw [feasible_cons, List.foldl_cons, ih]

theorem transfer_monotone (patch : Patch) : Monotone (transfer patch) := by
  intro a b hab
  apply sInf_le_sInf
  rintro _ ⟨y, x, hy, hpatch, hx⟩
  exact ⟨y, x, lt_of_le_of_lt hab hy, hpatch, hx⟩

theorem same_direction_elimination {α : Type*} [LinearOrder α]
    (domain first second : α → Prop)
    (up₁ : ∀ {a b}, a ≤ b → first a → first b)
    (up₂ : ∀ {a b}, a ≤ b → second a → second b) :
    (∃ t, domain t ∧ first t ∧ second t) ↔
      (∃ t, domain t ∧ first t) ∧ (∃ t, domain t ∧ second t) := by
  constructor
  · rintro ⟨t, ht, h₁, h₂⟩
    exact ⟨⟨t, ht, h₁⟩, ⟨t, ht, h₂⟩⟩
  · rintro ⟨⟨a, ha, h₁⟩, ⟨b, hb, h₂⟩⟩
    rcases le_total a b with hab | hba
    · exact ⟨b, hb, up₁ hab h₁, h₂⟩
    · exact ⟨a, ha, h₁, up₂ hba h₂⟩

end RankFourThresholdPaths
