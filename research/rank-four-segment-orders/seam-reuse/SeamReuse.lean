import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace RankFourSeamReuse

theorem fiveLineOrder {a₀ a₁ b₀ c₀ c₁ : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : a₁ < a₀) (hb : b₀ < 1)
    (hc₀ : c₀ < 1) (hc₁ : 0 < c₁)
    (extreme₀ : c₀ < 0 ∨ a₀ < c₀)
    (extreme₁ : (a₁ < 0 ∧ c₁ < 0) ∨ (0 < a₁ ∧ 0 < c₁))
    (incidence : c₀ * (b₀ - a₀) = a₀ * (b₀ - 1)) :
    0 < a₁ ∧ a₁ < a₀ ∧ a₀ < 1 := by
  have positive₁ : 0 < a₁ := extreme₁.resolve_left (fun h => (not_lt_of_ge hc₁.le) h.2) |>.1
  refine ⟨positive₁, ha₁, ?_⟩
  by_contra! h
  have hden : b₀ - a₀ < 0 := sub_neg.mpr (hb.trans_le h)
  have hprod : c₀ * (b₀ - a₀) < 0 := by
    rw [incidence]
    exact mul_neg_of_pos_of_neg ha₀ (sub_neg.mpr hb)
  have positive₀ : 0 < c₀ := by
    by_contra! hnonpos
    exact (not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hnonpos hden.le)) hprod
  have hlt := extreme₀.resolve_left (not_lt_of_ge positive₀.le)
  exact (not_lt_of_ge h) (hlt.trans hc₀)

theorem sharedNeighborCap {V : Type*} [DecidableEq V]
    (target other reserved : Finset V)
    (hdisjoint : Disjoint target reserved) (hspare : (other \ reserved).card ≤ 1) :
    (target ∩ other).card ≤ 1 := by
  apply le_trans (Finset.card_le_card ?_) hspare
  intro v hv
  rcases Finset.mem_inter.mp hv with ⟨ht, ho⟩
  exact Finset.mem_sdiff.mpr ⟨ho, fun hr => (Finset.disjoint_left.mp hdisjoint) ht hr⟩

theorem localOrderIffPoleRatio {s q βL βR : ℝ}
    (hq : 0 < q) (hL : 0 < βL) (hR : 0 < βR) :
    s / βR < q / βL ↔ s / q < βR / βL := by
  rw [div_lt_div_iff₀ hR hL, div_lt_div_iff₀ hq hL, mul_comm q βR]

noncomputable def ratio (b d c : ℝ) : ℝ := b * (d-c) / (1-c)

theorem freePoleCounterexample :
    28/135 < (1/4 : ℝ) ∧
    (1/4 : ℝ) / 1 < (28/135 : ℝ) / (4/15) ∧
    9/100 < (2/5 : ℝ) ∧
    ratio (4/5) (5/8) (1/4) = 2/5 ∧
    ratio (9/10) (4/5) (7/9) = 9/100 := by
  norm_num [ratio]

private def oldRows : List (Char × List Char) :=
  [('A',"BHX".toList), ('B',"ACX".toList), ('C',"BDW".toList),
   ('D',"CEW".toList), ('E',"DFY".toList), ('F',"EGY".toList),
   ('G',"FHZ".toList), ('H',"AGZ".toList), ('P',"QXY".toList),
   ('Q',"PXZ".toList), ('R',"SWY".toList), ('S',"RWZ".toList),
   ('W',"CDRS".toList), ('X',"ABPQ".toList), ('Y',"EFPR".toList), ('Z',"GHQS".toList)]

private def choices : List Char → Nat → List (List Char)
  | [], _ => [[]]
  | v :: vs, n =>
    choices vs n ++ match n with
    | 0 => []
    | k+1 => (choices vs k).map (v :: ·)

def hasCapacity (outside : List Char) : Bool :=
  let core := "YEFPR".toList ++ outside
  oldRows.all fun (v, row) =>
    !(core.contains v) ||
      decide (3 ≤ (row.filter core.contains).length + (4 - row.length))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 800000 in
theorem onlySmallCapacityPattern :
    (choices "ABCDGHQSWXZ0123".toList 4).filter hasCapacity = ["GQSZ".toList] := by
  decide

private theorem memChoicesOfSublist {keep pool : List Char} {budget : Nat}
    (hsub : keep.Sublist pool) (hbudget : keep.length ≤ budget) :
    keep ∈ choices pool budget := by
  induction hsub generalizing budget with
  | slnil => simp [choices]
  | cons a _ ih =>
    simp only [choices, List.mem_append]
    exact Or.inl (ih hbudget)
  | cons₂ a _ ih =>
    cases budget with
    | zero => simp at hbudget
    | succ budget =>
      simp only [choices, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ih (Nat.le_of_succ_le_succ hbudget), rfl⟩

theorem capacityPatternOfSublist {outside : List Char}
    (hsub : outside.Sublist "ABCDGHQSWXZ0123".toList) (hsize : outside.length ≤ 4)
    (hcap : hasCapacity outside = true) : outside = "GQSZ".toList := by
  have hm := List.mem_filter.mpr ⟨memChoicesOfSublist hsub hsize, hcap⟩
  rw [onlySmallCapacityPattern] at hm
  simpa using hm

#print axioms fiveLineOrder
#print axioms sharedNeighborCap
#print axioms localOrderIffPoleRatio
#print axioms freePoleCounterexample
#print axioms onlySmallCapacityPattern
#print axioms capacityPatternOfSublist

end RankFourSeamReuse
