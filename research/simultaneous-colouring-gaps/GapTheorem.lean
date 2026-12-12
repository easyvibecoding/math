import GapBase
import GapArithmetic
import GapSeparation
import SimultaneousGaps

namespace SimultaneousGaps

/-- Both successive gaps exceed k on the same finite connected graph. -/
theorem unbounded (k : ℕ) :
    ∃ (W : Type) (G : SimpleGraph W) (l a c : ℕ),
      Finite W ∧ G.Connected ∧ IsThreshold (Sep G) l ∧
      IsThreshold (Good true G) a ∧ IsThreshold (Good false G) c ∧
      l + k < a ∧ a + k < c := by
  classical
  obtain ⟨d, s, hd, hs, hpd, h2, hbound⟩ := parameters k
  letI : NeZero d := ⟨hd.ne'⟩
  have res : Avoids (secondBase d) d := avoid_of_degree (secondBase d) hd
    (fun v => (SimpleGraph.degree_le_maxDegree _ v).trans (secondBase_maxDegree d))
  obtain ⟨conn, sep, a, c, ha, hc, gap₁, gap₂⟩ :=
    gap_of_estimates (F := (⊥ : SimpleGraph (Fin d))) (H := secondBase d)
      (I := Fin ((d + (s + k)) ^ d)) (k := k) hd hs (by simp)
      (secondBase_not_adapt (Nat.succ_pos k) hpd) (secondBase_good h2)
      (secondBase_bad (by omega : 0 < s + k) hbound) res
  exact ⟨_, _, _, a, c, inferInstance, conn, sep, ha, hc, gap₁, gap₂⟩

end SimultaneousGaps
