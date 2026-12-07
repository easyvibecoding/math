import Mathlib

namespace RankFourFixedFree

theorem signedLocalizationRadius (rho K M : ℝ) (hM : 0 < M) (hK : 0 < K)
    (bound : M ≤ K * (rho * M)) : 1 / K ≤ rho := by
  apply (div_le_iff₀ hK).2
  have hb : M * 1 ≤ M * (rho * K) := by
    calc
      M * 1 = M := mul_one M
      _ ≤ K * (rho * M) := bound
      _ = M * (rho * K) := by ring
  exact le_of_mul_le_mul_left hb hM

theorem fourSupportRows (mA mB mC mD bA bB bC bD : ℝ) :
    let rAB := -2*(mA-mB)+(bA-bB)
    let rAC := 2*(mA-mC)+(bA-bC)
    let rBC := 2*(mB-mC)+(bB-bC)
    let rBD := 2*(mB-mD)+(bB-bD)
    let rCD := -(mC-mD)+(bC-bD)
    (bB-bA)+(bD-bA)/2+(bB-bC)/2+(bD-bC) =
      -3/4*rAB-3/4*rAC+5/4*rBC-rBD/2-rCD ∧
    mA-mB = -rAB/4+rAC/4-rBC/4 ∧
    mA-mC = rAC/2-rBC/6+rBD/6+rCD/3+(bD-bA)/2 ∧
    mB-mC = rAB/4+rAC/4+rBC/12+rBD/6+rCD/3+(bD-bA)/2 ∧
    mB-mD = rAB/4+rAC/4-rBC/4+rBD/2+(bD-bA)/2 ∧
    mC-mD = -rBC/3+rBD/3-rCD/3 := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem fourSupportSlopeBound (mA mB mC mD bA bB bC bD T : ℝ)
    (hAB : |-2*(mA-mB)+(bA-bB)| ≤ T)
    (hAC : |2*(mA-mC)+(bA-bC)| ≤ T)
    (hBC : |2*(mB-mC)+(bB-bC)| ≤ T)
    (hBD : |2*(mB-mD)+(bB-bD)| ≤ T)
    (hCD : |-(mC-mD)+(bC-bD)| ≤ T)
    (h1 : 0 < bB-bA) (h2 : 0 < bD-bA)
    (h3 : 0 < bB-bC) (h4 : 0 < bD-bC) :
    |mA-mB| ≤ (11/2)*T ∧ |mA-mC| ≤ (11/2)*T ∧
    |mB-mC| ≤ (11/2)*T ∧ |mB-mD| ≤ (11/2)*T ∧
    |mC-mD| ≤ (11/2)*T := by
  have boundedT := le_trans (abs_nonneg _) hAB
  obtain ⟨dual, row1, row2, row3, row4, row5⟩ := fourSupportRows mA mB mC mD bA bB bC bD
  obtain ⟨lAB,uAB⟩ := abs_le.mp hAB
  obtain ⟨lAC,uAC⟩ := abs_le.mp hAC
  obtain ⟨lBC,uBC⟩ := abs_le.mp hBC
  obtain ⟨lBD,uBD⟩ := abs_le.mp hBD
  obtain ⟨lCD,uCD⟩ := abs_le.mp hCD
  have p : (bD-bA)/2 ≤ 17/4*T := by
    linarith only [dual,h1,h3,h4,lAB,lAC,uBC,lBD,lCD]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩
  all_goals linarith

end RankFourFixedFree
