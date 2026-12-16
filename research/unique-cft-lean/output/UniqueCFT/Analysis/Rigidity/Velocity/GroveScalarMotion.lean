module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.GrovePoints
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveTerminal

/-! Scalar terminal tests on arbitrary finite displacements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ}

theorem motion (hF : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hn : ∀ x, 0 ≤ F x) :
    ∃ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∃ R > (0:ℝ),
      Motion (closedBall 0 R) (terminal F C) C D := by
  apply motion_of_sample (terminal F)
  intro N
  obtain ⟨C,hC,R,hR,h⟩ := ball_sample hF hz hn N
  refine ⟨C,hC,R,hR,?_⟩
  intro ι _ p hp s hs
  obtain ⟨V,hV,he⟩ := h p hp s hs
  exact ⟨V,fun i hi => ⟨(terminal_test F C _ _).mpr (hV i hi).1,(hV i hi).2⟩,he⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
