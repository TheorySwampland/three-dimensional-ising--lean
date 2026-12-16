module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveMotion
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVector
public import UniqueCFT.Analysis.Rigidity.Velocity.GroveVectorTerminal

/-! In the vector case the same motion controls the logarithmic
derivative of the squared norm and every derivative component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} {η : ℝ}

theorem vector_motion (hf : AnalyticAt ℝ f 0) (hz : f 0 = 0) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∃ R > (0:ℝ),
      Motion (closedBall 0 R) (vectorTerminal f C η) C D := by
  apply motion_of_sample (fun C => vectorTerminal f C η)
  intro N
  obtain ⟨C,hC,R,hR,h⟩ := vector_sample hf hz hη N
  refine ⟨C,hC,R,hR,?_⟩
  intro ι _ p hp s hs
  obtain ⟨V,hV,he⟩ := h p hp s hs
  refine ⟨V,fun i hi => ?_,he⟩
  obtain ⟨hl,hd,hb⟩ := hV i hi
  exact ⟨(vectorTerminal_iff f C η _ _).mpr ⟨hl,hd⟩,hb⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
