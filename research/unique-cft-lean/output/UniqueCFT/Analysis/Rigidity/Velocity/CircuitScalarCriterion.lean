module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMonotone
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitScalarThreshold
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitThresholdCriterion
import Mathlib.Tactic.Positivity

/-! Convert coordinate-wise monotonicity of a sparse current into
the uniform packet criterion. Neither the frame nor its ordering
has to agree across packets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem MonotoneWorkCurrent.threshold (h : MonotoneWorkCurrent E) :
    ThresholdCurrent E := by
  obtain ⟨N,B,hB,h⟩ := h
  refine ⟨N,B,hB,(Fintype.card (Fin (Module.finrank ℝ E)):ℝ)*(N:ℝ)^2,by positivity,?_⟩
  intro F p l b a n hl hℓ J
  obtain ⟨m,u,hu,hs,hc,hn,hk,hp⟩ := h F p l b a n hl hℓ
  refine ⟨m,u,hu,hs,hc,hn,hk,fun j => ?_⟩
  obtain ⟨X,hX⟩ := hp j
  exact hX.threshold (hn j) (hc j)

theorem MonotoneWorkCurrent.criterion (h : MonotoneWorkCurrent E) : Criterion E :=
  h.threshold.criterion

end UniqueCFT.Rigidity.Velocity.Circuit
end
