module

public import UniqueCFT.Analysis.Rigidity.Chain.Relax
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean coordinates for a simultaneous step with slowly growing edges.
The residual uses these same coordinates in its range, so its squared
length is analytic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def MildHilbertStep (S : Set E) (f : E → E) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E, ∃ C > (0:ℝ),
    MildStep (e ⁻¹' S) (fun x => ‖e.symm (f (e x))‖) C

end UniqueCFT.Rigidity.Chain
end
