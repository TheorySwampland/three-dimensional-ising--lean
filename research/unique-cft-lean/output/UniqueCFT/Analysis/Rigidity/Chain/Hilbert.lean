module

public import UniqueCFT.Analysis.Rigidity.Chain.Step
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Euclidean coordinates for the simultaneous velocity problem.
The residual uses these same coordinates in its range, so its squared
length is analytic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HilbertStep (S : Set E) (f : E → E) : Prop :=
  ∃ e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ≃L[ℝ] E, ∃ C > (0:ℝ),
    Step (e ⁻¹' S) (fun x => ‖e.symm (f (e x))‖) C

end UniqueCFT.Rigidity.Chain
end
