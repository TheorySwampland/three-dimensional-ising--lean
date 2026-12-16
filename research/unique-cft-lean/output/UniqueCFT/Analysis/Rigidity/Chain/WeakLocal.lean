module

public import UniqueCFT.Analysis.Rigidity.Chain.Radius

/-! Arbitrarily accurate one-form primitives on shrinking neighborhoods.
The vector residual and the one-form may already incorporate a
translation to a nearby fixed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def WeakLocal (f : E → E) (ω : Form E) : Prop :=
  ∀ ε > (0:ℝ), ∃ S ∈ 𝓝 (0:E), ∃ H C, C ≤ ε ∧ WeakPrimitive S (fun x => ‖f x‖) ω H C

end UniqueCFT.Rigidity.Chain
end
