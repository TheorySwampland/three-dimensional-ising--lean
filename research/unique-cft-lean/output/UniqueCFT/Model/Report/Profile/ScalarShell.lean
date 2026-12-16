module

public import UniqueCFT.Model.Report.Profile.ScalarKernel
public import UniqueCFT.Model.Report.Profile.FrameMotion
public import UniqueCFT.Model.Report.Null.PairMotion

/-! Scalar vectors are fixed by every generating motion. A full
energy-three frame vector in the scalar sector can be recovered
from its projected reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Null
open _root_.UniqueCFT.Radial (scalarLevel)
open scoped Classical TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (B : Type) [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

local notation "W" => B ⊗[ℝ] (scalarLevel hμ hcf)
local notation "E" => Frame B hμ hcf 3

theorem scalarIn_motion (y : W) (g : Generator) :
    Frame.motion g (scalarIn B hμ hcf y) = scalarIn B hμ hcf y := by
  apply (Frame.coord B hμ hcf 3).injective
  rw [Frame.coord_motion,scalarIn_apply,LinearEquiv.apply_symm_apply]
  exact PairMarker.included_fixed hμ hcf g y

theorem scalar_shell (x : E)
    (hx : levelInclude hμ hcf B 3 (levelProject hμ hcf B 3 (Frame.coord B hμ hcf 3 x)) =
      Frame.coord B hμ hcf 3 x) :
    scalarIn B hμ hcf (scalarOut B hμ hcf x) = x := by
  rw [scalarIn_apply,scalarOut_apply,hx,LinearEquiv.symm_apply_apply]

theorem scalar_project (y : W) : scalarOut B hμ hcf (scalarIn B hμ hcf y) = y := by
  rw [scalarOut_apply,scalarIn_apply,LinearEquiv.apply_symm_apply,levelProject_include]

end UniqueCFT.Report.Profile
end
