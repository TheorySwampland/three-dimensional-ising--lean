module

public import StressTensor.Affine.Norm.Interface
import StressTensor.Affine.Norm.Patch
import StressTensor.Affine.Norm.Assembly
import StressTensor.Affine.Collision.Main

/-! Mesh-uniform score bounds for the actual critical-state report.
The derivative always uses the unmasked model. An arbitrary fixed set
of physical input sites may be replaced by pure noise. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open QFTModel.Ising3D

variable (ν : CriticalState) {dmax : ℝ} (hd : 0 < dmax)
include hd

/-- A single Lipschitz patch has bounded root mean square cost. -/
theorem local_bound : LocalBound ν dmax :=
  local_of_patch hd (Collision.weighted_bound.{0} ν dmax hd)

/-- The total cost is at most a fixed multiple of M³ times the
dimensionless size of the velocity on the enlarged cube. -/
theorem global_bound : GlobalBound ν dmax :=
  global_of_local (local_bound ν hd)

/-- Pure translations satisfy the volume estimate for every M ≥ 1. -/
theorem translation_bound : TranslationBound ν dmax :=
  translation_of_global (global_bound ν hd)

end StressTensor.Affine.Norm
end
