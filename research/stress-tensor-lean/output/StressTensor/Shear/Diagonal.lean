module

public import StressTensor.Shear.Projection

/-! The diagonal difference T₀₀ − T₁₁ belongs to the tilted character. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Character on a bulk reading, in the frame rotated by π/4. -/
structure LocalDiagonal (x : Ambient μ) : Prop where
  even : spinLp hμ x = x
  first : reflectLp hμ (axis 0 + axis 1) x = -x
  second : reflectLp hμ (axis 0 - axis 1) x = -x
  third : reflectLp hμ (axis 2) x = x
  swap : reflectLp hμ (axis 1) x = x

end StressTensor.Shear
end
