module

public import StressTensor.Affine.Grid
public import UniqueCFT.Observation.Entropy.Sum

/-! A common microscopic scale with two arbitrary truncation widths.
The bound is for the noise-averaged spin reading before multiplication
by the inverse cell volume. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound)

def Tail (ν : CriticalState) (A : Tensor) : Prop :=
  ∀ N : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s : ℕ in atTop, Odd s →
    ∀ M M' : ℝ, 4 ≤ M → M ≤ M' →
      L2Bound ν.val.toMeasure
        (fun σ => affineIncrement ν s M' A σ - affineIncrement ν s M A σ)
        (B * M ^ (-(N:ℝ)))

end StressTensor.Affine.Locality
end
