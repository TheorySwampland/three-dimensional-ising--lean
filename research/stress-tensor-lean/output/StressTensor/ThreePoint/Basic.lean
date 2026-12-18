module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization

/-! The three-point shape with an undetermined scalar coefficient.
Its normalization is a separate consequence of the Ward identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.ThreePoint

open QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

/-- The same formula and polarization convention as the stress challenge,
with a scalar independent of the three positions and of the polarization. -/
def HasThreePoint (Δ : ℝ) (K : MixedKernel) (c : ℝ) : Prop :=
  ∀ (u x y : Point 2), u ≠ x → u ≠ y → x ≠ y → ∀ A : Tensor,
    K 1 2 ![u] ![x, y] ![A] =
      c * (radius (x - y) ^ (3 - 2 * Δ) / (radius (u - x) ^ 3 * radius (u - y) ^ 3)) *
        contract A (threePointTensor u x y)

theorem normalized_iff (Δ : ℝ) (K : MixedKernel) :
    HasMagneticThreePoint Δ K ↔ HasThreePoint Δ K (-(3 * Δ) / (8 * Real.pi)) :=
  Iff.rfl

end StressTensor.ThreePoint
end
