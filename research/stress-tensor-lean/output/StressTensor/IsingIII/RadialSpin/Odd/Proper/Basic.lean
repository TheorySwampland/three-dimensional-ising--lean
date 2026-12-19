module

public import StressTensor.Primary.Frame.Rotation

/-! The spin-two conditions with only proper rotations. No sign under
spin reversal or under spatial reflection is prescribed. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- A symmetric traceless Cartesian tensor for the three coordinate planes. -/
structure ProperTensor (W : Tensor →ₗ[ℝ] Space μ) : Prop where
  symmetric : ∀ A, W A.transpose = W A
  traceless : W 1 = 0
  rotation : ∀ i j : Fin 3, i < j → ∀ t A,
    W (transform (Primary.Frame.rotation i j t) A) = turn hμ i j t (W A)

/-- The primary formulation at radial energy three. -/
structure PrimaryTensor (hs : IsScaleCovariant μ Δ) (W : Tensor →ₗ[ℝ] Space μ) : Prop
    extends ProperTensor hμ W where
  primary : ∀ A, UniqueCFT.Radial.Primary hμ hs 3 (W A)

/-- The formulation using energy and conservation instead of primarity. -/
structure ConservedTensor (hs : IsScaleCovariant μ Δ) (W : Tensor →ₗ[ℝ] Space μ) : Prop
    extends ProperTensor hμ W where
  mode : ∀ A, Mode hs 3 (W A)
  divergence : ∀ j, (∑ i, descendant hμ hs 3 (axis i) (W (Matrix.single i j 1))) = 0

end StressTensor.IsingIII.RadialSpin
