module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.ConformalCharge.Definition
public import StressTensor.IsingIII.WardCharge.Basic

/-! The compact surface term for a general conformal generator. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

variable {k m : ℕ}

/-- Charge evaluated on a fixed mixed background. -/
def charge (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) : ℝ :=
  ∫ u, integrand K x y A g χ u

/-- The same charge with a normalized magnetic pair among the spectators. -/
def chargePair (Δ : ℝ) (K : MixedKernel) (x : Config 2 k) (y : Config 2 m)
    (A : Fin k → Tensor) (g : Generator) (χ : RealTest) (q e : Point 2) (r : ℝ) : ℝ :=
  r ^ (2 * Δ) * charge K x (ends y q e r) A g χ

end StressTensor.IsingIII.WardCharge.Conformal
end
