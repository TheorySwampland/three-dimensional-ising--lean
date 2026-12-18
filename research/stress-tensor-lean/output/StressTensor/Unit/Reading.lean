module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Ward
public import UniqueCFT.Lattice.Mirror.Translate

/-! Read one microscopic observable against a compact stress window and
a magnetic product. R is the physical radius and the mesh is 1/R. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing
open scoped Topology

variable {m : ℕ}

/-- Magnetic product in the units from the magnetic CFT witness. -/
def magnetic (z : ℝ → NormalizationFactor) (f : Fin m → RealTest) (R : ℝ)
    (σ : SpinConfiguration) : ℝ :=
  ∏ i, (z R⁻¹ : ℝ) * rawMagnetization R⁻¹ σ (f i)

/-- The scalar measurement at a single test. If F is a cell at scale S,
apply this to F(S) without moving any magnetic or tensor windows. -/
def window (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ρ : RealTest) (f : Fin m → RealTest) (R : ℝ) (F : SpinConfiguration → ℝ) : ℝ :=
  ∑ x ∈ box ⌊R⌋₊, ρ (latticePoint R⁻¹ x) *
    ∫ σ, shiftReading x F σ * magnetic z f R σ ∂ν.val.toMeasure

end StressTensor.Unit
end
