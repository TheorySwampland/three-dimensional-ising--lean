module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Measurement
import StressTensor.Measurement.Formula

/-! The original lattice measurement, with exactly the v2 quantifiers. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open Filter StressTensor.Measurement
open scoped Topology

theorem tendsto_lattice_stress_coefficient (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ)
    (ℓ : ℝ × ℝ) (hD : 0 < ℓ.1) (hF : 0 < ℓ.2) (T : StressInsertion) (C : ℝ)
    (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    (∀ᶠ n in atTop, 0 < axialSpinCorrelation ν n ∧ 0 < axialSpinCorrelation ν (2 * n) ∧
      0 < shearCorrelation ν n ∧ shearSpinCorrelation ν n ≠ 0) ∧
    Tendsto (latticeDimension ν) atTop (𝓝 Δ) ∧
    Tendsto (latticeStressCoefficient ν) atTop (𝓝 C) := by
  have hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2 := ⟨hD, hF⟩
  exact ⟨eventually_defined h hℓ.1 hC hT, dimension_limit h, reading_limit h hℓ.1 hT⟩

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
