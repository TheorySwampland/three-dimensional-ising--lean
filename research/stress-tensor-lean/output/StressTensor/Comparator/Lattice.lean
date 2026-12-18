module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor

/-! The lattice realization in the original namespace, with the same
quantifiers, positive units, insertion, and stress coefficient. -/

@[expose] public section
namespace QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open QFTInfra.WightmanAxiom (WightmanFamily)

theorem exists_stress_energy_tensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ) (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C :=
  StressTensor.lattice_realization h

end QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
