module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Construction.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Ward.Response

/-! The strong stress tensor realization for every magnetic CFT witness.
The two grid estimates use the same physical normalization. The proof
does not take a continuum stress, a sign, or a spectral gap as input. -/

@[expose] public section
namespace StressTensor

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- There is a unique positive pair of one-ring lattice units realizing
the complete insertion and separated-kernel conditions. -/
theorem lattice_realization (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃! ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C :=
  Construction.realization h (Native.Rational.Limit.mirrors h) (Ward.displacement h)

end StressTensor
