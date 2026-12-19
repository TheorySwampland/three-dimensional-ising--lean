module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.MagneticPair.Definition
public import StressTensor.Primary.Basic
import StressTensor.Construction.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Ward.Response
import StressTensor.Sign.Main
import StressTensor.Sign.Positive

/-! Retain the fusion law of the calibrated kernel while realizing the
stress insertion. Its two- and three-point readings determine the
coefficient for a pair whose endpoints are at distance s from the center. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}

/-- The same positive realization supplies both the stress coefficient
and the half-separation fusion law, from the magnetic witness alone. -/
theorem calibrated_fusion (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧
      ∃ (T : StressInsertion) (C : ℝ), 0 < C ∧ IsStressEnergyTensor ν z μ Δ ℓ T C ∧
        Primary.Fusion Δ T.kernel (-(3 * Δ) / (Real.pi * C)) := by
  have hw := Ward.displacement h
  obtain ⟨B⟩ := Construction.calibrated h (Native.Rational.Limit.mirrors h) hw
  obtain ⟨C,hC,hT⟩ := signed_realization h B.signed.moving B.signed.prediction
    (B.balance h hw) B.nonzero B.fusion
  obtain ⟨hD,hF⟩ := Sign.positive_of_stress h hT
  refine ⟨B.ℓ,hD,hF,Agreement.insertion B.K,C,hC,hT,?_⟩
  have hc : -(3 * Δ) / (Real.pi * C) = B.c := by
    rw [← div_div, div_eq_iff hC.ne']
    exact (Sign.coefficient B.fusion hT.magneticThreePoint hT.stressTwoPoint).symm
  rw [hc]
  intro k m x y
  exact B.fusion x y

end StressTensor.IsingIII.OPE
