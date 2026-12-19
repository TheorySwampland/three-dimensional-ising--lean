module

public import StressTensor.IsingIII.Moving.Identity
public import StressTensor.Moving
import StressTensor.Construction.Main
import StressTensor.Native.Rational.Limit.Main
import StressTensor.Sign.Positive
import StressTensor.Ward.Response

/-! Transport the moving-site estimate from the calibrated construction
to an arbitrary realization of the same magnetic witness. -/

@[expose] public section
namespace StressTensor.IsingIII.Moving

open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- Arbitrary representatives converging in physical coordinates give the
prescribed kernel. The comparison with the constructed kernel takes place
only after fixing a separated configuration. -/
theorem moving_of_stress (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    MovingLimit ν z ℓ T.kernel := by
  have hw : Construction.Displacement ν z Δ := Ward.displacement h
  obtain ⟨B⟩ := Construction.calibrated h (Native.Rational.Limit.mirrors h) hw
  obtain ⟨_, _, hU⟩ := signed_realization h B.signed.moving B.signed.prediction
    (B.balance h hw) B.nonzero B.fusion
  obtain ⟨rfl, _, he⟩ := identity_of_stress h hℓ (Sign.positive_of_stress h hU) hT hU
  intro k m x y hs A p q hp hq
  rw [he x y hs A]
  exact B.signed.moving k m x y hs A p q hp hq

end StressTensor.IsingIII.Moving
