module

public import StressTensor.Native.Rational.Limit.Combine
import StressTensor.Local.RotatedWindow.Main

/-! Rational reflection covariance in the shrinking relative-width
limit. The ordinary and rotated finite observations are compared in
the given magnetic witness unit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational.Limit

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ}

theorem fixed_cosine (h : IsMagneticCFTLimit ν z μ W Δ) : FixedCosine ν z :=
  Local.RotatedWindow.cosine h

theorem mirrors (h : IsMagneticCFTLimit ν z μ W Δ) : Cut.MirrorLimit ν z :=
  of_frames h (fixed_cosine h)

end StressTensor.Native.Rational.Limit
end
