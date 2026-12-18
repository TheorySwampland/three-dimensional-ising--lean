module

import StressTensor.Local.RotatedWindow.Main
import StressTensor.Local.RotatedWindow.Bare
import StressTensor.Native.Rational.Limit.Combine

#print axioms StressTensor.Local.RotatedWindow.bare_cosines
#print axioms StressTensor.Local.RotatedWindow.paired_support
#print axioms StressTensor.Local.RotatedWindow.Matched.transfer
#print axioms StressTensor.Local.RotatedWindow.cosine_of_matched
#print axioms StressTensor.Local.RotatedWindow.cosine

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor

example {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} (h : IsMagneticCFTLimit ν z μ W Δ) :
    Native.Rational.Limit.FixedCosine ν z :=
  Local.RotatedWindow.cosine h
