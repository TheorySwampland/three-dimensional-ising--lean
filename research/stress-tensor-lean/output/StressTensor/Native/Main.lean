module

public import StressTensor.Native.Cut.Outer
public import StressTensor.Affine.Centered
public import StressTensor.Native.Reading
public import StressTensor.Native.Coherent

/-! Unit-window construction in the prescribed physical magnetic unit.
Only the rational reflection residuals are passed in. No separated
stress limit or lattice template identification is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open QFTInfra.WightmanAxiom (WightmanFamily)

variable {z : ℝ → NormalizationFactor} {W : WightmanFamily 2} {η : FieldLaw}

theorem exists_unit_pair (h : IsMagneticCFTLimit ν z μ W Δ)
    (hl : IsFullScalingLimit ν p η) (hμ : IsSubsequentialScalingLimit ν p a η)
    (hcf : IsConformalField η Δ) (hr : Cut.MirrorLimit ν z) :
    ∃ Q : Shape hμ, Lower.Radial.UnitPair (Lower.Magnetic.of_tangent hμ hcf) Q
      (Experiment.reading ν z) (Joint.probeScale μ p) := by
  obtain ⟨_,_,hc⟩ := Affine.centered_experiment h
  exact Cut.unit_of_centered h hl hμ hcf hc hr

theorem probe_unit_pair (h : IsMagneticCFTLimit ν z μ W Δ) (p : NormalizationTest)
    (ha : IsVanishingMesh a) (hr : Cut.MirrorLimit ν z) :
    ∃ Q : Shape ((Probe.full h p).isSubsequentialScalingLimit ha),
      Lower.Radial.UnitPair (Probe.magnetic h p) Q (Experiment.reading ν z) (Joint.probeScale μ p) :=
  exists_unit_pair h (Probe.full h p) ((Probe.full h p).isSubsequentialScalingLimit ha)
    (Probe.conformal h p) hr

end StressTensor.Native
end
