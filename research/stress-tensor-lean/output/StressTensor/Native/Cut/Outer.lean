module

public import StressTensor.Native.Cut.Main
public import StressTensor.Local.Outer
public import StressTensor.Affine.Main

/-! The actual odd-grid fixed-window limits, uniform affine bound and
exact spin symmetry eliminate the remaining finite-stage inputs. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

open QFTInfra.WightmanAxiom (WightmanFamily)

variable {z : ℝ → NormalizationFactor} {W : WightmanFamily 2} {η : FieldLaw}
    {β κ : ℝ}

theorem cosines (hlim : IsMagneticCFTLimit ν z μ W Δ)
    (d : Stage) (hd : ∃ L : ℕ, d.M = (L : ℝ)) : Cosines d ν z (Bump.φ 1) := by
  obtain ⟨l,hl⟩ := Local.stage_moments hlim d hd
  exact fun A f => ⟨l A false f,hl A false f⟩

theorem unit_of_centered (hlim : IsMagneticCFTLimit ν z μ W Δ)
    (hl : IsFullScalingLimit ν p η) (hμ : IsSubsequentialScalingLimit ν p a η)
    (hcf : IsConformalField η Δ) (hc : Experiment.Centered ν z β κ)
    (hr : MirrorLimit ν z) :
    ∃ Q : Shape hμ, Lower.Radial.UnitPair (Lower.Magnetic.of_tangent hμ hcf) Q
      (Experiment.reading ν z) (Joint.probeScale μ p) :=
  unit_pair hlim hl hμ hcf hc (Affine.bump_bound ν) (cosines hlim) hr

end StressTensor.Native.Cut
end
