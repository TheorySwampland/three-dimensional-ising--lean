module

public import UniqueCFT.Model.PlaneConj
public import UniqueCFT.Model.Uniqueness
public import UniqueCFT.Conformal.Kelvin.Net

/-! Every scale-covariant magnetic tangent carries a vacuum-preserving
action of each planar fractional linear transformation on all bounded
open windows away from its pole. The action transports the full
completed plane algebra, including its resampling projections. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Sweep Entropy.Pulse Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

theorem reconstructed_fractional (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) :
    PlanarFractional (vacuum R) (planeNet (completedGround hμ hR).net) := by
  have hc := conformal_field_of_scale_limit hμ hs
  let D := Entropy.Planar.canonical (ν := ν) hμ
  exact fractional_of_record_kelvin hμ hR hs D (Kelvin.net hμ hc D)

end UniqueCFT.GNS
end
