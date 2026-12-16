module

public import UniqueCFT.Lattice.Loop.Splice.Short
public import UniqueCFT.Model.Loop.Fixed

/-! Only the two-sided exchange needs an estimate after choosing an
aperture. The precise pair of windows furnishing this bound may
vary with the field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Filter MeasureTheory Set Entropy Entropy.Sweep Entropy.Sweep.Inner.Saturation
open GNS.Spectrum QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a : ℕ → ℝ} {R : WightmanFamily 2}

def SpliceControl (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) (α : ℝ) :=
  ∀ ε, 0 < ε → ∀ᶠ b in 𝓝[>] (0:ℝ), ∀ v, FixedArmLimit hμ hR α v →
    (∀ᵐ r ∂volume.restrict (Ioi 0), AtRadius ν v (GNS.unitContact hμ hR) r) →
    Splice.Estimate ν v ε b

end UniqueCFT.FixedArmLimit
end
