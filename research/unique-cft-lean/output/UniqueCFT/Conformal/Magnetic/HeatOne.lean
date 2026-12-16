module

public import UniqueCFT.Conformal.Magnetic.HeatSpatial
public import UniqueCFT.Conformal.Magnetic.HeatSpacetime

/-! The real-time vacuum law for the magnetic field, from scaling of
the actual heated point. No regularity or smearing hypotheses remain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Geometry.Wedge QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Profile heatPoint heatedPoint_of_smearing smearing)

variable (P : Profile) {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)
    {Δ : ℝ} {V : ℝ → Motion (GNS.space R)}

theorem heatedPoint : HeatedPoint R (heatPoint P hμ hK hR) :=
  heatedPoint_of_smearing P hμ hK hR (fun _ hr => smearing P hμ hK hR hr)

theorem heat_scale_one
    (ht : ∀ s x ξ, V s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) (V s ξ))
    (ho : ∀ r : ℝ, 0 < r → ∀ s : ℝ,
      V s (heatPoint P hμ hK hR r) = Real.exp (s * Δ) • heatPoint P hμ hK hR (Real.exp s * r))
    (s : ℝ) (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    V s (GNS.one R f) = GNS.one R (Diamond.scaleTest Δ s f) :=
  (heatedPoint P hμ hK hR).scale_one ht ho s f hf

end UniqueCFT.Magnetic
end
