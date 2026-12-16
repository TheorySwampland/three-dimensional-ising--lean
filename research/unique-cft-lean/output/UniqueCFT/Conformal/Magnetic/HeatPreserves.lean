module

public import UniqueCFT.Conformal.Domain.FutureScale
public import UniqueCFT.Conformal.Magnetic.HeatCone
public import UniqueCFT.Conformal.Magnetic.HeatOne

/-! From the dilation law of one heated point to dilation of every
Wightman word. We work inside the past intersection, so the given
future algebra is free to contain additional observables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Geometry.Wedge (Motion conjugate)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (Profile heatPoint)

variable (P : Profile) {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)
    {Δ : ℝ} {V : ℝ → Motion (GNS.space R)} {M : VonNeumannAlgebra (GNS.space R)}
    (hM : futureAlgebra R ≤ M) (hc : Modular.Cyclic M.commutant (GNS.vacuum R))
    (ht : ∀ s x ξ, V s (GNS.translation R x ξ) =
      GNS.translation R (Real.exp s • x) (V s ξ))
    (hv : ∀ s, V s (GNS.vacuum R) = GNS.vacuum R)
    (hs : ∀ s, conjugate (V s) M = M)
    (ho : ∀ r : ℝ, 0 < r → ∀ s : ℝ,
      V s (heatPoint P hμ hK hR r) = Real.exp (s * Δ) • heatPoint P hμ hK hR (Real.exp s * r))

include hM hc ht hv hs ho

theorem heat_scale_word (s : ℝ) (u : List RealTest) :
    V s (GNS.vector R u) = GNS.vector R (u.map (Diamond.scaleTest Δ s)) :=
  future_scale_word hμ hR (future_le_pastIntersection hM) (pastIntersection_cyclic hc)
    (pastIntersection_stable M) ht hv
    (fun t => conjugate_pastIntersection (Real.exp_pos t) (ht t) (hs t))
    (heat_scale_one P hμ hK hR ht ho) s u

theorem heat_scale_preserves (s : ℝ) :
    (GNS.family R).Preserves (Diamond.scaleTest Δ s) :=
  future_scale_preserves hμ hR (future_le_pastIntersection hM) (pastIntersection_cyclic hc)
    (pastIntersection_stable M) ht hv
    (fun t => conjugate_pastIntersection (Real.exp_pos t) (ht t) (hs t))
    (heat_scale_one P hμ hK hR ht ho) s

end UniqueCFT.Magnetic
end
