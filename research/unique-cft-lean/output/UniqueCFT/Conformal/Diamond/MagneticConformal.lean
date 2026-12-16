module

public import UniqueCFT.Conformal.Diamond.Fitting
public import UniqueCFT.Conformal.Diamond.LocalConformal
public import UniqueCFT.Conformal.Domain.Localize

/-! Reduction to the individual magnetic fields and ordinary geometric
localization. No finite-product approximation, profile choice, shrinking
window estimate or graph convergence is supplied to the final criterion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {F : RealTest → GNS.space R → GNS.space R}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}
    {d : CommonDomain hR hs (fun s => (N s).action)}
    {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}

theorem MagneticInput.localInput (hm : MagneticInput (GNS.Spectrum.timeHeat R) F N)
    (hf : FitsAtLarge N) : Domain.LocalInput (GNS.Spectrum.timeHeat R) F N := by
  refine ⟨hm, fun v hv => ?_⟩
  obtain ⟨r, ⟨A, ha, ht, ht'⟩, hr⟩ := ((hm.boundedWord v hv).and
    (eventually_gt_atTop (0 : ℝ))).exists
  filter_upwards [hf r hr] with s h
  exact Domain.Fits.localApprox (V := N s) h.1 h.2 ha ht ht'

/-- The magnetic field criterion for one already reconstructed
scale-covariant tangent, with the physical positive-energy heat kernel. -/
theorem HeatedCore.conformal {r : ℝ} (h : HeatedCore d r) (hr : 0 < r)
    (hm : MagneticInput (GNS.Spectrum.timeHeat R) F N)
    (hf : FitsAtLarge N) (ha : AlgebraScale hR hs N)
    (hK : RepresentsSeparatedMoments μ K) (hμ : IsSubsequentialScalingLimit ν q a μ) :
    IsConformallyCovariant Δ K := by
  obtain ⟨_, hp⟩ := hf.profile ha hm hr h
  exact hp.conformal ha (hm.localInput hf) hK hμ

end UniqueCFT.Diamond
end
