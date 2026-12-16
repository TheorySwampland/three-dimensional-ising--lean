module

public import UniqueCFT.Conformal.Diamond.WordLocal
public import UniqueCFT.Conformal.Diamond.Conformal
public import UniqueCFT.Conformal.Domain.Group

/-! The diamond criterion on the reconstructed Wightman Hilbert space.
The algebraic field products, vacuum insertion formulas, smooth
translation orbits and ordinary tested motion limits are constructed
here from that same family. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Filter

/-- Local inputs for the magnetic field. The energy and its domain
are fixed by the actual strongly continuous time-translation group. -/
structure GNSLocal (R : WightmanFamily 2) (Δ : ℝ)
    (A : RealTest → GNS.space R → GNS.space R)
    (M : ℝ → ModularAction (GNS.space R)) : Prop where
  domain : GNSDomain R A M (Domain.energy (GNS.timeGroup R time))
    (GNS.timeGroup R time).generatorDomain
  profile : ∃ (p : Profile) (u : ℝ → Window (GNS.space R)), ProfileOrbit R p u Δ ∧
    ∀ᶠ r in atTop, ∃ c : ℝ, WindowInput u Δ (M r) r c

variable {R : WightmanFamily 2} {Δ : ℝ} {A : RealTest → GNS.space R → GNS.space R}
    {M : ℝ → ModularAction (GNS.space R)}

/-- Every energy-domain realization of the word fields meeting the local
hypotheses supplies the diamond data for the original distributions. -/
theorem GNSLocal.diamond (h : GNSLocal R Δ A M) : HasDiamondData (GNS.space R) Δ R.W := by
  obtain ⟨p, u, hp, hw⟩ := h.profile
  apply hasDiamondData_of_gns h.domain.acts
  intro n f hf g hg
  have hc (i : Fin n) := (localTest_of_variation (hf i) (hg i)).2
  refine ⟨u, p.shape, gnsTest R, hp.covariance, fun i => ?_, ?_⟩
  · change A (f i) (GNS.vacuum R) = _ ∧ A (timeTest (f i)) (GNS.vacuum R) = _ ∧
      A (g i) (GNS.vacuum R) = _
    rw [gnsTest_zero R (hf i), gnsTest_time R (hf i), gnsTest_zero R (hc i)]
    exact ⟨h.domain.acts _ [], h.domain.acts _ [], h.domain.acts _ []⟩
  · filter_upwards [h.domain.wordDomain hf hc, h.domain.group, hw] with r hd hm hr
    obtain ⟨c, hc'⟩ := hr
    exact ⟨M r, Domain.energy (GNS.timeGroup R time), (GNS.timeGroup R time).generatorDomain,
      c, hd, hm, hc'⟩

theorem GNSLocal.realTimeWard (h : GNSLocal R Δ A M) (hΔ : Δ < 1) : RealTimeWard Δ R.W :=
  h.diamond.realTimeWard hΔ

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- Euclidean conformal covariance of the same separated representative. -/
theorem GNSLocal.conformal (h : GNSLocal R Δ A M)
    (hR : IsWightmanReconstruction μ R) (hK : RepresentsSeparatedMoments μ K)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ) :
    IsConformallyCovariant Δ K :=
  h.diamond.conformal hR hK hμ hs

end UniqueCFT.Diamond
end
