module

public import UniqueCFT.Conformal.Magnetic.PlaneReality
public import UniqueCFT.Conformal.Domain.HigherDiamond
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The bounded local derivative used in the signed heat comparison.
All high-order estimates are for the actual completed diamonds and
the same time-zero magnetic source. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Metric MeasureTheory Entropy.Planar GNS.Spectrum GNS.Spectrum.Wick
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano StripWindow.Interior
open Diamond.Domain Diamond.Future Diamond.Domain.Magnetic.Plane
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

theorem exists_time_window :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ s ∈ tsupport f, |s| ≤ 1) ∧ Function.Even f ∧ (∫ t, f t) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  refine ⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed, ?_, b.normed_neg,
    b.integral_normed⟩
  intro s hs
  rw [b.tsupport_normed_eq, mem_closedBall, Real.dist_eq, sub_zero] at hs
  exact hs

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)
    (hp : Completion.PlaneLocal (ground hμ hR).net (represent (orientedPlane hμ hR) ∘ D.openNet))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ s ∈ tsupport f, |s| ≤ 1) (hev : Function.Even f)
    (hd : Cyclic (whole hμ hR).commutant (GNS.vacuum R))
    (hH : WindowHeights hμ hR)

include hp hf hc hs hev hH

/-- The two estimates, the reality condition and the derivative
are simultaneous on the original Wightman space. -/
theorem window_estimate :
    (∀ ε : ℝ, 0 < ε → BoundedDerivative (GNS.vacuum R)
      (fun h => planeReading hμ hR D (ball 0 (80*h))) (fun h => Real.sqrt (radial K h))
      (fun h => velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) ε) ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, (planeConjugation μ).act
        (identification hμ hR (velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h))) =
      identification hμ hR (velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h))) ∧
    (∀ᶠ h : ℝ in 𝓝[>] 0, HasDerivAt
      (fun t => (wholeGroup hμ hR hd).U t (timeVector P hμ hK hR f h))
      (velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) 0) := by
  obtain ⟨_, hu⟩ := plus_powers P hμ hK hR D hp hf hc hs
  obtain ⟨_, hv⟩ := minus_powers P hμ hK hR D hp hf hc hs
  refine ⟨fun _ he => bounded_velocity P hμ hK hR D hp hf hc hs hd hH
    hu.smoothOrbit hv.smoothOrbit he,
    velocity_plane_fixed P hμ hK hR D hp hf hc hs hev hd hH hu.smoothOrbit hv.smoothOrbit,
    ?_⟩
  filter_upwards [timeVector_domain P hμ hK hR D hp hf hc hs hd hH] with h hm
  exact hasDerivAt_energy _ hm

/-- The real version with the state vector still in the Wightman space. -/
theorem window_real_estimate {ε : ℝ} (he : 0 < ε) :
    RealBoundedDerivative (GNS.vacuum R) (fun h => planeReading hμ hR D (ball 0 (80*h)))
      (fun h => Real.sqrt (radial K h))
      (fun h => velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) ε
      (timeConjugation hμ hR) := by
  obtain ⟨_, hu⟩ := plus_powers P hμ hK hR D hp hf hc hs
  obtain ⟨_, hv⟩ := minus_powers P hμ hK hR D hp hf hc hs
  exact real_bounded_velocity P hμ hK hR D hp hf hc hs hev hd hH hu.smoothOrbit hv.smoothOrbit he

end UniqueCFT.Magnetic
end
