module

public import UniqueCFT.Conformal.Magnetic.PlaneVelocity
public import UniqueCFT.Conformal.Magnetic.ReflectionDerivative
public import UniqueCFT.Conformal.Transfer.RealityCone

/-! The real spatial source and its even time average are fixed by
time reflection. The skew derivative of the full cone flow has the
same reality by the difference formula for the two finite diamonds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Metric Coupling Entropy.Planar GNS.Spectrum GNS.Spectrum.Wick
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano StripWindow.Interior
open Diamond.Domain Diamond.Future Diamond.Domain.Magnetic.Plane
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff ComplexConjugate

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)
    (hp : Completion.PlaneLocal (ground hμ hR).net (represent (orientedPlane hμ hR) ∘ D.openNet))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ s ∈ tsupport f, |s| ≤ 1) (hev : Function.Even f)
    (hd : Cyclic (whole hμ hR).commutant (GNS.vacuum R))
    (hH : WindowHeights hμ hR)
    (hu : SmoothOrbit (localFlow (GNS.vacuum R) (plusDiamond hμ hR))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)))
    (hv : SmoothOrbit (localFlow (GNS.vacuum R) (minusDiamond hμ hR))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)))

theorem standardVector_fixed (h : ℝ) :
    (timeConjugation hμ hR).act (standardVector P hμ hK hR h) =
      standardVector P hμ hK hR h := by
  apply (identification hμ hR).injective
  change identification hμ hR (reverseVector hμ hR _) = _
  rw [identify_reverse, standardVector, identification_magnetic]
  apply Entropy.Planar.eq_of_ae
  filter_upwards [planeConjugation_ae (planeVector P hμ hK (standardWindow h)),
    Complex.ofRealCLM.coeFn_compLp (P.limit hμ (standardWindow h))] with w hw hx
  have hy : (planeVector P hμ hK (standardWindow h)).val w =
      (P.limit hμ (standardWindow h) w : ℂ) := hx
  rw [hw, hy, Complex.conj_ofReal]

include hf hc hev in
theorem timeVector_fixed (h : ℝ) :
    (timeConjugation hμ hR).act (timeVector P hμ hK hR f h) =
      timeVector P hμ hK hR f h :=
  reflection_window (timeConjugation hμ hR) (U := GNS.timeGroup R Diamond.time)
    (reverse_time hμ hR) hf.continuous hc hev (standardVector_fixed P hμ hK hR h) h

include hp hf hc hs hev hH hu hv

theorem velocity_fixed :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (timeConjugation hμ hR).act
        (velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) =
      velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h) := by
  have ht := reflection_difference (timeConjugation hμ hR) (plus_standard hμ hR)
    (minus_standard hμ hR) (timeConjugation_vacuum hμ hR)
    (Eventually.of_forall fun h => timeConjugation_diamond hμ hR D hp (40*h))
    (Eventually.of_forall (timeVector_fixed P hμ hK hR hf hc hev)) hu hv
  filter_upwards [ht, timeVector_velocity P hμ hK hR D hp hf hc hs hd hH] with h he hy
  rw [hy]
  exact he

theorem velocity_plane_fixed :
    ∀ᶠ h : ℝ in 𝓝[>] 0, (planeConjugation μ).act
        (identification hμ hR (velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h))) =
      identification hμ hR (velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) := by
  filter_upwards [velocity_fixed P hμ hK hR D hp hf hc hs hev hd hH hu hv] with h hh
  rw [← identify_reverse]
  exact congrArg (identification hμ hR) hh

theorem real_bounded_velocity {ε : ℝ} (he : 0 < ε) :
    RealBoundedDerivative (GNS.vacuum R) (fun h => planeReading hμ hR D (ball 0 (80*h)))
      (fun h => Real.sqrt (radial K h))
      (fun h => velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) ε
      (timeConjugation hμ hR) := by
  apply (bounded_velocity P hμ hK hR D hp hf hc hs hd hH hu hv he).real
    (timeConjugation_vacuum hμ hR) _ (velocity_fixed P hμ hK hR D hp hf hc hs hev hd hH hu hv)
  refine Eventually.of_forall fun t A hA => ?_
  have h := (timeConjugation hμ hR).push_mem_image hA
  rwa [timeConjugation_plane] at h

end UniqueCFT.Magnetic
end
