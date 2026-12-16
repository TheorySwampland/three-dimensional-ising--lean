module

public import UniqueCFT.Conformal.Diamond.CompletedLocal
public import UniqueCFT.Conformal.Magnetic.PlaneCutoff
import Mathlib.Tactic.Linarith

/-! The actual cone generator on a shrinking magnetic window.
The interior radius is allowed to vary with the window. The two
diamonds have radius forty times its spatial width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Metric Entropy.Planar GNS.Spectrum GNS.Spectrum.Wick
open UniqueCFT.Modular UniqueCFT.Modular.Bisognano UniqueCFT.Modular.Inclusion
open Diamond.Domain Diamond.Future Diamond.Domain.Magnetic.Plane
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)
    (hp : Completion.PlaneLocal (ground hμ hR).net (represent (orientedPlane hμ hR) ∘ D.openNet))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : ∀ s ∈ tsupport f, |s| ≤ 1)
    (hd : Cyclic (whole hμ hR).commutant (GNS.vacuum R))

def capVelocity (f : ℝ → ℝ) (h : ℝ) :=
  tangent (localFlow (GNS.vacuum R) (plusDiamond hμ hR)) (timeVector P hμ hK hR f) h -
  tangent (localFlow (GNS.vacuum R) (minusDiamond hμ hR)) (timeVector P hμ hK hR f) h

/-- Only one interior scale per small positive width is required. -/
def WindowHeights : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ (L : ℝ) (hL : 0 ≤ L),
    2*(5*h) ≤ L ∧ L < 2*(40*h) ∧ CompletedHeights hμ hR hL (5*h)

theorem windowHeights_of_all
    (hH : ∀ (ρ : ℝ) (hρ : 0 < ρ), CompletedHeights hμ hR (L := 2*ρ) (by positivity) ρ) :
    WindowHeights hμ hR := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact ⟨2*(5*h), by positivity, le_rfl, by linarith, hH _ (by positivity)⟩

include hp hf hc hs

theorem timeVector_hasDerivAt {h L : ℝ} {hL : 0 ≤ L} (hh : 0 < h)
    (hi : 2*(5*h) ≤ L) (ho : L < 2*(40*h)) (hH : CompletedHeights hμ hR hL (5*h)) :
    HasDerivAt (fun t => (wholeGroup hμ hR hd).U t (timeVector P hμ hK hR f h))
      (capVelocity P hμ hK hR f h) 0 := by
  have he := hH.local_derivative (by positivity) hi hd ho
    (timeVector_local P hμ hK hR D hp hf.continuous hc hs hh)
    (timeVector_smooth P hμ hK hR hf hc hh)
  rw [Diamond.LongLine.difference, smul_sub, energy, energy,
    smul_inv_smul₀ Complex.I_ne_zero, smul_inv_smul₀ Complex.I_ne_zero] at he
  have hP : StandardAt (plusDiamond hμ hR h) (GNS.vacuum R) :=
    completed_standardAt hμ hR _ (by positivity)
  have hQ : StandardAt (minusDiamond hμ hR h) (GNS.vacuum R) :=
    completed_standardAt hμ hR _ (by positivity)
  simp only [capVelocity, tangent, localFlow_eq hP, localFlow_eq hQ]
  exact he

theorem timeVector_velocity (hH : WindowHeights hμ hR) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
      velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h) =
        capVelocity P hμ hK hR f h := by
  filter_upwards [hH, self_mem_nhdsWithin] with h hL (hh : 0 < h)
  obtain ⟨L, hL, hi, ho, hH⟩ := hL
  rw [velocity, energy, (timeVector_hasDerivAt P hμ hK hR D hp hf hc hs hd hh hi ho hH).deriv,
    smul_inv_smul₀ Complex.I_ne_zero]

theorem timeVector_domain (hH : WindowHeights hμ hR) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, timeVector P hμ hK hR f h ∈ (wholeGroup hμ hR hd).generatorDomain := by
  filter_upwards [hH, self_mem_nhdsWithin] with h hL (hh : 0 < h)
  obtain ⟨L, hL, hi, ho, hH⟩ := hL
  exact mem_generatorDomain_of_hasDerivAt _
    (timeVector_hasDerivAt P hμ hK hR D hp hf hc hs hd hh hi ho hH)

theorem bounded_velocity (hH : WindowHeights hμ hR)
    (hu : SmoothOrbit (localFlow (GNS.vacuum R) (plusDiamond hμ hR))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)))
    (hv : SmoothOrbit (localFlow (GNS.vacuum R) (minusDiamond hμ hR))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)))
    {ε : ℝ} (he : 0 < ε) :
    BoundedDerivative (GNS.vacuum R) (fun h => planeReading hμ hR D (ball 0 (80*h)))
      (fun h => Real.sqrt (radial K h))
      (fun h => velocity (wholeGroup hμ hR hd) (timeVector P hμ hK hR f h)) ε :=
  boundedDerivative_of_diamonds (radial_control (ν := ν) hμ hK) he (plus_standard hμ hR)
    (minus_standard hμ hR) hu hv (plane_cutoff P hμ hK hR D hp hf.continuous hc hs)
    (timeVector_velocity P hμ hK hR D hp hf hc hs hd hH)

end UniqueCFT.Magnetic
end
