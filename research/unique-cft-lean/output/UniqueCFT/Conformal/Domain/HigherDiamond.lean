module

public import UniqueCFT.Conformal.Domain.HigherPowers
public import UniqueCFT.Conformal.Diamond.CompletedFit
public import UniqueCFT.Conformal.Magnetic.PlaneCutoff

/-! The two displaced completed diamonds have uniform modular
derivative estimates of every order on the actual magnetic window.
The normalization is the square root of the physical two-point kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Filter Entropy.Planar GNS.Spectrum GNS.Spectrum.Wick
open UniqueCFT.Modular.Bisognano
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

include hp hf hc hs

theorem diamond_powers {T : ℝ → ℝ}
    (ht : ∀ h : ℝ, T h = 40*h/2-40*h ∨ T h = -(40*h)/2-40*h) :
    ∃ W, Powers (localFlow (GNS.vacuum R) (fun h => completed hμ hR (T h) (2*(40*h))))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)) W := by
  let M := fun h => completed hμ hR (-(3*h)) (2*(3*h))
  let N := fun h => completed hμ hR (T h) (2*(40*h))
  have hm : ScaledFits M N := by
    refine ⟨0,1,one_pos,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact fun _ hy => small_inner hμ hR hh (ht h) hy
  have hd : ScaledFits M (fun h => (N h).commutant) := by
    refine ⟨(200:ℝ) • Diamond.space 0,1,one_pos,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact fun _ hy => small_dual hμ hR hh (ht h) hy
  refine powers_of_scaled_fits hm hd ?_ (standard_completed_source P hμ hK hR D hp)
    ?_ hf hc hs
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact completed_standardAt hμ hR _ (by positivity)
  · obtain ⟨C,_,hb⟩ := standardVector_bound P hμ hK hR
    refine ⟨C,?_⟩
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact hb h hh

theorem plus_powers :
    ∃ W, Powers (localFlow (GNS.vacuum R) (plusDiamond hμ hR))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)) W :=
  diamond_powers P hμ hK hR D hp hf hc hs (T := fun h => 40*h/2-40*h) (fun _ => Or.inl rfl)

theorem minus_powers :
    ∃ W, Powers (localFlow (GNS.vacuum R) (minusDiamond hμ hR))
      (timeVector P hμ hK hR f) (fun h => Real.sqrt (radial K h)) W :=
  diamond_powers P hμ hK hR D hp hf hc hs (T := fun h => -(40*h)/2-40*h) (fun _ => Or.inr rfl)

end UniqueCFT.Magnetic
end
