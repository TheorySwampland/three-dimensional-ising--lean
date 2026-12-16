module

public import UniqueCFT.Conformal.Diamond.CompletedWindow
public import UniqueCFT.Conformal.Magnetic.TraceSource
public import UniqueCFT.Conformal.Magnetic.TraceRapid
public import UniqueCFT.Conformal.Magnetic.MovingWindow
public import UniqueCFT.Conformal.Magnetic.TimeDomain
import Mathlib.Tactic.Linarith

/-! The two actual completed diamonds share the logarithmically
truncated and time-averaged observable. The untruncated vector lies
in the real vacuum subspace of a smaller centered diamond. -/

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
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ s ∈ tsupport f, |s| ≤ 1)

abbrev plusDiamond (h : ℝ) :=
  completed hμ hR (40*h/2-40*h) (2*(40*h))

abbrev minusDiamond (h : ℝ) :=
  completed hμ hR (-(40*h)/2-40*h) (2*(40*h))

theorem plus_standard :
    ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (plusDiamond hμ hR h) (GNS.vacuum R) := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact completed_standardAt hμ hR _ (by positivity)

theorem minus_standard :
    ∀ᶠ h : ℝ in 𝓝[>] 0, StandardAt (minusDiamond hμ hR h) (GNS.vacuum R) := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  exact completed_standardAt hμ hR _ (by positivity)

theorem timeVector_smooth (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {h : ℝ} (hh : 0 < h) :
    SmoothVector (GNS.timeGroup R Diamond.time) (timeVector P hμ hK hR f h) :=
  smooth_window _ hf hc hh.ne' _

include hp in
theorem standard_completed_source :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ A : ℕ → GNS.space R →L[ℂ] GNS.space R,
      (∀ n, A n ∈ completed hμ hR (-(3*h)) (2*(3*h)) ∧ IsSelfAdjoint (A n)) ∧
      Tendsto (fun n => A n (GNS.vacuum R)) atTop (𝓝 (standardVector P hμ hK hR h)) := by
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  rw [center_disk hμ hR D hp]
  exact standard_source P hμ hK hR D hh

include hp hf hc hs

theorem timeVector_local {h : ℝ} (hh : 0 < h) :
    timeVector P hμ hK hR f h ∈
      localSpace (completed hμ hR (-(5*h)) (2*(5*h))) (GNS.vacuum R) := by
  have ht : TimeFits (GNS.timeGroup R Diamond.time) h (planeReading hμ hR D (ball 0 (3*h)))
      (completed hμ hR (-(5*h)) (2*(5*h))) :=
    shifted_inner hμ hR D hp hh (by linarith) (by linarith)
  exact ht.local_window (GNS.timeGroup_vacuum R Diamond.time) hf hc hs
    (standard_source P hμ hK hR D hh)

theorem plane_cutoff :
    Cutoff (GNS.vacuum R) (fun h => planeReading hμ hR D (ball 0 (80*h)))
      (fun h => Real.sqrt (radial K h)) (timeVector P hμ hK hR f)
      (localFlow (GNS.vacuum R) (plusDiamond hμ hR))
      (localFlow (GNS.vacuum R) (minusDiamond hμ hR))
      (fun h => timeCutoff (GNS.timeGroup R Diamond.time) hf hc h (logCutoff P hμ hK hR h)) := by
  refine cutoff_of_diamonds (L := fun h => planeReading hμ hR D (ball 0 (3*h)))
    (GNS.timeGroup_vacuum R Diamond.time) hf hc hs ?_
    (Eventually.of_forall (logCutoff_norm P hμ hK hR)) (logCutoff_rapid P hμ hK hR) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact ⟨logCutoff_mem P hμ hK hR D hh, logCutoff_self P hμ hK hR h⟩
  · filter_upwards [plus_standard hμ hR, self_mem_nhdsWithin] with h ha (hh : 0 < h)
    exact ⟨ha, shifted_bounds hμ hR D hp hh (Or.inl rfl)⟩
  · filter_upwards [minus_standard hμ hR, self_mem_nhdsWithin] with h ha (hh : 0 < h)
    exact ⟨ha, shifted_bounds hμ hR D hp hh (Or.inr rfl)⟩

end UniqueCFT.Magnetic
end
