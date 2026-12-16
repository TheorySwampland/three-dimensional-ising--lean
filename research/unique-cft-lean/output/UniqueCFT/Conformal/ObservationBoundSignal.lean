module

public import UniqueCFT.Conformal.ObservationBoundDensityAligned
public import UniqueCFT.Conformal.Probe.Tensor

/-! The physical step function represented by a finite report. Every
projection equality is an equality of L² classes, so it is insensitive to
the convention for the cell faces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a Δ h : ℝ} {P : Grid a}
    {S : Finset Site} {dose : Point 2 → ℝ}

/-- The spatial signal of a fixed finite pattern in the transformed model. -/
def patternSignal (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (dose : Point 2 → ℝ) (Δ h : ℝ) (ρ : Pattern S) (x : Point 2) : ℝ :=
  ∑ z : ↥S, value z ρ * siteProfile ν p P dose Δ h z.val x

/-- The corresponding expression before passing to the finite marginal. -/
def spinSignal (ν : CriticalState) (p : NormalizationTest) (P : Grid a)
    (dose : Point 2 → ℝ) (Δ h : ℝ) (σ : SpinConfiguration) (x : Point 2) : ℝ :=
  (normalization ν p a)⁻¹ * (dose x * specialDenom (timeParameter h) x ^ (-Δ)) *
    spinValue σ (P.site (specialMap (timeParameter h) x))

theorem patternSignal_eq
    (hc : ∀ x, dose x ≠ 0 → P.site (specialMap (timeParameter h) x) ∈ S)
    (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ) (σ : SpinConfiguration) :
    patternSignal ν p P dose Δ h (pattern S σ) = spinSignal ν p P dose Δ h σ := by
  funext x
  by_cases hx : dose x = 0
  · simp [patternSignal, siteProfile, spinSignal, hx]
  let z : ↥S := ⟨_, hc x hx⟩
  unfold patternSignal
  rw [Finset.sum_eq_single_of_mem z (Finset.mem_univ _)]
  · unfold siteProfile
    rw [ite_eq_left (show P.site (specialMap (timeParameter h) x) = z.val from rfl), mul_one, mul_comm]
    rfl
  · intro y _ hy
    have hn : P.site (specialMap (timeParameter h) x) ≠ y.val :=
      fun he => hy (Subtype.ext he.symm)
    simp only [siteProfile, hn, ite_false, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {u : ↥S → E}

theorem SignalVectors.pattern_ae (hu : SignalVectors ν p P dose Δ h L u)
    (ρ : Pattern S) :
    (L (Signal.linear u value ρ) : Point 2 → ℝ) =ᵐ[volume]
      patternSignal ν p P dose Δ h ρ := by
  simp only [Signal.linear, map_sum, map_smul]
  have hall : ∀ᵐ x ∂(volume : Measure (Point 2)), ∀ z : ↥S,
      (value z ρ • L (u z) : ProfileSpace) x = value z ρ * siteProfile ν p P dose Δ h z.val x := by
    apply ae_all_iff.mpr
    intro z
    filter_upwards [Lp.coeFn_smul (value z ρ) (L (u z)), hu z] with x hx hx'
    rw [hx, Pi.smul_apply, smul_eq_mul, hx']
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun z => value z ρ • L (u z)), hall]
    with x hx hz
  rw [hx, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => hz i

/-- A pair of deformations represented in the same report space realizes
the physical Gram pairing used in the moment estimates. -/
theorem SignalVectors.pairing {k : ℝ} {dose' : Point 2 → ℝ} {w : ↥S → E}
    (hu : SignalVectors ν p P dose Δ h L u) (hw : SignalVectors ν p P dose' Δ k L w) :
    Probe.Pairing volume (Signal.linear u value) (Signal.linear w value)
      (patternSignal ν p P dose Δ h) (patternSignal ν p P dose' Δ k) where
  integrable ρ τ := ((Lp.memLp _).ae_eq (hu.pattern_ae ρ)).integrable_mul
    ((Lp.memLp _).ae_eq (hw.pattern_ae τ))
  inner ρ τ := (inner_of_profiles (hu.pattern_ae ρ) (hw.pattern_ae τ)).symm

namespace AlignedGrid.Report

variable {μ : FieldLaw} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report)

/-- All sites needed by the physical observation were included when
choosing the aligned finite marginal. -/
theorem signal_ae (n : ℕ) (j : Fin 3) (σ : SpinConfiguration) :
    ((e.signal n j (pattern (G.sites n) σ)).val : Point 2 → ℝ) =ᵐ[volume]
      spinSignal ν p (G.sampler n) G.dose Δ (signedStep s.h j) σ := by
  have hc : ∀ x, G.dose x ≠ 0 →
      (G.sampler n).site (specialMap (timeParameter (signedStep s.h j)) x) ∈ G.sites n :=
    G.regular.covers G.compactDose (G.sampler n) (G.sites n) (G.cover n) j
  rw [← patternSignal_eq hc ν p Δ σ]
  exact (e.signalVectors n j).pattern_ae _

theorem signal_pairing (n : ℕ) (j k : Fin 3) :
    Probe.Pairing volume (e.signal n j) (e.signal n k)
      (patternSignal ν p (G.sampler n) G.dose Δ (signedStep s.h j))
      (patternSignal ν p (G.sampler n) G.dose Δ (signedStep s.h k)) :=
  (e.signalVectors n j).pairing (e.signalVectors n k)

end AlignedGrid.Report
end UniqueCFT.Observation.Spin
end
