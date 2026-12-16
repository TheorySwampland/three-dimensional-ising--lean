module

public import UniqueCFT.Conformal.ObservationBoundDensityAligned
public import UniqueCFT.Observation.FiniteDifference.ReportBound

/-! Likelihood component of the aligned observation table. The finite
readout law, noise attenuation and limiting characteristic quotient are
fixed by the spin grid and its report, independently of its dimension. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling Tiling
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)
    {B : ℝ}

/-- Signed masked observations on the actual spin and two-noise sample. -/
abbrev Logs := ∀ n, MaskedLog G.N G.M G.K (e.Sample n)

/-- The full likelihood evaluated on the last mask. Only this mask is
used for the two endpoint expectations and the global covariance. -/
def FullModel (D : e.Logs) : Prop :=
  ∀ j : Fin 3, ∀ᶠ n in atTop, (D n).full (cube (2 ^ G.K)) (timeParameter (signedStep s.h j))
    =ᵐ[e.sampleMeasure n] fun x => Real.log (e.density n j (e.maskedInput n Finset.univ 0 x))

/-- The likelihood estimates required by the finite difference argument. -/
def LogControl (j : Fin 3) (B : ℝ) : Prop :=
  LimLogSquareBound atTop (fun n => stdGaussian (e.family n).span)
    (fun n => e.density n 0) (fun n => e.density n j)
    (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ))

variable {e} {D : e.Logs}

theorem FullModel.full (h : e.FullModel D) (j : Fin 3) :
    ∀ᶠ n in atTop, (D n).full (cube (2 ^ G.K)) (timeParameter (signedStep s.h j))
      =ᵐ[e.sampleMeasure n] fun x => Real.log (e.density n j (e.observation n 0 x)) := by
  simpa only [e.density_maskedInput_univ] using h j

theorem FullModel.contrast (h : e.FullModel D) :
    ∀ᶠ n in atTop, ((D n).contrast (timeParameter s.h)).full (cube (2 ^ G.K))
      =ᵐ[e.sampleMeasure n] fun x =>
      Real.log (e.density n 1 (e.observation n 0 x)) - Real.log (e.density n 2 (e.observation n 0 x)) := by
  filter_upwards [h.full 1, h.full 2] with n h₁ h₂
  have hn : timeParameter (signedStep s.h 2) = -timeParameter s.h := by
    change timeParameter (-s.h) = _
    rw [timeParameter, timeParameter, neg_smul]
  rw [hn] at h₂
  exact h₁.sub h₂

/-- On the reference input, no additional likelihood estimate is needed
beyond the deformation bound already used for masking. -/
theorem FullModel.base_bound {C c₀ : ℝ} (h : e.FullModel D)
    (hd : MaskedLog.Deformation s atTop e.sampleMeasure D C c₀)
    (hc : 2 * (s.h * s.L) ≤ c₀) (hB : C ≤ B) (j : Fin 3)
    (hj : signedStep s.h j ^ 2 = s.h ^ 2) :
    LimL2Bound atTop (fun n => densityMeasure (stdGaussian (e.family n).span) (e.density n 0))
      (fun n y => Real.log (e.density n j y) - Real.log (e.density n 0 y))
      (B * s.N ^ 4 * s.L * s.h ^ (1 - s.δ)) := by
  apply hd.report_bound G.N_pos hc ((timeParameter_sq _).trans hj) hB
    (Eventually.of_forall fun n => e.isDensity n 0)
    (Eventually.of_forall fun n => e.isDensity n j)
    (Eventually.of_forall fun n => e.measurePreserving_observation n 0)
  filter_upwards [h.full 0, h.full j] with n h₀ h₁
  rw [show timeParameter (signedStep s.h 0) = 0 by simp [timeParameter, signedStep]] at h₀
  exact h₁.sub h₀

/-- All concrete spin and report data in the density interface are now
fixed. The logarithmic inputs refer to the two nonzero parameter signs. -/
theorem limDensity (e : G.Report) {D : e.Logs} {kernel : CorrelationKernel}
    (hK : RepresentsSeparatedMoments μ kernel) (hm : e.FullModel D)
    (hp : e.LogControl 1 B) (hn : e.LogControl 2 B) :
    MaskedContrast.LimDensity s atTop e.sampleMeasure (fun n => (D n).contrast (timeParameter s.h))
      (fun n => stdGaussian (e.family n).span) (fun n => e.density n 0)
      (fun n => e.density n 1) (fun n => e.density n 2) e.readout (fun n => e.observation n 0)
      B (observationAttenuation Δ (testVariance f) s.N * cosineVariation Δ μ f s.h) := by
  exact limDensity_of_profiles (ν := ν) (s := s) (P := G.sampler) (S := G.sites)
    (E := fun n => (e.family n).span) (ρ := e.noiseMeasure) (Z := fun _ => Prod.fst)
    (D := fun n => (D n).contrast (timeParameter s.h))
    G.limit hK (m := id) tendsto_id G.regular.radius G.regular.plus G.regular.minus
    (Eventually.of_forall G.cover) (fun n => e.site n 0) (fun n => e.site n 1)
    (fun n => e.site n 2) e.test G.dose G.core (fun n => (e.family n).span.subtypeₗᵢ)
    (Eventually.of_forall fun n => e.signalVectors n 1)
    (Eventually.of_forall fun n => e.signalVectors n 2)
    (Eventually.of_forall e.testVector)
    (Eventually.of_forall e.measurePreserving_first_noise)
    hp hn hm.contrast

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
