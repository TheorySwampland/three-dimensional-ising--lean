module

public import UniqueCFT.Conformal.ObservationBoundGrid
public import UniqueCFT.Conformal.ObservationBoundDensityMask

/-! The common probability space of an aligned report. Both noise
samples and the infinite lattice configuration are retained throughout
the masking procedure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.Report

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open Sampling Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- Two independent Gaussian records in the same finite report space. -/
abbrev Noise (n : ℕ) := (e.family n).span × (e.family n).span

/-- One infinite spin configuration and the two noise records. -/
abbrev Sample (n : ℕ) := SpinConfiguration × e.Noise n

def noiseMeasure (n : ℕ) : Measure (e.Noise n) :=
  (stdGaussian (e.family n).span).prod (stdGaussian (e.family n).span)

def sampleMeasure (n : ℕ) : Measure (e.Sample n) :=
  ν.val.toMeasure.prod (e.noiseMeasure n)

instance noise_probability (n : ℕ) : IsProbabilityMeasure (e.noiseMeasure n) := by
  unfold noiseMeasure
  infer_instance

instance sample_probability (n : ℕ) : IsProbabilityMeasure (e.sampleMeasure n) := by
  unfold sampleMeasure
  infer_instance

/-- The labels 0, 1, 2 correspond to the reference, positive and negative
parameters, respectively. -/
def signal (n : ℕ) (j : Fin 3) : Pattern (G.sites n) → (e.family n).span :=
  Signal.linear (e.site n j) value

def density (n : ℕ) (j : Fin 3) : (e.family n).span → ℝ :=
  Mixture.density (mass ν (G.sites n)) (e.signal n j)

def readout (n : ℕ) (y : (e.family n).span) : ℝ := ⟪e.test n, y⟫

def observation (n : ℕ) (j : Fin 3) (x : e.Sample n) : (e.family n).span :=
  e.signal n j (pattern (G.sites n) x.1) + x.2.1

theorem isDensity (n : ℕ) (j : Fin 3) :
    IsDensity (stdGaussian (e.family n).span) (e.density n j) :=
  Mixture.isDensity _ _ (mass_nonneg ν _) (mass_sum ν _)

theorem measurePreserving_first_noise (n : ℕ) :
    MeasurePreserving Prod.fst (e.noiseMeasure n) (stdGaussian (e.family n).span) :=
  measurePreserving_fst

theorem measurePreserving_observation (n : ℕ) (j : Fin 3) :
    MeasurePreserving (e.observation n j) (e.sampleMeasure n)
      (densityMeasure (stdGaussian (e.family n).span) (e.density n j)) :=
  measurePreserving_report_of_noise ν (G.sites n) (e.site n j) (e.measurePreserving_first_noise n)

/-- At a deterministic mask, keep the visible report and splice in
the second independent noise sample outside the visible region. -/
def maskedInput (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) (x : e.Sample n) :
    (e.family n).span :=
  (e.stable n S).select (e.observation n j x) x.2.2

def maskedDensity (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) :
    (e.family n).span → ℝ :=
  Mixture.density (mass ν (G.sites n)) ((e.stable n S).signal (e.signal n j))

theorem masked_isDensity (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) :
    IsDensity (stdGaussian (e.family n).span) (e.maskedDensity n S j) :=
  Mixture.isDensity _ _ (mass_nonneg ν _) (mass_sum ν _)

theorem measurePreserving_maskedInput (n : ℕ) (S : Finset ↥(grid G.N G.K)) (j : Fin 3) :
    MeasurePreserving (e.maskedInput n S j) (e.sampleMeasure n)
      (densityMeasure (stdGaussian (e.family n).span) (e.maskedDensity n S j)) :=
  (e.stable n S).measurePreserving_report_of_noise (e.signal n j) (mass_nonneg ν _)
    (measurePreserving_pattern ν (G.sites n)) (MeasurePreserving.id (e.noiseMeasure n))

/-- The full visible region may still exclude part of the noise space.
No model likelihood can distinguish that excluded noise. -/
theorem density_maskedInput_univ (n : ℕ) (j k : Fin 3) (x : e.Sample n) :
    e.density n j (e.maskedInput n Finset.univ k x) =
      e.density n j (e.observation n k x) := by
  have hs : ∀ y, y ∉ (gridMask G.N G.M G.K).region Finset.univ → G.dose y = 0 := by
    rw [gridMask_univ G.N_pos]
    exact fun _ hy => layerDose_zero G.N Δ hy
  exact (e.signalVectors n j).density_select (e.stable n Finset.univ) hs _ _

end UniqueCFT.Observation.Spin.AlignedGrid.Report
end
