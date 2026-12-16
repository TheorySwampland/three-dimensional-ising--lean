module

public import UniqueCFT.Lattice.Overlap.Envelope
public import UniqueCFT.Lattice.Overlap.Boundary
public import UniqueCFT.Lattice.Observation.Grid
import IsingI.Magnetic.Cutoff
import NonGaussianQFT.Grid.Limit

/-! Conditional covariance of finite-volume Ising signals in the lattice
axial units. The external record contributes an arbitrary real field.
Ding–Song–Sun and the free-domain comparison precede the physical
short-distance bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation IsingI
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Sampling (localVolume)
open scoped Classical

variable {V X : Type*} {ν : CriticalState} {R γ A : ℝ}

/-- A real-space signal sampling the Ising spin at the indicated site. -/
def gridSignal (ν : CriticalState) (R : ℝ) (r : X → V) (σ : V → Bool) (x : X) : ℝ :=
  DSS.sgn (σ (r x)) / Real.sqrt (axialCorrelation ν ⌊R⌋₊)

theorem measurable_gridSignal [MeasurableSpace X] [MeasurableSpace V] [Finite V]
    [MeasurableSingletonClass V] (ν : CriticalState) (R : ℝ) {r : X → V}
    (hr : Measurable r) (σ : V → Bool) : Measurable (gridSignal ν R r σ) :=
  (measurable_of_finite (fun v => DSS.sgn (σ v) / Real.sqrt (axialCorrelation ν ⌊R⌋₊))).comp hr

theorem integrable_gridSignal [MeasurableSpace X] [MeasurableSpace V] [Finite V]
    [MeasurableSingletonClass V] (ν : CriticalState) (R : ℝ) {r : X → V}
    (hr : Measurable r) (μ : Measure X) [IsFiniteMeasure μ] (σ τ : V → Bool) :
    Integrable (fun x => gridSignal ν R r σ x * gridSignal ν R r τ x) μ := by
  let f (v : V) := gridSignal ν R id σ v * gridSignal ν R id τ v
  have hi : Integrable f (μ.map r) := Integrable.of_finite
  exact hi.comp_measurable hr

variable [Fintype V] [DecidableEq V]

theorem gridSignal_mean (ν : CriticalState) (R : ℝ) (r : X → V) (J : V → V → ℝ)
    (g : V → ℝ) (x : X) :
    signalMean (Gibbs.prior J g) (gridSignal ν R r) x =
      DSS.mean J g (r x) / Real.sqrt (axialCorrelation ν ⌊R⌋₊) := by
  simp only [signalMean, Gibbs.prior, gridSignal, div_mul_div_comm, ← Finset.sum_div,
    DSS.mean, DSS.average, div_div]
  congr! 3

theorem gridSignal_covariance (ν : CriticalState) (R : ℝ) (r : X → V) (J : V → V → ℝ)
    (g : V → ℝ) (x : Fin 2 → X) :
    signalCovariance (Gibbs.prior J g) (gridSignal ν R r) x =
      (DSS.correlation J g (r (x 0)) (r (x 1)) -
        DSS.mean J g (r (x 0)) * DSS.mean J g (r (x 1))) / axialCorrelation ν ⌊R⌋₊ := by
  have he : Real.sqrt (axialCorrelation ν ⌊R⌋₊) * Real.sqrt (axialCorrelation ν ⌊R⌋₊) =
      axialCorrelation ν ⌊R⌋₊ := Real.mul_self_sqrt (axial_pos ν R).le
  rw [signalCovariance_eq, gridSignal_mean, gridSignal_mean, div_mul_div_comm, he, sub_div]
  simp only [Gibbs.prior, gridSignal, div_mul_div_comm, he, ← Finset.sum_div,
    DSS.correlation, DSS.average, div_div]
  congr! 4

/-- Real external fields cannot increase the absolute covariance above
the infinite free spin two-point function in the same normalization. -/
theorem gridSignal_covariance_le (ν : CriticalState) (R : ℝ) {D : Finset Site}
    (r : X → ↥D) (g : ↥D → ℝ) (x : Fin 2 → X) :
    |signalCovariance (Gibbs.prior (Harnack.coupling (Grid.graph D)) g)
      (gridSignal ν R r) x| ≤
        spinCorrelation ν ((r (x 1)).val - (r (x 0)).val) / axialCorrelation ν ⌊R⌋₊ := by
  have hJ := Harnack.coupling_nonneg (Grid.graph D)
  rw [gridSignal_covariance, abs_div, abs_of_nonneg (Magnetic.covariance_nonneg hJ _ _ _),
    abs_of_pos (axial_pos ν R)]
  apply div_le_div_of_nonneg_right _ (axial_pos ν R).le
  apply (DSS.covariance_le_zero_field _ hJ _ _ _).trans
  rw [Harnack.grid_correlation]
  exact Grid.G_le_spinCorrelation ν D _ _

/-- A common conditional covariance bound independent of the finite
domain, field, and lattice resolution. -/
def GridEnvelope (ν : CriticalState) (γ C : ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∀ L : ℝ, ∀ {D : Finset Site} (r : Point 2 → ↥D),
      (∀ᵐ x ∂localVolume L, ‖latticePoint R⁻¹ (r x).val - x‖ ≤ R⁻¹) →
      ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => localVolume L), ∀ g : ↥D → ℝ,
        |signalCovariance (Gibbs.prior (Harnack.coupling (Grid.graph D)) g)
          (gridSignal ν R r) x| ≤ C * (1 + ‖x 1 - x 0‖ ^ (-(2 * γ)))

/-- A common physical envelope for all finite domains, reports, and
nearby discretizations of the bounded region. -/
theorem gridSignal_envelope (hγ : 0 < γ) (hA : 0 < A)
    (h : ∀ s R : ℝ, 1 ≤ s → s ≤ R → A⁻¹ * (s / R) ^ γ ≤
      Real.sqrt (axialCorrelation ν ⌊R⌋₊) / Real.sqrt (axialCorrelation ν ⌊s⌋₊)) :
    ∃ C : ℝ, 0 < C ∧ GridEnvelope ν γ C := by
  obtain ⟨C, hC, hb⟩ := sampled_envelope hγ hA h
  refine ⟨C, hC, ?_⟩
  intro R hR L D r hr
  have hxy : ∀ᵐ x ∂Measure.pi (fun _ : Fin 2 => localVolume L), x 0 ≠ x 1 :=
    (measurePreserving_finTwoArrow (localVolume L)).quasiMeasurePreserving.ae
      ((Sampling.ae_pair L).mono fun _ h => h.1)
  filter_upwards [hxy, (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 2 => localVolume L) 0).ae hr, (Measure.quasiMeasurePreserving_eval
    (fun _ : Fin 2 => localVolume L) 1).ae hr] with x hx h₀ h₁ g
  exact (gridSignal_covariance_le ν R r g x).trans (hb R hR _ _ hx _ _ h₀ h₁)

end UniqueCFT.Overlap
end
