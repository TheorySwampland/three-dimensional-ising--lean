module

public import UniqueCFT.Conformal.ObservationBoundExperiment
public import UniqueCFT.Lattice.Even.Alignment

/-! The microscopic limit for an actual finite Gaussian observation. The
mesh is aligned with the grid while preserving the prescribed field law.
The finite-dimensional observation and all its weights are constructed
from the given spatial dose and test, with no projection hypotheses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped Topology RealInnerProductSpace

variable {D : Set (Point 2)} {a Δ R h : ℝ} {f : RealTest} {dose : Point 2 → ℝ}

namespace RegularObservation

variable (hr : RegularObservation D Δ f R h) (hd : CompactDose D dose)
    (ν : CriticalState) (p : NormalizationTest) (P : Grid a) (S : Finset Site) (N : ℝ)

/-- Density of a finite report relative to standard Gaussian noise. -/
def reportDensity (j : Fin 3) : (hr.family hd ν p P S N).span → ℝ :=
  Mixture.density (mass ν S) (Signal.linear (hr.siteVector hd ν p P S N j) value)

theorem reportDensity_isDensity (j : Fin 3) :
    IsDensity (stdGaussian (hr.family hd ν p P S N).span) (hr.reportDensity hd ν p P S N j) :=
  Mixture.isDensity _ _ (mass_nonneg ν S) (mass_sum ν S)

/-- The same scalar readout in all three models. -/
def reportTest (y : (hr.family hd ν p P S N).span) : ℝ :=
  ⟪hr.testVector hd ν p P S N, y⟫

/-- The two perturbed expectations are in the same Gaussian space. -/
def observedQuotient : ℝ :=
  let Γ := stdGaussian (hr.family hd ν p P S N).span
  let ϕ := Real.cos ∘ hr.reportTest hd ν p P S N
  (expectation Γ (hr.reportDensity hd ν p P S N 1) ϕ -
    expectation Γ (hr.reportDensity hd ν p P S N 2) ϕ) / (2 * h)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {N : ℝ}

/-- The target of the finite likelihood estimate at fixed N and h. -/
theorem tendsto_observedQuotient (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hN : 0 < N)
    (hcore : ∀ x, f x ≠ 0 → dose x = N ^ (3/2 - Δ))
    (P : ∀ n, Grid (mesh n)) (S : ℕ → Finset Site)
    (hS : ∀ n, (P n).Cover R (S n)) :
    Tendsto (fun n => hr.observedQuotient hd ν p (P n) (S n) N)
      atTop (𝓝 (observationAttenuation Δ (testVariance f) N * cosineVariation Δ μ f h)) := by
  exact tendsto_report_quotient (ν := ν) (P := P) (S := S)
    (E := fun n => (hr.family hd ν p (P n) (S n) N).span)
    hμ hK (m := id) tendsto_id hr.radius hN hr.plus hr.minus (Eventually.of_forall hS)
    (fun n => hr.siteVector hd ν p (P n) (S n) N 1)
    (fun n => hr.siteVector hd ν p (P n) (S n) N 2)
    (fun n => hr.testVector hd ν p (P n) (S n) N)
    dose hcore (fun n => (hr.family hd ν p (P n) (S n) N).span.subtypeₗᵢ)
    (Eventually.of_forall fun n => hr.signalVectors hd ν p (P n) (S n) N 1)
    (Eventually.of_forall fun n => hr.signalVectors hd ν p (P n) (S n) N 2)
    (Eventually.of_forall fun n => hr.testVector_spec hd ν p (P n) (S n) N)

end RegularObservation

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

/-- One aligned microscopic sequence and one sequence of finite sets of
even sites work simultaneously for both signs and every sufficiently small
deformation. The microscopic limit is taken separately for each fixed h. -/
theorem aligned_observation (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hd : CompactDose D dose)
    {N : ℕ} (hN : 0 < N) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (hcore : ∀ x, f x ≠ 0 → dose x = (N : ℝ) ^ (3/2 - Δ)) :
    ∃ m : ℕ → ℕ, ∃ hm : ∀ n, 0 < m n, (∀ n, 4 * N ∣ m n) ∧ Tendsto m atTop atTop ∧
      IsSubsequentialScalingLimit ν p (fun n => (m n : ℝ)⁻¹) μ ∧
      ∃ (R : ℝ) (S : ℕ → Finset Site), 0 < R ∧ (∀ n, (evenGrid (hm n)).Cover R (S n)) ∧
      (∀ n, ∀ z ∈ S n, ∀ i, Even (z i)) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ), ∃ hr : RegularObservation D Δ f R h,
        Tendsto (fun n => hr.observedQuotient hd ν p (evenGrid (hm n)) (S n) N) atTop
          (𝓝 (observationAttenuation Δ (testVariance f) N * cosineVariation Δ μ f h)) := by
  obtain ⟨m, hm, hm', ht, hlim⟩ := aligned_mesh (ν := ν) hμ (show 0 < 4 * N by positivity)
  obtain ⟨R, hR, hreg⟩ := eventually_regularObservation Δ hd.compact hf
  choose S hS he using fun n => evenGrid_exists_cover (hm n) R
  refine ⟨m, hm, hm', ht, hlim, R, S, hR, hS, he, ?_⟩
  filter_upwards [hreg] with t hr
  exact ⟨hr, hr.tendsto_observedQuotient hd (ν := ν) hlim hK (by positivity : 0 < (N : ℝ))
    hcore (fun n => evenGrid (hm n)) S hS⟩

end UniqueCFT.Observation.Spin
end
