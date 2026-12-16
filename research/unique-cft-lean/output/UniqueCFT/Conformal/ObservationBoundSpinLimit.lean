module

public import UniqueCFT.Conformal.ObservationBoundSpin
public import UniqueCFT.Lattice.Even.Cosine
public import UniqueCFT.Lattice.Even.Cell
import UniqueCFT.Conformal.VariationSupport

/-! The limit of the observed difference quotient at fixed macroscopic
parameters, for the finite marginal of the critical spin state. A signal
is specified by its scalar projections onto the common test vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open ConstructiveQFT.Model.Ising3D.ScalingLimit (integral_spinCylinderObservable)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a R : ℝ} {f : RealTest}

/-- A compact support condition which directly accommodates either
sign of the transported test. -/
def Inside (R : ℝ) (f : RealTest) : Prop := ∀ x, f x ≠ 0 → ‖x‖ ≤ R

theorem Inside.compact (hf : Inside R f) : HasCompactSupport (f : Point 2 → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point 2) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hf x hx

/-- One common ball works for both signs and all sufficiently small h. -/
theorem inside_timePullback (Δ : ℝ) (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ h in 𝓝 (0 : ℝ),
      Inside R (timePullback Δ f h) ∧ Inside R (timePullback Δ f (-h)) := by
  obtain ⟨R, hR, _, hs⟩ := timePullbackValue_common_support Δ hf
  have h : ∀ᶠ t in 𝓝 (0 : ℝ), Inside R (timePullback Δ f t) := by
    filter_upwards [hs, eventually_timePullback_apply Δ hf] with t ht he
    intro x hx
    rw [he x] at hx
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      Metric.ball_subset_closedBall (ht.1 hx)
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg
  exact ⟨R, hR, h.and (hn.eventually h)⟩

theorem projectedCosine_readout {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P : Grid a} {S : Finset Site} (hS : P.Cover R S) (u : ↥S → E) (v : E)
    (hu : ∀ z : ↥S, ⟪u z, v⟫ = cellWeight ν p P R f z.val) :
    Mixture.projectedCosine (mass ν S) (Signal.linear u value) v =
      ∫ σ, Real.cos (readout ν p P R f σ) ∂ν.val.toMeasure := by
  simp only [Mixture.projectedCosine, inner_signal, hu, project,
    hS.readout_eq ν p (integrable_test f R)]
  exact (integral_spinCylinderObservable ν S
    (fun ρ => Real.cos (∑ z : ↥S, value z ρ * cellWeight ν p P R f z.val))).symm

variable {mesh : ℕ → ℝ} {μ : FieldLaw} {K : CorrelationKernel}
    {ι : Type*} {l : Filter ι} {m : ι → ℕ}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {P : ∀ n, Grid (mesh n)} {S : ι → Finset Site}

/-- The signal dimension and the site set may vary with the microscopic
parameter. The observation domain is fixed before that parameter tends to
its limit. -/
theorem tendsto_projectedCosine (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hm : Tendsto m l atTop)
    (hR : 0 < R) (hf : Inside R f) (hS : ∀ᶠ i in l, (P (m i)).Cover R (S i))
    (u : ∀ i, ↥(S i) → E i) (v : ∀ i, E i)
    (hu : ∀ᶠ i in l, ∀ z : ↥(S i), ⟪u i z, v i⟫ = cellWeight ν p (P (m i)) R f z.val) :
    Tendsto (fun i => Mixture.projectedCosine (mass ν (S i))
      (Signal.linear (u i) value) (v i)) l (𝓝 (fieldCosine μ f)) := by
  refine ((tendsto_readout_cosine (ν := ν) hμ hK P hR hf.compact hf).comp hm).congr' ?_
  filter_upwards [hS, hu] with i hs hi
  exact (projectedCosine_readout hs (u i) (v i) hi).symm

variable [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)]

/-- Exact microscopic limit of the observed centered difference quotient.
The three hypotheses on the projection are scalar identities for the two
signals and convergence of the one common noise variance. -/
theorem tendsto_cosine_quotient (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hm : Tendsto m l atTop)
    {Δ h N V : ℝ} (hR : 0 < R) (hf : Inside R (timePullback Δ f h))
    (hg : Inside R (timePullback Δ f (-h))) (hS : ∀ᶠ i in l, (P (m i)).Cover R (S i))
    (u w : ∀ i, ↥(S i) → E i) (v : ∀ i, E i)
    (hu : ∀ᶠ i in l, ∀ z : ↥(S i),
      ⟪u i z, v i⟫ = cellWeight ν p (P (m i)) R (timePullback Δ f h) z.val)
    (hw : ∀ᶠ i in l, ∀ z : ↥(S i),
      ⟪w i z, v i⟫ = cellWeight ν p (P (m i)) R (timePullback Δ f (-h)) z.val)
    (hv : Tendsto (fun i => ‖v i‖ ^ 2) l (𝓝 (N ^ (2 * Δ - 3) * V))) :
    Tendsto (fun i =>
      (expectation (stdGaussian (E i)) (Mixture.density (mass ν (S i)) (Signal.linear (u i) value))
        (Real.cos ∘ fun y => ⟪v i, y⟫) -
      expectation (stdGaussian (E i)) (Mixture.density (mass ν (S i)) (Signal.linear (w i) value))
        (Real.cos ∘ fun y => ⟪v i, y⟫)) / (2 * h)) l
      (𝓝 (observationAttenuation Δ V N * cosineVariation Δ μ f h)) := by
  have ht := tendsto_projectedCosine (ν := ν) hμ hK hm hR hf hS u v hu
  have ht' := tendsto_projectedCosine (ν := ν) hμ hK hm hR hg hS w v hw
  have hnoise := Real.continuous_exp.continuousAt.tendsto.comp (hv.neg.div_const 2)
  refine (hnoise.mul ((ht.sub ht').div_const (2 * h))).congr' (Eventually.of_forall fun i => ?_)
  exact (Mixture.cosine_quotient (mass ν (S i)) (Signal.linear (u i) value)
    (Signal.linear (w i) value) (v i) h).symm

end UniqueCFT.Observation.Spin
end
