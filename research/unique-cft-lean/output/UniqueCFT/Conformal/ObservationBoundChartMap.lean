module

public import UniqueCFT.Conformal.ObservationBoundChartPullback
public import UniqueCFT.Conformal.ObservationBoundSignalCentered
public import UniqueCFT.Observation.MaskKernel

/-! Strong convergence of a sampled moment in a fixed regular special
chart. Compactness supplies all constants at fixed observation geometry.
There is no need to differentiate a microscopic convergence estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Tiling

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Sampling
open scoped Topology

variable {D : Set (Point 2)} {b z x : Point 2}

/-- The physical volume after a regular chart is dominated by a finite
multiple of volume on a sufficiently large ball. -/
theorem centeredMap_pullback (hd : IsCompact D)
    (hr : ∀ x ∈ D, 0 < centeredDenom z b x) :
    ∃ R C : ℝ, 0 < R ∧ Probe.Pullback (volume.restrict D) (localVolume R)
      (centeredMap z b) C := by
  have hc : ContinuousOn (centeredMap z b) D :=
    fun x hx => (hasFDerivAt_centeredMap (hr x hx)).continuousAt.continuousWithinAt
  have hh : Continuous (centeredDenom z b) := by
    unfold centeredDenom specialDenom sqLength dotProduct
    fun_prop
  obtain ⟨R, hR⟩ := hd.exists_bound_of_continuousOn hc
  obtain ⟨C, hC⟩ := hd.exists_bound_of_continuousOn hh.continuousOn
  have hm : Measurable (centeredMap z b) := by
    unfold centeredMap specialMap specialDenom sqLength dotProduct
    fun_prop
  let J := max 1 C
  have hj : 0 < J := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 R, J ^ 3, zero_lt_one.trans_le (le_max_left _ _),
    Probe.Pullback.of_det (g' := fun x => specialDifferential b (x - z)) hd.measurableSet hm
      (fun _ hx _ hy he => centeredMap_injective (hr _ hx) (hr _ hy) he)
      (fun x hx => (hasFDerivAt_centeredMap (hr x hx)).hasFDerivWithinAt) ?_ (by positivity) ?_⟩
  · intro x hx
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hR _ hx).trans (le_max_right _ _))
  · intro x hx
    rw [abs_det_specialDifferential (hr x hx), ← mul_pow]
    apply one_le_pow₀
    rw [← div_eq_mul_inv]
    exact (one_le_div (hr x hx)).mpr
      ((le_abs_self _).trans ((hC x hx).trans (le_max_right _ _)))

/-- The spatial kernel of a sampled signal, in centered coordinates. -/
def sampledChartKernel (ν : CriticalState) (p : NormalizationTest) {a : ℝ} (P : Grid a)
    (dose : Point 2 → ℝ) (Δ : ℝ) (z b : Point 2) (k : ℕ) (x : Config 2 k) : ℝ :=
  (∏ i, dose (x i) * centeredDenom z b (x i) ^ (-Δ)) *
    spinMomentDensity ν p a (P.site ∘ centeredMap z b ∘ x)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {P : ∀ n, Grid (mesh n)} {μ : FieldLaw} {K : CorrelationKernel}

/-- Discontinuities of the deterministic dose do not affect the
square-error estimate. -/
theorem tendsto_sampledChartKernel (ht : SampledMomentLimit ν p K P)
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hK : RepresentsSeparatedMoments μ K)
    (hd : IsCompact D) (hr : ∀ x ∈ D, 0 < centeredDenom z b x)
    {dose : Point 2 → ℝ} (hm : Measurable dose) {B : ℝ} (hb : ∀ x, |dose x| ≤ B)
    (Δ : ℝ) (k : ℕ) :
    SqApproximation (Measure.pi (fun _ : Fin k => volume.restrict D))
      (fun n => sampledChartKernel ν p (P n) dose Δ z b k)
      (fun x => (∏ i, dose (x i) * centeredDenom z b (x i) ^ (-Δ)) *
        K k (centeredMap z b ∘ x)) := by
  obtain ⟨R, C, hR, hT⟩ := centeredMap_pullback hd hr
  have hh : Continuous (centeredDenom z b) := by
    unfold centeredDenom specialDenom sqLength dotProduct
    fun_prop
  have hc : ContinuousOn (fun x => centeredDenom z b x ^ (-Δ)) D :=
    fun x hx => (hh.continuousAt.rpow_const (Or.inl (hr x hx).ne')).continuousWithinAt
  obtain ⟨A, ha⟩ := hd.exists_bound_of_continuousOn hc
  have : IsFiniteMeasure (volume.restrict D) :=
    isFiniteMeasure_restrict.mpr hd.measure_lt_top.ne
  apply ht.pullback hμ hK hR hT (fun x => dose x * centeredDenom z b x ^ (-Δ))
    (hm.mul (hh.measurable.pow_const _)) (B := B * A)
  filter_upwards [ae_restrict_mem hd.measurableSet] with x hx
  rw [abs_mul]
  exact mul_le_mul (hb x) (ha x hx) (abs_nonneg _) ((abs_nonneg _).trans (hb x))

end UniqueCFT.Observation.Tiling
end
