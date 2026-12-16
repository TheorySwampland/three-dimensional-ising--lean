module

public import UniqueCFT.Observation.SignalGradient
public import UniqueCFT.Observation.SignalProjection

/-! Direct projection of the log likelihood ratio for opposite endpoint
conditions. The site coefficient is exactly the posterior spin-mean
difference, so no compensating endpoint field enters the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory Mixture
open scoped RealInnerProductSpace

variable {Ω Ω' ι : Type*} [Fintype Ω] [Fintype Ω'] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Log likelihood ratio of two finite priors at a common report. -/
def logRatio (p : Ω → ℝ) (q : Ω' → ℝ) (S : Ω → E) (T : Ω' → E) (y : E) : ℝ :=
  Real.log (density p S y) - Real.log (density q T y)

/-- Site coefficient of the log likelihood ratio. -/
def meanGap (p : Ω → ℝ) (q : Ω' → ℝ) (v : ι → E) (σ : ι → Ω → ℝ) (τ : ι → Ω' → ℝ)
    (i : ι) (y : E) : ℝ :=
  mean p (linear v σ) (σ i) y - mean q (linear v τ) (τ i) y

/-- An elementary envelope, independent of the priors and the report. -/
def gapBound (σ : ι → Ω → ℝ) (τ : ι → Ω' → ℝ) (i : ι) : ℝ :=
  (∑ j, |σ i j|) + ∑ k, |τ i k|

variable (p : Ω → ℝ) (q : Ω' → ℝ) (v : ι → E) (σ : ι → Ω → ℝ) (τ : ι → Ω' → ℝ)
  (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
  (hq : ∀ j, 0 ≤ q j) (hq1 : ∑ j, q j = 1)

include hp hp1 hq hq1

theorem contDiff_logRatio (S : Ω → E) (T : Ω' → E) :
    ContDiff ℝ 1 (logRatio p q S T) :=
  (contDiff_log_density p S hp hp1).sub (contDiff_log_density q T hq hq1)

theorem continuous_meanGap (i : ι) : Continuous (meanGap p q v σ τ i) :=
  (contDiff_mean p _ _ hp hp1).continuous.sub (contDiff_mean q _ _ hq hq1).continuous

theorem abs_meanGap_le (i : ι) (y : E) :
    |meanGap p q v σ τ i y| ≤ gapBound σ τ i := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · exact abs_mean_le p _ _ hp hp1
      (fun j => Finset.single_le_sum (fun k _ => abs_nonneg (σ i k)) (Finset.mem_univ j)) y
  · exact abs_mean_le q _ _ hq hq1
      (fun j => Finset.single_le_sum (fun k _ => abs_nonneg (τ i k)) (Finset.mem_univ j)) y

theorem fderiv_logRatio (y : E) :
    fderiv ℝ (logRatio p q (linear v σ) (linear v τ)) y =
      innerSL ℝ (∑ i, meanGap p q v σ τ i y • v i) := by
  change fderiv ℝ ((Real.log ∘ density p (linear v σ)) -
      (Real.log ∘ density q (linear v τ))) y = _
  rw [fderiv_sub ((contDiff_log_density p _ hp hp1).differentiable (by simp) y)
    ((contDiff_log_density q _ hq hq1).differentiable (by simp) y),
    fderiv_log_density σ p v hp hp1, fderiv_log_density τ q v hq hq1]
  simp only [meanGap, sub_smul, Finset.sum_sub_distrib, map_sub]

variable {v}

theorem Orthogonal.fderiv_logRatio_apply (hv : Orthogonal v) (i : ι) (y : E) :
    fderiv ℝ (logRatio p q (linear v σ) (linear v τ)) y (v i) =
      meanGap p q v σ τ i y * ‖v i‖ ^ 2 := by
  rw [fderiv_logRatio p q v σ τ hp hp1 hq hq1, innerSL_apply_apply, real_inner_comm,
    hv.inner_sum]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A uniform log ratio bound controls the total squared response, also
after adding an arbitrary true signal to the noise. -/
theorem Orthogonal.sum_sq_integral_meanGap_le (hv : Orthogonal v) {C : ℝ}
    (hC : ∀ y, |logRatio p q (linear v σ) (linear v τ) y| ≤ C) (a : E) :
    (∑ i, ‖v i‖ ^ 2 * (∫ y, meanGap p q v σ τ i (y + a) ∂stdGaussian E) ^ 2) ≤ C ^ 2 :=
  hv.sum_sq_integral_gradient_le _ _ (gapBound σ τ)
    (contDiff_logRatio p q hp hp1 hq hq1 _ _) hC
    (fun i => (continuous_meanGap p q v σ τ hp hp1 hq hq1 i).measurable)
    (abs_meanGap_le p q v σ τ hp hp1 hq hq1)
    (fderiv_logRatio p q v σ τ hp hp1 hq hq1) a

end UniqueCFT.Observation.Signal
end
