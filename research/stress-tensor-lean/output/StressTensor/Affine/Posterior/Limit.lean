module

public import StressTensor.Affine.Posterior.Finite
public import StressTensor.Affine.Posterior.Fatou
public import StressTensor.Local.Screen.Thermodynamic

/-! Pointwise convergence of both reports and the quotient that defines
the conditional observation, with the test domain kept fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Filter MeasureTheory ProbabilityTheory UniqueCFT.Overlap
open UniqueCFT.Observation UniqueCFT.Observation.Mixture Local.Screen
open scoped Topology

variable (ν : CriticalState) (D : Finset Site) (a b w : Site → ℝ)

def conditional : Space D × Space D → ℝ :=
  conditionalDensity (posterior (prior ν D) (signal D b)) (signal D w)

theorem conditional_pos (z : Space D × Space D) : 0 < conditional ν D b w z :=
  density_pos _ _ (posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D) z.1)
    (sum_posterior _ _ (prior_nonneg ν D) (prior_total ν D) z.1) z.2

theorem integral_pair (y t : Space D) :
    (∫ σ, likelihood D w t σ * likelihood D b y σ ∂ν.val.toMeasure) =
    density (prior ν D * (fun ω => Gaussian.kernel (signal D w ω) t)) (signal D b) y := by
  simpa only [likelihood, signal_read, density, Pi.mul_apply, mul_assoc] using!
    integral_state ν D (fun ω => Gaussian.kernel (signal D w ω) t *
      Gaussian.kernel (signal D b ω) y)

theorem tendsto_conditional (z : Space D × Space D) :
    Tendsto (fun n => boxConditional D b w n z) atTop (𝓝 (conditional ν D b w z)) := by
  have hu := weighted_tendsto ν D b z.1 (likelihood_local D w z.2)
  rw [integral_pair] at hu
  have h := hu.div (tendsto_density ν D b z.1)
    (density_pos _ _ (prior_nonneg ν D) (prior_total ν D) z.1).ne'
  change Tendsto _ _ (𝓝 (Mixture.mean (prior ν D) (signal D b)
    (fun ω => Gaussian.kernel (signal D w ω) z.2) z.1))
  rw [mean_eq_div, Pi.div_apply]
  refine h.congr' ?_
  filter_upwards [eventually_subset_box D] with n hn
  change _ = Mixture.mean (Gibbs.gridPrior (box n)) (inputSignal (sensor D b n))
    (fun ω => Gaussian.kernel (inputSignal (sensor D w n) ω) z.2) z.1
  rw [mean_eq_div, Pi.div_apply]
  simp only [input_eq D w n hn]
  rfl

theorem box_pos (n : ℕ) (z : Space D × Space D) : 0 < boxConditional D b w n z :=
  density_pos (exteriorPrior (sensor D b n) z.1) (inputSignal (sensor D w n))
    (exteriorPrior_nonneg _ z.1) (exteriorPrior_sum _ z.1) z.2

theorem transfer {p K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ n, RpowBound ((inputLaw (sensor D a n)).prod (stdGaussian (Space D)))
      (boxConditional D b w n) p K) :
    RpowBound ((Local.reportLaw (prior ν D) (signal D a)).prod (stdGaussian (Space D)))
      (conditional ν D b w) p K := by
  apply product_limit (stdGaussian (Space D)) (q := boxDensity D a) (F := boxConditional D b w)
    hK (isDensity (prior ν D) (signal D a) (prior_nonneg ν D) (prior_total ν D))
    _ (conditional_pos ν D b w) _ (box_pos D b w) _ _
    (tendsto_density ν D a) (tendsto_conditional ν D b w) hb
  · exact measurable_conditionalDensity _ _ (measurable_posterior _ _)
  · exact fun n => measurable_conditionalDensity _ _ (measurable_exteriorPrior _)
  · exact fun n => isDensity _ _ (Gibbs.gridPrior_nonneg _) (Gibbs.gridPrior_sum _)
  · exact fun n => (continuous_density _ _).measurable

end StressTensor.Affine.Posterior
end
