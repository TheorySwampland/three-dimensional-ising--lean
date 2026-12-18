module

public import StressTensor.Local.Score
public import UniqueCFT.Observation.GaussianShift
public import Mathlib.MeasureTheory.Function.L2Space

/-! Exact insertion identity. The score is evaluated on the observed
mixture and the right side uses a separate noise integral for each signal.
Polynomial tests are allowed through their second moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Gaussian UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace ENNReal

variable {Ω E : Type*} [Fintype Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Shifted integrability transferred to the likelihood representation. -/
theorem integrable_shifted (s : E) (F : E → ℝ) (hm : Measurable F)
    (hi : Integrable (fun y => F (y + s)) (stdGaussian E)) :
    Integrable (fun y => kernel s y * F y) (stdGaussian E) := by
  rw [← (isDensity_kernel s).integrable_densityMeasure_iff F, ← map_add_eq_densityMeasure,
    integrable_map_measure hm.aestronglyMeasurable (by fun_prop)]
  exact hi

/-- The physical law of one report with independent standard Gaussian noise. -/
def reportLaw (p : Ω → ℝ) (S : Ω → E) : Measure E :=
  densityMeasure (stdGaussian E) (density p S)

variable (p : Ω → ℝ) (S V : Ω → E)
  (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

include hp h1

theorem probability_report : IsProbabilityMeasure (reportLaw p S) :=
  (isDensity p S hp h1).isProbabilityMeasure

theorem integral_report (F : E → ℝ) (hF : Measurable F)
    (hi : ∀ i, Integrable (fun y => F (y + S i)) (stdGaussian E)) :
    (∫ y, F y ∂reportLaw p S) = ∑ i, p i * ∫ y, F (y + S i) ∂stdGaussian E := by
  rw [reportLaw, (isDensity p S hp h1).integral_densityMeasure]
  simp only [UniqueCFT.Observation.expectation, density, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (integrable_shifted (S i) F hF (hi i)).const_mul (p i))]
  simp_rw [integral_const_mul, integral_kernel_mul_test _ F hF]

theorem memLp_report (F : E → ℝ) (hF : Measurable F)
    (hi : ∀ i, MemLp (fun y => F (y + S i)) 2 (stdGaussian E)) :
    MemLp F 2 (reportLaw p S) := by
  rw [memLp_two_iff_integrable_sq hF.aestronglyMeasurable, reportLaw,
    (isDensity p S hp h1).integrable_densityMeasure_iff]
  simp only [density, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun i _ =>
    (integrable_shifted (S i) (fun y => F y ^ 2) (hF.pow_const _) (hi i).integrable_sq).const_mul (p i)

/-- An arbitrary deterministic translated report, not necessarily drawn
from the model, has a square-integrable score. -/
theorem score_shift_memLp (s : E) :
    MemLp (fun y => score p S V (y + s)) 2 (stdGaussian E) := by
  have hm := ((continuous_score p S V hp h1).comp
    (continuous_id.add (continuous_const (y := s)))).aestronglyMeasurable (μ := stdGaussian E)
  have hb : MemLp (fun y => ∑ i, |⟪V i, y + s - S i⟫|) 2 (stdGaussian E) := by
    apply memLp_finsetSum
    intro i _
    simp only [inner_sub_right, inner_add_right]
    have hv : MemLp (fun y => ⟪V i, y⟫) 2 (stdGaussian E) :=
      IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (V i)) 2 (by simp)
    simpa only [Pi.add_apply, Pi.sub_apply, Real.norm_eq_abs] using
      ((hv.add (memLp_const ⟪V i, s⟫)).sub (memLp_const ⟪V i, S i⟫)).norm
  apply hb.mono' hm
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs]
  exact abs_mean_le p S (fun i => ⟪V i, y + s - S i⟫) hp h1
    (fun i => Finset.single_le_sum (fun j _ => abs_nonneg ⟪V j, y + s - S j⟫)
      (Finset.mem_univ i)) (y + s)

theorem score_memLp : MemLp (score p S V) 2 (reportLaw p S) :=
  memLp_report p S hp h1 _ (continuous_score p S V hp h1).measurable
    (fun i => score_shift_memLp p S V hp h1 (S i))

/-- The exact response against a test, before taking any mesh limit. -/
theorem integral_score_mul (F : E → ℝ) (hF : Measurable F)
    (hL : ∀ i, MemLp (fun w => F (w + S i)) 2 (stdGaussian E)) :
    (∫ y, score p S V y * F y ∂reportLaw p S) =
      ∑ i, p i * ∫ w, ⟪V i, w⟫ * F (w + S i) ∂stdGaussian E := by
  let G (i : Ω) (y : E) := ⟪V i, y - S i⟫ * F y
  have hm (i) : Measurable (G i) :=
    (continuous_const.inner (continuous_id.sub continuous_const)).measurable.mul hF
  have hi (i) : Integrable (fun w => G i (w + S i)) (stdGaussian E) := by
    simp only [G, add_sub_cancel_right]
    exact (IsGaussian.memLp_dual (stdGaussian E) (innerSL ℝ (V i)) 2 (by simp)).integrable_mul
      (hL i)
  have he (y : E) : density p S y * (score p S V y * F y) =
      ∑ i, p i * (kernel (S i) y * G i y) := by
    rw [← mul_assoc, weighted_score p S V y (density_pos p S hp h1 y).ne', Finset.sum_mul]
    simp only [G, mul_assoc]
  rw [reportLaw, (isDensity p S hp h1).integral_densityMeasure]
  simp only [UniqueCFT.Observation.expectation, he]
  rw [integral_finsetSum _ (fun i _ => (integrable_shifted (S i) _ (hm i) (hi i)).const_mul (p i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_kernel_mul_test _ _ (hm i)]
  simp only [G, add_sub_cancel_right]

theorem integral_score_zero : (∫ y, score p S V y ∂reportLaw p S) = 0 := by
  have h := integral_score_mul p S V hp h1 (fun _ => 1) measurable_const
    (fun _ => memLp_const _)
  have h0 (v : E) : (∫ y, ⟪v, y⟫ ∂stdGaussian E) = 0 :=
    integral_strongDual_stdGaussian (innerSL ℝ v)
  simpa only [mul_one, h0, mul_zero, Finset.sum_const_zero] using h

end StressTensor.Local
end
