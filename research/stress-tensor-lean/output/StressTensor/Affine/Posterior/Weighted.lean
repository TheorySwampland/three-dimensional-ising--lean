module

public import StressTensor.Affine.Posterior.Basic
public import StressTensor.Affine.Collision.Environment

/-! The exterior sample space may contain additional records. Only the
law of its projection to the original report is fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Posterior

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter ProbabilityTheory MeasureTheory
open UniqueCFT.Observation UniqueCFT.Observation.Mixture
open Translation (IntegralBound)

variable {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    {ρ : Measure Y} {μ : Measure Z} {K : ℝ}

theorem pullback {U : Y → Z} {g : Z → ℝ} {p : ℝ}
    (hu : MeasurePreserving U ρ μ) (hg : Measurable g) (h : RpowBound μ g p K) :
    RpowBound ρ (g ∘ U) p K := by
  have hm := (hg.pow_const p).aestronglyMeasurable (μ := μ)
  refine ⟨(hu.integrable_comp hm).mpr h.integrable, ?_⟩
  have hl := h.integral_le
  rw [← hu.map_eq, integral_map hu.aemeasurable (hg.pow_const p).aestronglyMeasurable] at hl
  exact hl

private theorem twice {f g : Y → ℝ} (mf : Measurable f) (hf : ∀ y, 0 ≤ f y)
    (h : ∀ y, f y ≤ 2 * g y) (hg : RpowBound ρ g 2 K) : RpowBound ρ f 2 (4 * K) := by
  have hi : IntegralBound ρ (fun y => g y ^ 2) K :=
    ⟨by simpa only [Real.rpow_two] using hg.integrable,
      by simpa only [Real.rpow_two] using hg.integral_le⟩
  have hb : IntegralBound ρ (fun y => f y ^ 2) (4 * K) :=
    (hi.scale (by norm_num : (0:ℝ) ≤ 4)).mono (mf.pow_const 2) (fun _ => sq_nonneg _)
      (fun y => (pow_le_pow_left₀ (hf _) (h y) 2).trans_eq (by rw [mul_pow]; norm_num))
  exact ⟨by simpa only [Real.rpow_two] using hb.integrable,
    by simpa only [Real.rpow_two] using hb.le⟩

variable {ν : CriticalState} {D : Finset Site} {b b' : Site → ℝ}
    {s : ℕ} {l : ℝ} {o : Site} {T : Finset ↥D}
    {U : Y → Space D} {w : Y → State D → ℝ}

theorem reweight [IsProbabilityMeasure ρ]
    (hu : MeasurePreserving U ρ (Norm.outerLaw ν D b (Norm.patch D s l o) T))
    (hw : Collision.Reweight ν D b s l o U w)
    (hK : RpowBound
      ((Norm.outerLaw ν D b (Norm.patch D s l o) T).prod (stdGaussian (Space D)))
      (conditionalDensity (Norm.outerPrior ν D b (Norm.patch D s l o)) (signal D b')) 2 K) :
    RpowBound (ρ.prod (stdGaussian (Space D)))
      (conditionalDensity (Collision.weights ν D b s l o U w) (signal D b')) 2 (4 * K) := by
  let B := Norm.patch D s l o
  let : IsProbabilityMeasure (Norm.outerLaw ν D b B T) :=
    Local.probability_report _ _ (prior_nonneg ν D) (prior_total ν D)
  have hr := hu.prod (MeasurePreserving.id (stdGaussian (Space D)))
  have hm := measurable_conditionalDensity (Norm.outerPrior ν D b B)
    (signal D b') (measurable_posterior _ _)
  apply twice (measurable_conditionalDensity _ _ (hw.posterior_measurable hu.measurable))
    (fun z => (density_pos _ _ (hw.posterior_nonneg z.1) (hw.total z.1) z.2).le)
    _ (pullback hr hm hK)
  intro z
  change _ ≤ 2 * ∑ ω, Norm.outerPrior ν D b B (U z.1) ω * Gaussian.kernel (signal D b' ω) z.2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [← mul_assoc, mul_comm 2]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hw.bound z.1 ω)
      (posterior_nonneg _ _ (prior_nonneg ν D) (prior_total ν D) _ _))
    (Gaussian.kernel_pos _ _).le

end StressTensor.Affine.Posterior
end
