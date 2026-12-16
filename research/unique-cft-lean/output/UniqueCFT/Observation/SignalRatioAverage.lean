module

public import UniqueCFT.Observation.SignalRatio
public import UniqueCFT.Observation.SignalAverage

/-! Averaged response under a mismatched input. Both endpoint priors may
depend on the external record, which may also contain the true signal.
Only the interior noise is independent of that record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal

open MeasureTheory ProbabilityTheory Mixture

variable {X : Type*} [MeasurableSpace X] {Ω Ω' ι : Type*}
  [Fintype Ω] [Fintype Ω'] [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Jensen's inequality for a joint record with the inner integral
already estimated. No uniform bound on the number of coordinates is needed. -/
theorem sum_sq_integral_prod_le {Y : Type*} [MeasurableSpace Y]
    (ρ : Measure X) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (w : ι → ℝ) (H : ι → X × Y → ℝ) (b : ι → ℝ) {K : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, Measurable (H i))
    (hb : ∀ i z, |H i z| ≤ b i)
    (hK : ∀ᵐ x ∂ρ, ∑ i, w i * (∫ y, H i (x, y) ∂ν) ^ 2 ≤ K) :
    (∑ i, w i * (∫ z, H i z ∂ρ.prod ν) ^ 2) ≤ K := by
  have hi (i : ι) : Integrable (H i) (ρ.prod ν) := by
    refine Integrable.of_bound (hm i).aestronglyMeasurable (b i) ?_
    exact Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i z
  have hH (i : ι) : MemLp (fun x => ∫ y, H i (x, y) ∂ν) 2 ρ := by
    refine MemLp.of_bound (hi i).aestronglyMeasurable.integral_prod_right'
      (b i) (Filter.Eventually.of_forall fun x => ?_)
    have hbound : ∀ᵐ y ∂ν, ‖H i (x, y)‖ ≤ b i :=
      Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb i _
    simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hbound
  have he (i : ι) := integral_prod _ (hi i)
  simp only [he]
  exact sum_sq_integral_le ρ w _ hw hH hK

variable [FiniteDimensional ℝ E] (p : X → Ω → ℝ) (q : X → Ω' → ℝ) (v : ι → E)
  (σ : ι → Ω → ℝ) (τ : ι → Ω' → ℝ) (a : X → E)
  (mp : ∀ i, Measurable fun x => p x i) (mq : ∀ j, Measurable fun x => q x j)
  (ma : Measurable a)

include mp mq ma

theorem measurable_meanGap_shift (i : ι) :
    Measurable (fun z : X × E => meanGap (p z.1) (q z.1) v σ τ i (z.2 + a z.1)) :=
  (measurable_mean_param (fun z : X × E => p z.1) (linear v σ) (σ i) _
    (fun j => (mp j).comp measurable_fst) (measurable_snd.add (ma.comp measurable_fst))).sub
    (measurable_mean_param (fun z : X × E => q z.1) (linear v τ) (τ i) _
      (fun j => (mq j).comp measurable_fst) (measurable_snd.add (ma.comp measurable_fst)))

variable {v}
  (ρ : Measure X) [IsProbabilityMeasure ρ]
  (hp : ∀ x i, 0 ≤ p x i) (hp1 : ∀ x, ∑ i, p x i = 1)
  (hq : ∀ x j, 0 ≤ q x j) (hq1 : ∀ x, ∑ j, q x j = 1)

include hp hp1 hq hq1

theorem Orthogonal.sum_sq_integral_meanGap_average_le (hv : Orthogonal v) {C : ℝ}
    (hC : ∀ᵐ x ∂ρ, ∀ y, |logRatio (p x) (q x) (linear v σ) (linear v τ) y| ≤ C) :
    (∑ i, ‖v i‖ ^ 2 * (∫ z : X × E, meanGap (p z.1) (q z.1) v σ τ i (z.2 + a z.1)
      ∂ρ.prod (stdGaussian E)) ^ 2) ≤ C ^ 2 :=
  sum_sq_integral_prod_le ρ (stdGaussian E) (fun i => ‖v i‖ ^ 2) _ (gapBound σ τ)
    (fun _ => sq_nonneg _) (measurable_meanGap_shift p q v σ τ a mp mq ma)
    (fun i z => abs_meanGap_le _ _ _ _ _ (hp z.1) (hp1 z.1) (hq z.1) (hq1 z.1) i _)
    (hC.mono fun x hx => hv.sum_sq_integral_meanGap_le (p x) (q x) σ τ
      (hp x) (hp1 x) (hq x) (hq1 x) hx (a x))

end UniqueCFT.Observation.Signal
end
