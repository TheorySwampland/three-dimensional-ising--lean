module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! Second-moment bounds under weak convergence. -/

@[expose] public section
namespace NonzeroQFT

open Filter MeasureTheory
open scoped BoundedContinuousFunction ENNReal Topology

/-- A uniform second-moment bound for a continuous real function passes to the weak limit. -/
theorem integrable_sq_and_integral_le_of_tendsto
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μs : ℕ → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {g : X → ℝ} {C : ℝ}
    (hμ : Tendsto μs atTop (𝓝 μ)) (hg : Continuous g)
    (hint : ∀ j, Integrable (fun x => (g x) ^ 2) (μs j).toMeasure)
    (hbound : ∀ j, ∫ x, (g x) ^ 2 ∂(μs j).toMeasure ≤ C) :
    Integrable (fun x => (g x) ^ 2) μ.toMeasure ∧ ∫ x, (g x) ^ 2 ∂μ.toMeasure ≤ C := by
  let clip (n : ℕ) : X →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min ((g x) ^ 2) (n : ℝ)) ((hg.pow 2).min continuous_const) (n : ℝ)
      (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (sq_nonneg _) (Nat.cast_nonneg _))]
        exact min_le_right _ _)
  have hclip_nonneg (n : ℕ) (x : X) : 0 ≤ clip n x :=
    le_min (sq_nonneg _) (Nat.cast_nonneg _)
  have hclip_bound (n : ℕ) : ∫ x, clip n x ∂μ.toMeasure ≤ C := by
    apply le_of_tendsto' (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ (clip n))
    intro j
    exact (integral_mono ((clip n).integrable (μs j).toMeasure) (hint j)
      (fun x => min_le_left _ _)).trans (hbound j)
  have hsup (x : X) : (⨆ n, ENNReal.ofReal (clip n x)) = ENNReal.ofReal ((g x) ^ 2) := by
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
    obtain ⟨n, hn⟩ := exists_nat_ge ((g x) ^ 2)
    have hclip : clip n x = (g x) ^ 2 := min_eq_left hn
    rw [← hclip]
    exact le_iSup (fun m => ENNReal.ofReal (clip m x)) n
  have hfinite : ∫⁻ x, ENNReal.ofReal ((g x) ^ 2) ∂μ.toMeasure ≤ ENNReal.ofReal C := by
    simp_rw [← hsup]
    rw [lintegral_iSup (fun n => (clip n).continuous.measurable.ennreal_ofReal)]
    · refine iSup_le fun n => ?_
      rw [← ofReal_integral_eq_lintegral_ofReal ((clip n).integrable μ.toMeasure)
        (Eventually.of_forall (hclip_nonneg n))]
      exact ENNReal.ofReal_le_ofReal (hclip_bound n)
    · intro n m hnm x
      exact ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hnm))
  have hnonneg (x : X) : 0 ≤ (g x) ^ 2 := sq_nonneg _
  have hC : 0 ≤ C := (integral_nonneg hnonneg).trans (hbound 0)
  have hlimit : Integrable (fun x => (g x) ^ 2) μ.toMeasure :=
    (lintegral_ofReal_ne_top_iff_integrable (hg.pow 2).measurable.aestronglyMeasurable
      (Eventually.of_forall hnonneg)).mp ((hfinite.trans_lt ENNReal.ofReal_lt_top).ne)
  refine ⟨hlimit, (ENNReal.ofReal_le_ofReal_iff hC).mp ?_⟩
  rwa [ofReal_integral_eq_lintegral_ofReal hlimit (Eventually.of_forall hnonneg)]

end NonzeroQFT
