module

public import UniqueCFT.Entropy.Loop.Corner.ProfileHalf
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Removing the truncation on the first quarter of the profile.
The finite part uses the site bound, while on the rest the half-disk
estimate gives an integrable majorant independent of strip width. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M K s β y T : ℝ}

private def firstBound (M K s y : ℝ) :=
  (Ioc 0 (4*s)).indicator (fun _ => M) y + K*(1+log (2+y/2))/(1+y/2)^2

private theorem integrable_firstBound (hK : 0 ≤ K) (M s : ℝ) :
    IntegrableOn (firstBound M K s) (Ioi 0) := by
  have hu := integrable_ray_bound hK (by norm_num : 0 < (1/2:ℝ))
  simp only [← div_eq_mul_one_div] at hu
  have hi := (integrableOn_const (C := M)
    (show volume (Ioc 0 (4*s)) ≠ ⊤ by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    measurableSet_Ioc
  exact (hi.integrableOn (s := Ioi 0)).add hu

private theorem reading_bound (h : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2))
    (hy : 0 < y) (ht : y ≤ T/2) : |reading S s β T y| ≤ firstBound M K s y := by
  unfold firstBound
  rcases le_or_gt y (4*s) with h₁|h₁
  · rw [indicator_of_mem (show y ∈ Ioc 0 (4*s) from ⟨hy,h₁⟩)]
    have hp := log_nonneg (by linarith only [hy] : 1 ≤ 2+y/2)
    exact (rootCost_bound h.site _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [indicator_of_notMem (show y ∉ Ioc 0 (4*s) from fun hy' => h₁.not_ge hy'.2),zero_add]
  exact (first_half h he hs hb h₁ ht).trans (hh _ (half_pos hy))

private theorem first_cost_bound (h : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2))
    (hy : 0 < y) : |rootCost S (left s β) (-point s β y)| ≤ firstBound M K s y := by
  apply le_of_tendsto (first_reading_limit h hs hb y).abs
  filter_upwards [eventually_ge_atTop (2*y)] with T hT
  exact reading_bound h he hK hh hs hb hy (by linarith only [hT])

theorem integrable_first (h : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    IntegrableOn (fun y => rootCost S (left s β) (-point s β y)) (Ioi 0) := by
  have hm : Measurable (fun y => rootCost S (left s β) (-point s β y)) :=
    measurable_rootCost S (K := fun _ => left s β)
      (measurable_snd (left_measurableSet _ _))
      (measurable_point measurable_const measurable_const measurable_id').neg
  refine Integrable.mono' (integrable_firstBound hK M s) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [Real.norm_eq_abs]
  exact first_cost_bound h he hK hh hs hb hy

theorem first_limit (h : StripEntropy S M) (he : ExteriorDecay S)
    (hK : 0 ≤ K) (hh : Step.HalfBound S K) (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    Tendsto (fun T => ∫ y in Ioo 0 (T/2), reading S s β T y) atTop
      (𝓝 (∫ y in Ioi 0, rootCost S (left s β) (-point s β y))) := by
  let F (T : ℝ) := (Ioo 0 (T/2)).indicator (reading S s β T)
  let f (y : ℝ) := rootCost S (left s β) (-point s β y)
  have ht : Tendsto (fun T => ∫ y in Ioi 0, F T y) atTop (𝓝 (∫ y in Ioi 0, f y)) := by
    apply tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioi 0))
      (F := F) (f := f) (firstBound M K s)
    · exact .of_forall fun T =>
        ((measurable_reading S s β T).indicator measurableSet_Ioo).aestronglyMeasurable
    · refine .of_forall fun T => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      unfold F
      by_cases ht : y ∈ Ioo 0 (T/2)
      · rw [indicator_of_mem ht,Real.norm_eq_abs]
        exact reading_bound h he hK hh hs hb hy ht.2.le
      rw [indicator_of_notMem ht,norm_zero]
      exact (abs_nonneg _).trans (first_cost_bound h he hK hh hs hb hy)
    · exact integrable_firstBound hK M s
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine (first_reading_limit h hs hb y).congr' ?_
    filter_upwards [eventually_gt_atTop (2*y)] with T hT
    exact (indicator_of_mem (show y ∈ Ioo 0 (T/2) from
      ⟨hy,by linarith only [hT]⟩) (reading S s β T)).symm
  refine ht.congr' (.of_forall fun T => ?_)
  unfold F
  rw [setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo 0 (T/2) ⊆ Ioi 0 from fun _ h => h.1)]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
