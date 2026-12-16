module

public import UniqueCFT.Entropy.Loop.Corner.FlatFront
public import UniqueCFT.Entropy.Loop.Corner.StripRate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! The strip rate converges to twice the integrated right-angle cost.
In particular, the half-disk bound alone supplies the needed uniform
upper bound on the strip rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M H K : ℝ}

theorem flatRead_integral (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hH : 0 < H) : stripRate S H = 2 * ∫ x in Ioo 0 (H/2), flatRead S H x := by
  have ha : Measurable (0 : ℝ → ℝ) := measurable_const
  have hi : IntegrableOn (flatRead S H) (Ioo 0 H) := by
    unfold flatRead
    simpa only [Pi.zero_apply,neg_zero] using integrable_front hs.site H ha
  have hb : (∫ y in Ioo 0 H, flatRead S H y) = stripRate S H := by
    simpa only [Pi.zero_apply,neg_zero,flatRead] using
      front_integral hs hH ha ⟨0,fun _ _ => by simp⟩ (untied_flat H)
  have hl : IntervalIntegrable (flatRead S H) volume 0 (H/2) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (half_pos hH).le).mpr
      (hi.mono_set (Ioo_subset_Ioo_right (half_le_self hH.le)))
  have hr : IntervalIntegrable (flatRead S H) volume (H/2) H :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (half_le_self hH.le)).mpr
      (hi.mono_set (Ioo_subset_Ioo_left (half_pos hH).le))
  have hd := intervalIntegral.integral_comp_sub_left (a := 0) (b := H/2) (flatRead S H) H
  simp only [flatRead_reflect hf, sub_zero, sub_half] at hd
  rw [← hb,setIntegral_congr_set Ioo_ae_eq_Ioc,setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le hH.le,
    ← intervalIntegral.integral_of_le (half_pos hH).le,
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, ← hd, two_mul]

theorem flatRead_integral_limit (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K) :
    Tendsto (stripRate S) atTop (𝓝 (2 * ∫ x in Ioi 0, Lo S (π/2) x)) := by
  let F (H : ℝ) := (Ioo 0 (H/2)).indicator (flatRead S H)
  have hu := integrable_ray_bound hK (show 0 < (1:ℝ) from one_pos)
  simp only [mul_one] at hu
  have ht : Tendsto (fun H => ∫ x in Ioi 0, F H x) atTop
      (𝓝 (∫ x in Ioi 0, Lo S (π/2) x)) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := F) (f := Lo S (π/2))
      (μ := volume.restrict (Ioi 0)) (fun x => K * (1+log (2+x)) / (1+x)^2)
    · exact .of_forall fun H =>
        ((measurable_flatRead S H).indicator measurableSet_Ioo).aestronglyMeasurable
    · refine .of_forall fun H => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      unfold F
      by_cases h : y ∈ Ioo 0 (H/2)
      · rw [indicator_of_mem h,Real.norm_eq_abs]
        exact (flatRead_half hs.submod hs.site he h.2.le).trans (hh y hy)
      rw [indicator_of_notMem h,norm_zero]
      exact (abs_nonneg _).trans ((Lo_half hs.submod hs.site he
        ⟨pi_div_two_pos,le_rfl⟩ (le_refl y)).trans (hh y hy))
    · exact hu
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine (flatRead_limit hs.submod hs.site hf y).congr' ?_
    filter_upwards [eventually_gt_atTop (2*y)] with H hH
    exact (indicator_of_mem (show y ∈ Ioo 0 (H/2) from
      ⟨hy,by linarith only [hH]⟩) (flatRead S H)).symm
  refine (ht.const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with H hH
  unfold F
  rw [flatRead_integral hs hf hH,setIntegral_indicator measurableSet_Ioo,
    inter_eq_right.mpr (show Ioo 0 (H/2) ⊆ Ioi 0 from fun _ h => h.1)]

theorem integral_Lo_right (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K) :
    (∫ x in Ioi 0, Lo S (π/2) x) = stripCeiling S / 2 := by
  have ht := flatRead_integral_limit hs hf he hK hh
  have hb : BddAbove (stripRate S '' Ioi 0) := by
    refine ⟨2 * ∫ x in Ioi 0, Lo S (π/2) x,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop w] with t ht
    exact hs.monotone hw ((show 0 < w from hw).trans_le ht) ht
  linarith only [tendsto_nhds_unique ht (tendsto_stripCeiling hs.monotone hb)]

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
