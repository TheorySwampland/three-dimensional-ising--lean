module

public import UniqueCFT.Analysis.Abel.Weight
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The half-line kernels themselves have infinite mass. A difference of
two translates has two pieces of equal finite mass. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Filter Real Set
open scoped Topology

variable {d : ℝ}

private theorem tail_limit (hd : 0 ≤ d) :
    Tendsto (fun u : ℝ => 2 * (√u - √(u + d))) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => √u + √(u + d)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right (sqrt_nonneg _)) tendsto_sqrt_atTop
  refine (show Tendsto (fun u : ℝ => -(2 * d) / (√u + √(u + d))) atTop (𝓝 0)
    from tendsto_const_nhds.div_atTop ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  apply (div_eq_iff (by positivity : √u + √(u + d) ≠ 0)).mpr
  nlinarith [sq_sqrt hu.le, sq_sqrt (add_nonneg hu.le hd)]

/-- Exact mass of the tail, obtained before taking an infinite limit. -/
theorem kernel_difference_tail (hd : 0 ≤ d) :
    IntegrableOn (fun u => kernel u - kernel (u + d)) (Ioi 0) ∧
    (∫ u in Ioi (0 : ℝ), kernel u - kernel (u + d)) = 2 * √d := by
  let F := fun u : ℝ => 2 * (√u - √(u + d))
  have hc : ContinuousWithinAt F (Ici 0) 0 := by unfold F; fun_prop
  have he (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : HasDerivAt F (kernel u - kernel (u + d)) u := by
    have hu' : 0 < u := hu
    have hv := add_pos_of_pos_of_nonneg hu' hd
    convert ((hasDerivAt_sqrt hu'.ne').sub
      (((hasDerivAt_id' u).add_const d).sqrt hv.ne')).const_mul 2 using 1
    unfold kernel
    ring
  have hp (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) : 0 ≤ kernel u - kernel (u + d) :=
    sub_nonneg.mpr (kernel_antitone hu (le_add_of_nonneg_right hd))
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc he hp (tail_limit hd), ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc he hp (tail_limit hd)]
  simp [F]

/-- The L¹ norm of a difference of two one-sided kernels equals four times
the square root of their separation. -/
theorem kernel_difference (hd : 0 ≤ d) :
    Integrable (fun u => kernel u - kernel (u + d)) ∧
    (∫ u, |kernel u - kernel (u + d)|) = 4 * √d := by
  let f := fun u => kernel u - kernel (u + d)
  have hdn : -d ≤ (0 : ℝ) := neg_nonpos.mpr hd
  have hz (u : ℝ) (hu : u ∉ Ioi (-d)) : f u = 0 := by
    have hu' : u ≤ -d := not_lt.mp hu
    simp only [f, kernel_zero (hu'.trans hdn), kernel_zero (show u + d ≤ 0 by linarith), sub_zero]
  have hb := kernel_interval hdn
  simp only [sub_neg_eq_add, zero_add] at hb
  obtain ⟨hi, he⟩ := kernel_difference_tail hd
  have hl : IntegrableOn f (Ioc (-d) 0) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    refine hb.1.neg.congr_fun ?_ measurableSet_Ioo
    intro u hu
    simp [f, kernel_zero hu.2.le]
  have hs : Function.support f ⊆ Ioi (-d) :=
    fun u hu => by_contra fun h => hu (hz u h)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hs).mp ?_, ?_⟩
  · rw [← Ioc_union_Ioi_eq_Ioi hdn]
    exact hl.union hi
  · change (∫ u, |f u|) = _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Ioi (-d)) (f := fun u => |f u|) (fun u hu => by simp [hz u hu]),
      ← Ioc_union_Ioi_eq_Ioi hdn,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hl.abs hi.abs,
      integral_Ioc_eq_integral_Ioo]
    have hr : (∫ u in Ioi (0 : ℝ), |f u|) = 2 * √d := by
      refine Eq.trans (setIntegral_congr_fun measurableSet_Ioi ?_) he
      exact fun u hu => abs_of_nonneg (sub_nonneg.mpr
        (kernel_antitone hu (le_add_of_nonneg_right hd)))
    have hleft : (∫ u in Ioo (-d) 0, |f u|) = 2 * √d := by
      refine Eq.trans (setIntegral_congr_fun measurableSet_Ioo ?_) hb.2
      intro u hu
      simp only [f, kernel_zero hu.2.le, zero_sub, abs_neg, abs_of_nonneg (kernel_nonneg _)]
    rw [hleft, hr]
    ring

private theorem kernel_diff_of_le {x x' : ℝ} (hx : x ≤ x') :
    Integrable (fun r => kernel (x' - r) - kernel (x - r)) := by
  have hi := (kernel_difference (sub_nonneg.mpr hx)).1.neg
  have hc := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hi
  convert hc using 1
  funext r
  change _ = -(kernel (x - r) - kernel (x - r + (x' - x)))
  rw [neg_sub, show x - r + (x' - x) = x' - r by ring]

theorem kernel_diff_integrable (x x' : ℝ) :
    Integrable (fun r => kernel (x' - r) - kernel (x - r)) := by
  rcases le_total x x' with hx | hx
  · exact kernel_diff_of_le hx
  · convert (kernel_diff_of_le hx).neg using 1
    funext r
    exact (neg_sub _ _).symm

theorem kernel_diff_integrable_right (x x' : ℝ) :
    Integrable (fun r => kernel (r - x') - kernel (r - x)) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
    (kernel_diff_integrable (-x) (-x'))
  simpa only [Function.comp_def, neg_sub_neg] using h

end UniqueCFT.Abel
end
