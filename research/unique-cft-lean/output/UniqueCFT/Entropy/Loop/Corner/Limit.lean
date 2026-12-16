module

public import UniqueCFT.Entropy.Loop.Corner.Ray
public import UniqueCFT.Entropy.Loop.Corner.Mass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two straight pieces converge to the two rays of the same
sharp corner. The upper projection has the extra sine factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real Filter TwoSided Inner.Polygon
open scoped Topology

variable {s β K : ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem middle_integral (h : StripEntropy S M)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) (j : Bool) :
    Tendsto (fun T => ∫ x in Ioo 0 (T/2), reading S s β T (level j T x)) atTop
      (𝓝 (∫ x in Ioi 0, rootCost S (elbow β) (rayPoint β j x))) := by
  let F (T : ℝ) := (Ioo 0 (T/2)).indicator (fun x => reading S s β T (level j T x))
  let V (x : ℝ) := K * (1+log (2+x*(1/4))) / (1+x*(1/4))^2
  have hv : IntegrableOn V (Ioi 0) := integrable_ray_bound hK (by norm_num)
  have ht : Tendsto (fun T => ∫ x in Ioi 0, F T x) atTop
      (𝓝 (∫ x in Ioi 0, rootCost S (elbow β) (rayPoint β j x))) := by
    apply tendsto_integral_filter_of_dominated_convergence (F := F)
      (f := fun x => rootCost S (elbow β) (rayPoint β j x))
      (μ := volume.restrict (Ioi 0)) V
    · refine .of_forall fun T => ?_
      have hm : Measurable (level j T) := by
        cases j
        · exact measurable_const.add measurable_id'
        · exact measurable_const.sub measurable_id'
      exact (((measurable_reading S s β T).comp hm).indicator
        measurableSet_Ioo).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (8*s)] with T hT
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hp : 0 < x*(1/4) := mul_pos hx (by norm_num)
      unfold F
      by_cases hx' : x ∈ Ioo 0 (T/2)
      · rw [indicator_of_mem hx',Real.norm_eq_abs]
        exact (middle_bound h he hs hb hT hx' j).trans (hh _ hp)
      rw [indicator_of_notMem hx',norm_zero]
      have ha : 0 ≤ log (2+x*(1/4)) := log_nonneg (by linarith only [hp])
      unfold V
      positivity
    · exact hv
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine (middle_reading_limit h.submod h.site hs hb j hx).congr' ?_
    filter_upwards [eventually_gt_atTop (2*x)] with T hT
    exact (indicator_of_mem (show x ∈ Ioo 0 (T/2) from
      ⟨hx,by linarith only [hT]⟩) (fun y => reading S s β T (level j T y))).symm
  refine ht.congr' (Eventually.of_forall fun T => ?_)
  unfold F
  rw [setIntegral_indicator measurableSet_Ioo,inter_eq_right.mpr
    (show Ioo 0 (T/2) ⊆ Ioi 0 from fun _ h => h.1)]

theorem high_integral (h : StripEntropy S M)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    Tendsto (fun T => ∫ x in Ioo 0 (T/2), reading S s β T (T-x)) atTop
      (𝓝 (sin β * mass S (π/2-β))) := by
  have hp := acute_sine hb
  have ht := middle_integral h he hK hh hs hb true
  have hu (x : ℝ) : rootCost S (elbow β) (rayPoint β true x) =
      Lo S (π/2-β) (x*(sin β)⁻¹) := by
    rw [← Lo_top,rayPoint,ite_eq_left rfl,← div_eq_mul_inv,div_mul_cancel₀ _ hp.ne']
  simp_rw [hu] at ht
  rw [integral_comp_mul_right_Ioi _ 0 (inv_pos.mpr hp),zero_mul,inv_inv,smul_eq_mul] at ht
  exact ht

theorem low_integral (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    Tendsto (fun T => ∫ x in Ioo 0 (T/2), reading S s β T (T+x)) atTop
      (𝓝 (mass S (π/2-β))) := by
  have ht := middle_integral h he hK hh hs hb false
  have hu (x : ℝ) : rootCost S (elbow β) (rayPoint β false x) =
      Lo S (π/2-β) x := Lo_bottom hf β x
  simp_rw [hu] at ht
  exact ht

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
