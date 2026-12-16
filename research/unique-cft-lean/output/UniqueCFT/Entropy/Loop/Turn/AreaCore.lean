module

public import UniqueCFT.Entropy.Loop.Turn.Shell
public import UniqueCFT.Entropy.Loop.Turn.Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Group.Integral

/-! Vertical integration through the swept shell. Coordinates are
reversed on both axes before taking the slices. Flat portions of
the path contribute zero to the derivative integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real MeasureTheory

variable {R δ x : ℝ} {V : ℝ → ℝ → ℝ} {g : ℂ → ℝ}

theorem shell_slice (hw : Window (shell R δ)) (hi : IntegrableOn g (shell R δ)) :
    (∫ z in shell R δ, g z) =
      ∫ x in Ioo 0 (64*R), ∫ y in Ioo (roof R 0 x) (roof R δ x), g (mark x y) := by
  let F := (shell R δ).indicator g
  let G := (F ∘ Neg.neg) ∘ Complex.measurableEquivRealProd.symm
  have hj : Integrable G (volume.prod volume) :=
    Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_of_integrable
      ((Measure.measurePreserving_neg (volume : Measure ℂ)).integrable_comp_of_integrable
        (hi.integrable_indicator hw.measurable))
  have he : (∫ z in shell R δ, g z) = ∫ p, G p ∂volume.prod volume := by
    rw [← integral_indicator hw.measurable,← integral_neg_eq_self F volume,
      ← Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding]
    rfl
  rw [he,integral_prod G hj,← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo 0 (64*R)
  · rw [indicator_of_mem hx,← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have hf : mark x y ∈ shell R δ ↔ y ∈ Ioo (roof R 0 x) (roof R δ x) := by
      simp only [shell,mark,mem_ofPred_eq,neg_neg,hx,true_and]
    change (shell R δ).indicator g (mark x y) = _
    simp only [indicator,hf]
  rw [indicator_of_notMem hx]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  change (shell R δ).indicator g (mark x y) = 0
  refine indicator_of_notMem (fun h => hx ?_) _
  simpa only [mark,neg_neg] using h.1

theorem Range.vertical (h : Range R δ) (_hx : x ∈ Ioo 0 (64*R))
    (hd : ∀ t ∈ Icc 0 δ, HasDerivAt (fun r => roof R r x) (V t x) t)
    (hn : ∀ t ∈ Icc 0 δ, 0 ≤ V t x) (g : ℂ → ℝ) :
    (∫ y in Ioo (roof R 0 x) (roof R δ x), g (mark x y)) =
      ∫ t in Ioo 0 δ, V t x * g (mark x (roof R t x)) := by
  have hw := h.width.le
  have hc : ContinuousOn (fun t => roof R t x) (Icc 0 δ) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  have hm : MonotoneOn (fun t => roof R t x) (Icc 0 δ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc ?_ ?_
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact hn t (interior_subset ht)
  have hp := hm (left_mem_Icc.mpr hw) (right_mem_Icc.mpr hw) hw
  have hi := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := δ) (f := fun t => roof R t x) (f' := fun t => V t x)
    (g := fun y => g (mark x y))
    (by rw [uIcc_of_le hw]; exact hc)
    (by rw [min_eq_left hw,max_eq_right hw]; exact fun t ht => hd t (Ioo_subset_Icc_self ht))
    (by rw [min_eq_left hw,max_eq_right hw]; exact fun t ht => hn t (Ioo_subset_Icc_self ht))
  rw [intervalIntegral.integral_of_le hw,intervalIntegral.integral_of_le hp,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hi
  refine hi.symm.trans ?_
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => mul_comm _ _

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
