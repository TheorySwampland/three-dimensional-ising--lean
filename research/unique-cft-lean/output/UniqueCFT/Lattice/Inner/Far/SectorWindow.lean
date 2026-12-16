module

public import UniqueCFT.Lattice.Loop.ForceTip
public import UniqueCFT.Selection.Inner.Crown.Window
public import UniqueCFT.Selection.Loop.Envelope
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass an annular upper estimate to the exponential time kernel.
The far straight charge enters as a window integral and has its
own estimate under the same kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open MeasureTheory Set Filter Metric Real QFTModel.Ising3D
open UniqueCFT.Selection UniqueCFT.Selection.Loop UniqueCFT.Selection.WingMotion

variable (ν : CriticalState) {β b θ m t : ℝ}


variable {α B : ℝ} {f g : ℝ → ℝ}

theorem far_measurable (c β : ℝ) : Measurable (farLog ν c β) := by
  have hm : Measurable (fun θ => farCharge c β 1 θ) := by
    unfold farCharge farEnd
    exact Measurable.ite (measurableSet_le measurable_const (by fun_prop))
      ((measurable_const.div measurable_id).mul_const _) measurable_const
  have hh : Measurable (fun z : ℝ × ℝ => farCharge c β 1 z.2 *
      fullProfile (planeEntropy ν) (exp z.1) z.2) :=
    (hm.comp measurable_snd).mul ((measurable_fullCharge_params (planeStripEntropy ν)
      (measurable_exp.comp measurable_fst) measurable_snd).const_mul 2)
  exact hh.stronglyMeasurable.integral_prod_right.measurable

theorem shift_integrable {x L : ℝ} (hl : 0 ≤ L) (hi : IntegrableOn f (Icc x (x+L))) :
    IntegrableOn (fun w => f (x+w)) (Icc 0 L) := by
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (le_add_of_nonneg_right hl)] at hi
  rw [← intervalIntegrable_iff_integrableOn_Icc_of_le hl]
  simpa only [sub_self,add_sub_cancel_left] using hi.comp_add_left x

theorem shift_integral (f : ℝ → ℝ) (x : ℝ) {L : ℝ} (hl : 0 ≤ L) :
    (∫ w in Icc 0 L, f (x+w)) = ∫ s in Icc x (x+L), f s := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_add_left,add_zero,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hl),integral_Icc_eq_integral_Ioc]

theorem sector_window (hα : 0 < α) (hβ : β ∈ Ioc (0:ℝ) (1/1000000))
    (hB : 0 ≤ B) (hm : Measurable f) (ha : ∀ s, 0 ≤ f s) (hi : Weighted α g t)
    (hw : ∀ x, IntegrableOn f (Icc x (x+log 2)) ∧
      (∫ s in Icc x (x+log 2), f s) ≤
        g x + B * (∫ s in Icc x (x+log 2), farLog ν (1/128) β s)) :
    Weighted α f t ∧ smooth α f t ≤
      (exp (α*log 2) / log 2) * (smooth α g t +
        B * (log 2 * exp (α*log 2)) * smooth α (farLog ν (1/128) β) t) := by
  have hL : 0 < log 2 := log_pos (by norm_num)
  have hf := (tipMean_parts ν hα (by norm_num : (0:ℝ) < 1/128)
    ⟨hβ.1, by linarith only [pi_gt_three,hβ.2]⟩ (by linarith only [hβ.2]) t).1
  obtain ⟨hk,hk'⟩ := hf.window hα (far_measurable ν _ _) (farLog_nonneg ν _ hβ.1)
    hL.le (neg_nonpos.mpr hL.le) le_rfl
  obtain ⟨hj,hu⟩ := weighted_of_window_le hα hL hm ha (hi.add (hk.scale B)) (by
    intro x
    refine ⟨shift_integrable hL.le (hw x).1,?_⟩
    rw [shift_integral f x hL.le]
    refine (hw x).2.trans_eq ?_
    rw [← shift_integral _ x hL.le,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le hL.le])
  have he : smooth α (fun x => g x + B*(∫ w in (0:ℝ)..log 2,
      farLog ν (1/128) β (x+w))) t =
      smooth α g t + B*smooth α (fun x => ∫ w in (0:ℝ)..log 2,
        farLog ν (1/128) β (x+w)) t := by
    unfold smooth
    simp_rw [mul_add, mul_left_comm (timeKernel α _) B]
    rw [integral_add hi (Integrable.const_mul hk B),integral_const_mul]
  rw [he] at hu
  rw [sub_zero] at hk'
  refine ⟨hj,hu.trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity))⟩
  exact (mul_le_mul_of_nonneg_left hk' hB).trans_eq (by ring)

end UniqueCFT.Entropy.Sweep.Inner.Far
end
