module

public import UniqueCFT.Selection.Loop.Shift
public import UniqueCFT.Selection.Inner.Polygon.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate a smoothed estimate on dyadic angular sectors against
twice the reciprocal lower edge. Tonelli recovers raw integrability
at almost every time, even when no global radial bound is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Sector

open MeasureTheory Real Set Filter Loop FiniteArm

variable {α T L K t r : ℝ} {E : ℝ → ℝ → ℝ}

def sumError (T : ℝ) (E : ℝ → ℝ → ℝ) (s : ℝ) := ∫ b in Ioc 0 T, 2 / b * E b s

theorem time (hα : 0 < α) (hT : 0 ≤ T) (hr : 0 < r)
    (hm : Measurable (Function.uncurry E)) (hn : ∀ b ∈ Ioc 0 T, ∀ u, 0 ≤ E b u)
    (h : ∀ b ∈ Ioc 0 T, Weighted α (E b) t ∧ smooth α (E b) t ≤ b ^ r * L + b * K) :
    (∀ᵐ v, IntegrableOn (fun b => 2 / b * E b (t + v)) (Ioc 0 T)) ∧
    Weighted α (sumError T E) t ∧
    smooth α (sumError T E) t ≤ 2 / r * T ^ r * L + 2 * T * K := by
  let f (b v : ℝ) := timeKernel α v * (2 / b * E b (t + v))
  let g (b : ℝ) := 2 * b ^ (r-1) * L + 2 * K
  have hg₁ := ((integrable_power (by linarith only [hr] : -1 < r-1) hT).const_mul 2).mul_const L
  have hg₂ : IntegrableOn (fun _ => 2 * K) (Ioc 0 T) := integrable_const _
  have hg : IntegrableOn g (Ioc 0 T) := hg₁.add hg₂
  have hf : Measurable (Function.uncurry f) :=
    ((measurable_kernel α).comp measurable_snd).mul ((measurable_const.div measurable_fst).mul
      (hm.comp (measurable_fst.prodMk (measurable_const.add measurable_snd))))
  have hi (b : ℝ) (hb : b ∈ Ioc 0 T) : Integrable (f b) := by
    apply (Integrable.const_mul (h b hb).1 (2/b)).congr
    exact .of_forall fun _ => mul_left_comm _ _ _
  have hu (b : ℝ) (hb : b ∈ Ioc 0 T) : (∫ v, f b v) ≤ g b := by
    simp only [f, mul_left_comm (timeKernel α _) (2 / b), integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h b hb).2 (div_pos two_pos hb.1).le).trans_eq ?_
    have hp := hb.1
    unfold g
    rw [rpow_sub_one hp.ne']
    field_simp
  have hj : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 T)).prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨(ae_restrict_mem measurableSet_Ioc).mono hi,?_⟩
    apply hg.mono' hf.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    have hp (v : ℝ) : 0 ≤ f b v := mul_nonneg (timeKernel_nonneg hα _)
      (mul_nonneg (div_pos two_pos hb.1).le (hn b hb _))
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hp _)]
    exact hu b hb
  have he (v : ℝ) : timeKernel α v * sumError T E (t + v) = ∫ b in Ioc 0 T, f b v := by
    rw [sumError, ← integral_const_mul]
  refine ⟨?_,?_,?_⟩
  · filter_upwards [hj.prod_left_ae] with v hv
    apply (hv.div_const (timeKernel α v)).congr
    exact .of_forall fun _ => mul_div_cancel_left₀ _ (mul_pos (half_pos hα) (exp_pos _)).ne'
  · exact hj.integral_prod_right.congr (.of_forall fun v => (he v).symm)
  · simp only [smooth,he]
    refine (integral_integral_swap hj).symm.le.trans ?_
    have hc : (∫ b in Ioc 0 T, g b) = 2 / r * T ^ r * L + 2 * T * K := by
      unfold g
      rw [integral_add hg₁ hg₂, integral_mul_const, integral_const_mul,
        integral_power (by linarith only [hr]) hT, sub_add_cancel,
        setIntegral_const,volume_real_Ioc, sub_zero,max_eq_left hT,smul_eq_mul]
      ring
    exact (integral_mono_ae hj.integral_prod_left hg
      ((ae_restrict_mem measurableSet_Ioc).mono hu)).trans_eq hc

end UniqueCFT.Selection.Sector
end
