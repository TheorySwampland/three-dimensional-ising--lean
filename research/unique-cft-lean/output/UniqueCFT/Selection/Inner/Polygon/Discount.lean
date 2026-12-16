module

public import UniqueCFT.Selection.Loop.Shift
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exponential smoothing of the error near the common disk. Its
distance-to-endpoint singularity is integrable precisely in the range
needed for the angular moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


open Loop
namespace PolygonLabel

/-- Loss from a short generating segment near the disk endpoint. -/
def endpointKernel (γ w : ℝ) := 1 + w ^ (-γ)

/-- Weight left after extracting the largest time shift. -/
def discount (α γ w : ℝ) := endpointKernel γ w * exp (-α * w)

def discountMass (α γ : ℝ) := ∫ w in Ioi 0, discount α γ w

variable {α γ w : ℝ}

theorem endpointKernel_ge (γ : ℝ) (hw : 0 ≤ w) : 1 ≤ endpointKernel γ w :=
  le_add_of_nonneg_right (rpow_nonneg hw _)

theorem discount_nonneg (α γ : ℝ) (hw : 0 ≤ w) : 0 ≤ discount α γ w :=
  mul_nonneg (zero_le_one.trans (endpointKernel_ge _ hw)) (exp_pos _).le

theorem discountMass_nonneg (α γ : ℝ) : 0 ≤ discountMass α γ :=
  setIntegral_nonneg measurableSet_Ioi fun _ hw => discount_nonneg _ _ (mem_Ioi.mp hw).le

theorem integrable_discount (hα : 0 < α) (hγ : γ < 1) :
    IntegrableOn (discount α γ) (Ioi 0) := by
  have h₀ := integrableOn_rpow_mul_exp_neg_mul_rpow
    (show (-1:ℝ) < 0 by norm_num) zero_lt_one hα
  have h₁ := integrableOn_rpow_mul_exp_neg_mul_rpow (neg_lt_neg hγ) zero_lt_one hα
  unfold discount endpointKernel
  simpa only [IntegrableOn,add_mul,one_mul,rpow_one,rpow_zero,
    Pi.add_def] using h₀.add h₁

theorem integral_discount_le (hα : 0 < α) (hγ : γ < 1) (L : ℝ) :
    (∫ w in Ioc 0 L, discount α γ w) ≤ discountMass α γ := by
  refine setIntegral_mono_set (integrable_discount hα hγ) ?_
    (Eventually.of_forall fun _ hw => hw.1)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  exact discount_nonneg _ _ (mem_Ioi.mp hw).le

variable {X : ℝ → ℝ} {L t : ℝ}

/-- Integrand on the common time and endpoint-distance space. -/
def backward (α γ : ℝ) (X : ℝ → ℝ) (L t : ℝ) (p : ℝ × ℝ) :=
  timeKernel α p.1 * (endpointKernel γ p.2 * X (t+p.1+L-p.2))

theorem backward_measurable (hm : Measurable X) (α γ L t : ℝ) :
    Measurable (backward α γ X L t) :=
  ((measurable_kernel α).comp measurable_fst).mul
    ((measurable_const.add (measurable_snd.pow_const _)).mul
      (hm.comp (((measurable_const.add measurable_fst).add_const _).sub measurable_snd)))

theorem backward_nonneg (hα : 0 < α) (hx : ∀ s, 0 ≤ X s) (γ L t s : ℝ) (hw : 0 ≤ w) :
    0 ≤ backward α γ X L t (s,w) :=
  mul_nonneg (timeKernel_nonneg hα _)
    (mul_nonneg (zero_le_one.trans (endpointKernel_ge _ hw)) (hx _))

theorem backward_integrable (hα : 0 < α) (hm : Measurable X) (hi : Weighted α X t)
    (γ L w : ℝ) : Integrable (fun s => backward α γ X L t (s,w)) := by
  have he := Integrable.const_mul (hi.shift hα hm (L-w)) (endpointKernel γ w)
  simpa only [backward,show ∀ s : ℝ, t+s+L-w = t+(L-w)+s from fun s => by ring,
    mul_left_comm (endpointKernel γ w)] using he

theorem backward_bound (hα : 0 < α) (hm : Measurable X) (hx : ∀ s, 0 ≤ X s)
    (hi : Weighted α X t) (γ : ℝ) (hw : w ∈ Ioc 0 L) :
    (∫ s, backward α γ X L t (s,w)) ≤ discount α γ w * (exp (α*L) * smooth α X t) := by
  have he := hi.shift_le hα hm hx (le_of_eq (abs_of_nonneg (sub_nonneg.mpr hw.2)))
  have hh := mul_le_mul_of_nonneg_left he (zero_le_one.trans (endpointKernel_ge γ hw.1.le))
  simp only [backward,show ∀ s : ℝ, t+s+L-w = t+(L-w)+s from fun s => by ring,
    mul_left_comm (timeKernel α _) (endpointKernel γ w),integral_const_mul]
  refine hh.trans_eq ?_
  rw [discount,show α*(L-w) = -α*w + α*L by ring,exp_add]
  ring

end PolygonLabel

end UniqueCFT.Selection.FiniteArm
end
