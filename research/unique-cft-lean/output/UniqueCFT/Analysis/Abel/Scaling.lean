module

public import UniqueCFT.Analysis.Abel.Convolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passage from the probability density on the unit interval to an
unnormalized Abel convolution in the inverse distance variable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Set Real

variable {s y : ℝ} {l : ℝ → ℝ}

/-- The arcsine average at positive distance t with prescribed value y. -/
def HasAverage (l : ℝ → ℝ) (t y : ℝ) : Prop :=
  IntegrableOn (fun x => l (t / x) / (π * √(x * (1 - x)))) (Ioo 0 1) ∧
    (∫ x in Ioo (0 : ℝ) 1, l (t / x) / (π * √(x * (1 - x)))) = y

/-- Rescale the unit interval by s, including the exact normalization. -/
theorem HasAverage.rescale (h : HasAverage l (1 / s) y) (hs : 0 < s) :
    IntegrableOn (fun v => l (1 / v) * kernel v * kernel (s - v)) (Ioo 0 s) ∧
    (∫ v in Ioo 0 s, l (1 / v) * kernel v * kernel (s - v)) = π * y := by
  let f (x : ℝ) := l (1 / s / x) / (π * √(x * (1 - x)))
  let F (v : ℝ) := l (1 / v) * kernel v * kernel (s - v)
  have he : EqOn (fun x => F (s * x)) (fun x => π / s * f x) (Ioo 0 1) := by
    intro x hx
    have hx' := sub_pos.mpr hx.2
    have h₁ := sqrt_pos.mpr hx.1
    have h₂ := sqrt_pos.mpr hx'
    have h₃ := sqrt_pos.mpr hs
    dsimp only [F, f, kernel]
    rw [show (1 : ℝ) / s / x = 1 / (s * x) by simp [div_eq_mul_inv, mul_comm],
      show s - s * x = s * (1 - x) by ring, sqrt_mul hs.le, sqrt_mul hs.le, sqrt_mul hx.1.le]
    have := pi_pos
    field_simp
    rw [sq_sqrt hs.le, mul_comm]
  have hi : IntegrableOn (fun x => F (s * x)) (Ioo 0 1) :=
    IntegrableOn.congr_fun (h.1.const_mul (π / s)) he.symm measurableSet_Ioo
  constructor
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le]
    apply (IntervalIntegrable.comp_mul_left_iff hs.ne').mp
    rw [zero_div, div_self hs.ne']
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi
  · change (∫ v in Ioo 0 s, F v) = _
    have hy : (∫ x in Ioo 0 1, f x) = y := h.2
    have hi' := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) F s
    rw [smul_eq_mul, mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hs.le,
      integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo he,
      integral_const_mul, hy] at hi'
    rw [← hi']
    field_simp

/-- The affine signal has the expected Abel average. Reflection in the
midpoint halves the linear coefficient without evaluating a second integral. -/
theorem affine_convolution (hs : 0 < s) (b c : ℝ) :
    IntegrableOn (fun v => (b + 2 * c * v) * kernel v * kernel (s - v)) (Ioo 0 s) ∧
    (∫ v in Ioo 0 s, (b + 2 * c * v) * kernel v * kernel (s - v)) = π * (b + c * s) := by
  let w (v : ℝ) := kernel v * kernel (s - v)
  let f (v : ℝ) := (b + 2 * c * v) * kernel v * kernel (s - v)
  have hw : IntegrableOn w (Ioo 0 s) ∧ (∫ v in Ioo 0 s, w v) = π := by
    simpa only [w, sub_zero] using kernel_convolution_interval hs
  have hi : IntegrableOn f (Ioo 0 s) := by
    have hc : ContinuousOn (fun v : ℝ => b + 2 * c * v) (Icc 0 s) := by fun_prop
    simpa only [f, w, mul_assoc] using hw.1.continuousOn_mul_of_subset hc
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self
  have hi' : IntegrableOn (fun v => f (s - v)) (Ioo 0 s) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le] at hi ⊢
    simpa only [sub_self, sub_zero] using (hi.comp_sub_left s).symm
  have href : (∫ v in Ioo 0 s, f (s - v)) = ∫ v in Ioo 0 s, f v := by
    simpa only [sub_self, sub_zero, intervalIntegral.integral_of_le hs.le,
      integral_Ioc_eq_integral_Ioo] using
        intervalIntegral.integral_comp_sub_left (a := 0) (b := s) f s
  have hadd : (fun v => f v + f (s - v)) = fun v => (2 * (b + c * s)) * w v := by
    funext v
    unfold f w
    rw [sub_sub_cancel]
    ring
  have he := integral_add hi hi'
  rw [hadd, href, integral_const_mul, hw.2] at he
  refine ⟨hi, ?_⟩
  change (∫ v in Ioo 0 s, f v) = _
  linarith

end UniqueCFT.Abel
end
