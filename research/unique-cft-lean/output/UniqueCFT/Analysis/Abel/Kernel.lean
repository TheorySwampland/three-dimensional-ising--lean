module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The Abel kernel is the reciprocal square root extended by zero on
the nonpositive half-line. This convention permits whole-line integrals
without endpoint indicators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Set Real

/-- One-sided reciprocal square root, with value zero at the origin. -/
def kernel (u : ℝ) : ℝ := (√u)⁻¹

variable {u v a b : ℝ}

theorem kernel_nonneg (u : ℝ) : 0 ≤ kernel u := inv_nonneg.mpr (sqrt_nonneg u)

theorem kernel_pos (hu : 0 < u) : 0 < kernel u := inv_pos.mpr (sqrt_pos.mpr hu)

theorem kernel_zero (hu : u ≤ 0) : kernel u = 0 := by
  rw [kernel, sqrt_eq_zero_of_nonpos hu, inv_zero]

theorem kernel_pos_iff : 0 < kernel u ↔ 0 < u :=
  ⟨fun h => lt_of_not_ge fun e => h.ne' (kernel_zero e), kernel_pos⟩

theorem kernel_antitone (hu : 0 < u) (huv : u ≤ v) : kernel v ≤ kernel u := by
  simpa only [one_div, kernel] using one_div_le_one_div_of_le (sqrt_pos.mpr hu) (sqrt_le_sqrt huv)

@[fun_prop] theorem measurable_kernel : Measurable kernel :=
  continuous_sqrt.measurable.inv

/-- The endpoint singularities of a nonnegative derivative are integrable
when its primitive extends continuously to the closed interval. -/
theorem finite_primitive {F f : ℝ → ℝ} (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hp : ∀ x ∈ Ioo a b, 0 ≤ f x) :
    IntegrableOn f (Ioo a b) ∧ (∫ x in Ioo a b, f x) = F b - F a := by
  have hi := intervalIntegral.integrableOn_deriv_of_nonneg hc hd hp
  refine ⟨hi.mono_set Ioo_subset_Ioc_self, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hi)

/-- The primitive of the shifted Abel kernel starts at zero. -/
theorem kernel_interval (hab : a ≤ b) :
    IntegrableOn (fun t => kernel (t - a)) (Ioo a b) ∧
    (∫ t in Ioo a b, kernel (t - a)) = 2 * √(b - a) := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun u => 2 * √(u - a)) (kernel (t - a)) t := by
    have h := sub_pos.mpr ht.1
    convert HasDerivAt.const_mul (2 : ℝ) (((hasDerivAt_id' t).sub_const a).sqrt h.ne') using 1
    unfold kernel
    ring
  simpa only [sub_self, sqrt_zero, mul_zero, sub_zero] using
    finite_primitive hab (by fun_prop) hd (fun t _ => kernel_nonneg (t - a))

end UniqueCFT.Abel
end
