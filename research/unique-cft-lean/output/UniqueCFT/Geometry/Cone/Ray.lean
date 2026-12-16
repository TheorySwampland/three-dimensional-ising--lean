module

public import UniqueCFT.Geometry.Cone.Arcsine
public import UniqueCFT.Analysis.Abel.Kernel
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral

/-! Change from the arcsine parameter to the length of an outward ray.
Whole-line integrals use the zero extension of the Abel kernel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone

open MeasureTheory Set UniqueCFT.Abel
open scoped Real

private theorem ray_jacobian {t x : ℝ} (ht : 0 < t) (hx : x ∈ Ioo (0 : ℝ) 1) (w : ℝ) :
    |-(t / x ^ 2)| * (w / (t / x) * kernel (t / x - t)) =
      (π / Real.sqrt t) * (w / (π * Real.sqrt (x * (1 - x)))) := by
  have hx' := hx.1
  have hp : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
  have hr : Real.sqrt (t / x - t) = Real.sqrt t * Real.sqrt (x * (1 - x)) / x := by
    rw [show t / x - t = t * (x * (1 - x)) / x^2 by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_mul ht.le, Real.sqrt_sq hx'.le]
  rw [kernel, hr, abs_neg, abs_of_pos (by positivity)]
  field_simp

/-- Absolute convergence and value of the Abel integral with the fixed
endpoint translated to the origin. -/
theorem AverageAt.ray {l : ℝ → ℝ} {t b : ℝ} (h : AverageAt l t b) (ht : 0 < t) :
    Integrable (fun u => l u / u * kernel (u - t)) ∧
      (∫ u, l u / u * kernel (u - t)) = π / Real.sqrt t * b := by
  let R (u : ℝ) := l u / u * kernel (u - t)
  let f (x : ℝ) := t / x
  have him : f '' Ioo 0 1 = Ioi t := by
    ext u
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (lt_div_iff₀ hx.1).mpr (mul_lt_of_lt_one_right ht hx.2)
    · intro hu
      have hu' : t < u := hu
      have hp := ht.trans hu'
      refine ⟨t / u, ⟨div_pos ht hp, (div_lt_one hp).mpr hu'⟩, ?_⟩
      unfold f
      field_simp
  have hinj : InjOn f (Ioo 0 1) := by
    intro x hx y hy he
    exact mul_left_cancel₀ ht.ne' ((div_eq_div_iff hx.1.ne' hy.1.ne').mp he).symm
  have hd : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt f (-(t / x ^ 2)) (Ioo 0 1) x := by
    intro x hx
    simpa only [f, div_eq_mul_inv, mul_neg] using
      ((hasDerivAt_inv hx.1.ne').const_mul t).hasDerivWithinAt (s := Ioo 0 1)
  have eq : EqOn (fun x => |-(t / x ^ 2)| • R (f x))
      (fun x => (π / Real.sqrt t) * (l (t / x) / (π * Real.sqrt (x * (1 - x)))))
      (Ioo 0 1) := fun _ hx => ray_jacobian ht hx _
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hinj R
  have hv := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hinj R
  have hz (u : ℝ) (hu : u ∉ Ioi t) : R u = 0 := by
    unfold R
    rw [kernel_zero (sub_nonpos.mpr (not_lt.mp hu)), mul_zero]
  have hs : Function.support R ⊆ Ioi t :=
    fun u hu => by_contra fun hn => hu (hz u hn)
  rw [him, integrableOn_congr_fun eq measurableSet_Ioo,
    integrableOn_iff_integrable_of_support_subset hs] at hi
  rw [him, setIntegral_congr_fun measurableSet_Ioo eq,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_const_mul, h.2] at hv
  exact ⟨hi.mpr (h.1.const_mul _), hv⟩

end UniqueCFT.Geometry.Cone
end
