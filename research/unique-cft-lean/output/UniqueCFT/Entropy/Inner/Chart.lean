module

public import UniqueCFT.Entropy.Inner.Angle
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith

/-! Coordinates on the right semicircle. The angle starts at the upper tip,
and the horizontal component of its normal is the sweep Jacobian. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

/-- Point on the cap with center s on the horizontal axis. -/
def capPoint (r s θ : ℝ) : ℂ := Complex.mk (s + r * sin θ) (r * cos θ)

variable {r s θ : ℝ}

theorem capPoint_re (r s θ : ℝ) : (capPoint r s θ).re = s + r * sin θ := rfl

theorem capPoint_im (r s θ : ℝ) : (capPoint r s θ).im = r * cos θ := rfl

theorem measurable_capPoint {α : Type*} [MeasurableSpace α] {u v w : α → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => capPoint (u x) (v x) (w x)) :=
  Complex.measurableEquivRealProd.symm.measurable.comp
    ((hv.add (hu.mul (continuous_sin.measurable.comp hw))).prodMk
      (hu.mul (continuous_cos.measurable.comp hw)))

theorem cos_image (hr : 0 < r) :
    (fun θ => r * cos θ) '' Ioo 0 π = Ioo (-r) r := by
  have h : StrictAntiOn (fun θ => r * cos θ) (Icc 0 π) :=
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (strictAntiOn_cos hx hy hxy) hr
  have h₁ : Continuous (fun θ => r * cos θ) := continuous_const.mul continuous_cos
  rw [h₁.continuousOn.image_Ioo_of_strictAntiOn pi_pos.le h]
  simp

theorem abs_capPoint_im (hr : 0 < r) (s : ℝ) (hθ : θ ∈ Ioo 0 π) :
    |(capPoint r s θ).im| < r := by
  rw [capPoint_im, abs_lt, ← Set.mem_Ioo, ← cos_image hr]
  exact mem_image_of_mem _ hθ

theorem chord_capPoint (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    chord r (r * cos θ) = r * sin θ := by
  have he : r ^ 2 - (r * cos θ)^2 = (r * sin θ)^2 := by
    rw [mul_pow, mul_pow]
    linarith only [congrArg (fun x => r^2 * x) (sin_sq_add_cos_sq θ)]
  rw [chord, he, Real.sqrt_sq
    (mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2))]

theorem capTime_capPoint (hr : 0 ≤ r) (s : ℝ) (hθ : θ ∈ Icc 0 π) :
    capTime r (capPoint r s θ) = s := by
  rw [capTime, capPoint_re, capPoint_im, chord_capPoint hr hθ, add_sub_cancel_right]

theorem tipAngle_capPoint (hr : 0 < r) (s : ℝ) (hθ : θ ∈ Icc 0 π) :
    tipAngle r (capPoint r s θ) = min θ (π - θ) := by
  rw [tipAngle, capPoint_im, abs_mul, abs_of_pos hr, mul_div_cancel_left₀ _ hr.ne']
  rcases le_total θ (π / 2) with h | h
  · rw [abs_of_nonneg (cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, pi_pos], h⟩), arccos_cos hθ.1 hθ.2, min_eq_left (by linarith)]
  · have ht : 0 ≤ π - θ := sub_nonneg.mpr hθ.2
    rw [abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le h (by linarith [hθ.2, pi_pos])),
      ← cos_pi_sub, arccos_cos ht (sub_le_self _ hθ.1), min_eq_right (by linarith)]

/-- Change vertical position on the moving cap to angle. -/
theorem integral_vertical (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ y in Ioo (-r) r, f y) = ∫ θ in Ioo 0 π, r * sin θ * f (r * cos θ) := by
  have h : StrictAntiOn (fun θ => r * cos θ) (Icc 0 π) :=
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (strictAntiOn_cos hx hy hxy) hr
  have hd (θ : ℝ) (_ : θ ∈ Ioo 0 π) :
      HasDerivWithinAt (fun θ => r * cos θ) (r * -sin θ) (Ioo 0 π) θ :=
    ((hasDerivAt_cos θ).const_mul r).hasDerivWithinAt
  rw [← cos_image hr, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    hd (h.injOn.mono Ioo_subset_Icc_self) f]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  dsimp only [smul_eq_mul]
  rw [mul_neg, abs_neg, abs_of_pos (mul_pos hr (sin_pos_of_pos_of_lt_pi ht.1 ht.2))]

end UniqueCFT.Entropy.Sweep.Inner
end
