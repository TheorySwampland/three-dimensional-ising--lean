module

public import UniqueCFT.Analysis.Abel.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The convolution of two Abel kernels is constant on the positive
half-line. The proof uses an arcsine primitive on a finite interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Abel

open MeasureTheory Set Real

variable {a b t : ℝ}

theorem kernel_pair (hu : 0 ≤ t - a) :
    kernel (t - a) * kernel (b - t) = 1 / √((t - a) * (b - t)) := by
  rw [sqrt_mul hu, one_div, mul_inv, kernel, kernel]

private theorem arcsine_derivative (ht : t ∈ Ioo a b) :
    HasDerivAt (fun u => arcsin ((2 * u - a - b) / (b - a)))
      (kernel (t - a) * kernel (b - t)) t := by
  have ha := sub_pos.mpr ht.1
  have hb := sub_pos.mpr ht.2
  have h := sub_pos.mpr (ht.1.trans ht.2)
  have h₁ : -1 < (2 * t - a - b) / (b - a) := by
    rw [lt_div_iff₀ h]
    linarith
  have h₂ : (2 * t - a - b) / (b - a) < 1 := by
    rw [div_lt_iff₀ h]
    linarith
  have h₃ : 1 - ((2 * t - a - b) / (b - a)) ^ 2 =
      (2 : ℝ) ^ 2 * ((t - a) * (b - t)) / (b - a) ^ 2 := by
    field_simp
    ring
  have hd := ((((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const a).sub_const b).div_const (b - a)
  convert (hasDerivAt_arcsin h₁.ne' h₂.ne).comp t hd using 1
  · rfl
  rw [h₃, sqrt_div (by positivity), sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
    sqrt_sq h.le, kernel_pair ha.le]
  have hp : 0 < √((t - a) * (b - t)) := by positivity
  field_simp

/-- Integrating through both endpoint singularities produces π. -/
theorem kernel_convolution_interval (hab : a < b) :
    IntegrableOn (fun t => kernel (t - a) * kernel (b - t)) (Ioo a b) ∧
    (∫ t in Ioo a b, kernel (t - a) * kernel (b - t)) = π := by
  have h := finite_primitive hab.le
    (F := fun u => arcsin ((2 * u - a - b) / (b - a))) (by fun_prop)
    (fun _ ht => arcsine_derivative ht) (fun _ _ => mul_nonneg (kernel_nonneg _) (kernel_nonneg _))
  have hp := sub_pos.mpr hab
  have he : (2 * b - a - b) / (b - a) = 1 := by field_simp; ring
  have he' : (2 * a - a - b) / (b - a) = -1 := by field_simp; ring
  rw [he, he', arcsin_one, arcsin_neg_one] at h
  exact ⟨h.1, h.2.trans (by ring)⟩

/-- Whole-line form, with both endpoint indicators built into the kernel. -/
theorem kernel_convolution (hab : a < b) :
    Integrable (fun t => kernel (t - a) * kernel (b - t)) ∧
    (∫ t, kernel (t - a) * kernel (b - t)) = π := by
  have hz (t : ℝ) (ht : t ∉ Ioo a b) : kernel (t - a) * kernel (b - t) = 0 := by
    rcases le_or_gt t a with h | h
    · rw [kernel_zero (sub_nonpos.mpr h), zero_mul]
    · rw [kernel_zero (sub_nonpos.mpr (le_of_not_gt (fun h' => ht ⟨h, h'⟩))), mul_zero]
  obtain ⟨hi, h⟩ := kernel_convolution_interval hab
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz] at h
  exact ⟨(integrableOn_iff_integrable_of_support_subset
    (fun t ht => by_contra fun h' => ht (hz t h'))).mp hi, h⟩

theorem arcsine_integral {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun v => 1 / √(v * (s - v))) (Ioo 0 s) ∧
    (∫ v in Ioo 0 s, 1 / √(v * (s - v))) = π := by
  have he : EqOn (fun v => kernel (v - 0) * kernel (s - v))
      (fun v => 1 / √(v * (s - v))) (Ioo 0 s) := by
    intro v hv
    simpa only [sub_zero] using kernel_pair (a := 0) (b := s) (t := v) (sub_nonneg.mpr hv.1.le)
  obtain ⟨hi, h⟩ := kernel_convolution_interval hs
  exact ⟨hi.congr_fun he measurableSet_Ioo, (setIntegral_congr_fun measurableSet_Ioo he).symm.trans h⟩

end UniqueCFT.Abel
end
