module

public import UniqueCFT.Entropy.Loop.ForceSample
public import UniqueCFT.Geometry.ArcLoad

/-! Converting a circular shoulder from the height coordinate to the
angular coordinate, including the contact point and the tangency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real MeasureTheory Geometry

def rise (s φ : ℝ) : ℝ := s * (1 - cos φ)

variable {s β φ : ℝ}

theorem rise_nonneg (hs : 0 ≤ s) (φ : ℝ) : 0 ≤ rise s φ :=
  mul_nonneg hs (sub_nonneg.mpr (cos_le_one _))

theorem rise_le (hs : 0 ≤ s) (hβ : β < π) (hφ : φ ∈ Icc 0 β) :
    rise s φ ≤ rise s β :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left
    (cos_le_cos_of_nonneg_of_le_pi hφ.1 hβ.le hφ.2) _) hs

theorem rise_reach (hs : 0 ≤ s) (hβ : β < π) (hφ : φ ∈ Icc 0 β) :
    rise s φ ≤ (2 * s - rise s φ) * tan (β / 2) ^ 2 := by
  have hy := rise_le hs hβ hφ
  have ht : 0 < cos (β / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, hφ.2, pi_pos], by linarith⟩
  have he : rise s β = (2 * s - rise s β) * tan (β / 2) ^ 2 := by
    have h₁ := cos_two_mul_eq_one_sub (β / 2)
    have h₂ := cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h₁ h₂
    have hu : 1 - cos β = 2 * sin (β / 2) ^ 2 := by linarith only [h₁]
    have hv : 2 * s - rise s β = 2 * s * cos (β / 2) ^ 2 := by
      rw [rise, h₂]
      ring
    rw [hv, rise, hu, tan_eq_sin_div_cos]
    field_simp
  exact hy.trans (he.trans_le (mul_le_mul_of_nonneg_right (sub_le_sub_left hy _) (sq_nonneg _)))

theorem abscissa_rise (hs : 0 ≤ s) (hβ : β < π) (hφ : φ ∈ Icc 0 β) :
    abscissa s β (rise s φ) = s * sin φ := by
  have he : rise s φ * (2*s - rise s φ) = (s * sin φ)^2 := by
    rw [rise, mul_pow, sin_sq]
    ring
  rw [abscissa, reach, ite_eq_left (rise_reach hs hβ hφ), he,
    sqrt_sq (mul_nonneg hs (sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans hβ.le)))]

theorem point_rise (hs : 0 ≤ s) (hβ : β < π) (hφ : φ ∈ Icc 0 β) :
    point s β (rise s φ) = asComplex (s * sin φ, rise s φ) := by
  rw [point, abscissa_rise hs hβ hφ]
  apply Complex.ext <;> simp only [asComplex, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring

theorem rise_deriv (s φ : ℝ) : HasDerivAt (rise s) (s * sin φ) φ := by
  unfold rise
  simpa only [neg_neg] using! (((hasDerivAt_cos φ).const_sub 1).const_mul s)

/-- Horizontal force on any initial angular segment of the shoulder. -/
theorem integral_rise (hs : 0 ≤ s) (h₀ : 0 ≤ β) (hβ : β ≤ π) (F : ℝ → ℝ) :
    (∫ y in (0 : ℝ)..rise s β, F y) = s * ∫ φ in (0 : ℝ)..β, sin φ * F (rise s φ) := by
  have hc : Continuous (rise s) := by unfold rise; fun_prop
  have hi : (∫ φ in (0 : ℝ)..β, (F ∘ rise s) φ * (s * sin φ)) =
      ∫ y in rise s 0..rise s β, F y := by
    apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg hc.continuousOn
      (fun φ _ => rise_deriv s φ)
    rw [min_eq_left h₀, max_eq_right h₀]
    exact fun φ h => mul_nonneg hs (sin_nonneg_of_nonneg_of_le_pi h.1.le (h.2.le.trans hβ))
  rw [show rise s 0 = 0 by simp [rise]] at hi
  rw [← hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro φ _
  simp only [Function.comp_apply]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder
end
