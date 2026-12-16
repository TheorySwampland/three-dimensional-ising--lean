module

public import UniqueCFT.Analysis.Signed.Complex
import Mathlib.Tactic.Ring

/-!
# Comparison with a fixed real magnetic probe

Use a positive reference pairing to divide the determinant. The complex
version allows both a complex local representative and a complex exterior
reading. The two reference probes remain real.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Signed

open MeasureTheory

variable {Ω : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {P : Measure Ω} {C D : ℝ} {G J : Ω → ℝ}

private theorem ratio_identity {𝕜 : Type*} [Field 𝕜] (x y z : 𝕜) {t : 𝕜} (ht : t ≠ 0) :
    x - y / t * z = (x * t - y * z) / t := by
  rw [div_mul_eq_mul_div, sub_div, mul_div_cancel_right₀ _ ht]

theorem Estimate.ratio (h : Estimate P m n C D) {F H : Ω → ℝ}
    (hf : Reading P m F) (hg : Reading P m G) (hh : Reading P n H) (hj : Reading P n J)
    (hF : (∫ x, F x ∂P) = 0) (hG : (∫ x, G x ∂P) = 0)
    (hp : 0 < ∫ x, G x * J x ∂P) :
    |(∫ x, F x * H x ∂P) -
      ((∫ x, F x * J x ∂P) / (∫ x, G x * J x ∂P)) * (∫ x, G x * H x ∂P)| ≤
    D * size P F * size P G * size P H * size P J / (∫ x, G x * J x ∂P) := by
  rw [ratio_identity _ _ _ hp.ne', abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h.centered hf hg hh hj hF hG) hp.le

variable {F H : Ω → ℂ}

theorem Estimate.complex_pair (h : Estimate P m n C D)
    (hf : ComplexReading P m F) (hh : ComplexReading P n H)
    (hF : (∫ x, F x ∂P) = 0) (hC : 0 ≤ C) :
    ‖∫ x, F x * H x ∂P‖ ≤ 4 * C * complexSize P F * complexSize P H := by
  let B := C * complexSize P F * complexSize P H
  have hb {f g : Ω → ℝ} (h₁ : Reading P m f) (h₂ : Reading P n g)
      (hz : (∫ x, f x ∂P) = 0) (h₃ : size P f ≤ complexSize P F)
      (h₄ : size P g ≤ complexSize P H) : |∫ x, f x * g x ∂P| ≤ B := by
    rw [← cov_of_centered hz]
    exact le_trans (h.pair h₁ h₂).2 (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hC)
      h₄ (size_nonneg _ _) (mul_nonneg hC (complexSize_nonneg _ _)))
  have he := h.complex_parts hf hh
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [he.1, he.2]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  refine (add_le_add (add_le_add (hb hf.re hh.re (hf.re_zero hF) hf.re_size hh.re_size)
    (hb hf.im hh.im (hf.im_zero hF) hf.im_size hh.im_size))
    (add_le_add (hb hf.re hh.im (hf.re_zero hF) hf.re_size hh.im_size)
      (hb hf.im hh.re (hf.im_zero hF) hf.im_size hh.re_size))).trans_eq ?_
  unfold B
  ring

theorem Estimate.complex_centered (h : Estimate P m n C D)
    (hf : ComplexReading P m F) (hg : Reading P m G)
    (hh : ComplexReading P n H) (hj : Reading P n J)
    (hF : (∫ x, F x ∂P) = 0) (hG : (∫ x, G x ∂P) = 0) (hD : 0 ≤ D) :
    ‖(∫ x, F x * H x ∂P) * Complex.ofReal (∫ x, G x * J x ∂P) -
      (∫ x, F x * (J x : ℂ) ∂P) * (∫ x, (G x : ℂ) * H x ∂P)‖ ≤
      4 * D * complexSize P F * size P G * complexSize P H * size P J := by
  let e (f g : Ω → ℝ) :=
    (∫ x, f x * g x ∂P) * (∫ x, G x * J x ∂P) -
      (∫ x, f x * J x ∂P) * (∫ x, G x * g x ∂P)
  let B := D * complexSize P F * size P G * complexSize P H * size P J
  have hb {f g : Ω → ℝ} (h₁ : Reading P m f) (h₂ : Reading P n g)
      (hz : (∫ x, f x ∂P) = 0) (h₃ : size P f ≤ complexSize P F)
      (h₄ : size P g ≤ complexSize P H) : |e f g| ≤ B := by
    refine (h.centered h₁ hg h₂ hj hz hG).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ h₄ (size_nonneg P g) ?_) (size_nonneg P J)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hD) (size_nonneg P G)
    · exact mul_nonneg (mul_nonneg hD (complexSize_nonneg _ _)) (size_nonneg _ _)
  let z := (∫ x, F x * H x ∂P) * Complex.ofReal (∫ x, G x * J x ∂P) -
    (∫ x, F x * (J x : ℂ) ∂P) * (∫ x, (G x : ℂ) * H x ∂P)
  have h₁ := h.complex_parts hf hh
  have h₂ := h.complex_parts hf hj.complex
  have h₃ := h.complex_parts hg.complex hh
  simp only [Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_mul, integral_zero, sub_zero,
    add_zero, zero_add] at h₂ h₃
  have he : z.re = e (fun x => (F x).re) (fun x => (H x).re) -
                   e (fun x => (F x).im) (fun x => (H x).im) ∧
      z.im = e (fun x => (F x).re) (fun x => (H x).im) +
             e (fun x => (F x).im) (fun x => (H x).re) := by
    simp only [z, e, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
    constructor <;> ring
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  rw [he.1, he.2]
  refine (add_le_add (abs_sub _ _) (abs_add_le _ _)).trans ?_
  refine (add_le_add (add_le_add (hb hf.re hh.re (hf.re_zero hF) hf.re_size hh.re_size)
    (hb hf.im hh.im (hf.im_zero hF) hf.im_size hh.im_size))
    (add_le_add (hb hf.re hh.im (hf.re_zero hF) hf.re_size hh.im_size)
      (hb hf.im hh.re (hf.im_zero hF) hf.im_size hh.re_size))).trans_eq ?_
  unfold B
  ring

theorem Estimate.complex_ratio (h : Estimate P m n C D)
    (hf : ComplexReading P m F) (hg : Reading P m G)
    (hh : ComplexReading P n H) (hj : Reading P n J)
    (hF : (∫ x, F x ∂P) = 0) (hG : (∫ x, G x ∂P) = 0)
    (hp : 0 < ∫ x, G x * J x ∂P) (hD : 0 ≤ D) :
    ‖(∫ x, F x * H x ∂P) - ((∫ x, F x * (J x : ℂ) ∂P) /
      Complex.ofReal (∫ x, G x * J x ∂P)) * (∫ x, (G x : ℂ) * H x ∂P)‖ ≤
    4 * D * complexSize P F * size P G * complexSize P H * size P J / (∫ x, G x * J x ∂P) := by
  rw [ratio_identity _ _ _ (Complex.ofReal_ne_zero.mpr hp.ne'), norm_div,
    Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right (h.complex_centered hf hg hh hj hF hG hD) hp.le

end UniqueCFT.Signed

end
