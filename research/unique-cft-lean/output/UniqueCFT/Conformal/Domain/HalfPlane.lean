module

public import UniqueCFT.Conformal.Domain.BoundaryMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A real interval of exponentially small boundary values propagates
into the upper half-plane. The loss in the exponent is only linear in
the height on a bounded window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Set Complex
open scoped Real

/-- Explicit lower bound for the weight in the two-constants estimate,
with interval length at least d and endpoint distances at most R. -/
def intervalRate (d R : ℝ) : ℝ := d / (2 * π * R^2)

theorem intervalRate_pos {d R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    0 < intervalRate d R := by unfold intervalRate; positivity

variable {a b d R : ℝ} {z : ℂ}

theorem toHalf_angle (hab : d ≤ b - a) (hd : 0 < d) (hz : 0 < z.im)
    (ha : ‖z - a‖ ≤ R) (hb : ‖(b : ℂ) - z‖ ≤ R) :
    intervalRate d R * z.im ≤
      1 - (toHalf a b z).arg / ((π + (toHalf a b z).arg) / 2) := by
  let θ := (toHalf a b z).arg
  have hi := toHalf_pos (sub_pos.mp (hd.trans_le hab)) hz
  have hθ : 0 ≤ θ := arg_nonneg_iff.mpr hi.le
  have hθ' : θ < π := arg_lt_pi_iff.mpr (.inr hi.ne')
  have h₁ := norm_pos_iff.mpr (sub_ne_zero.mpr (upper_ne_real a hz))
  have h₂ := norm_pos_iff.mpr (sub_ne_zero.mpr (upper_ne_real b hz).symm)
  have hR := h₁.trans_le ha
  have hs : d * z.im / R^2 ≤ π - θ := by
    have he : Real.sin θ = (b - a) * z.im / (‖z - a‖ * ‖(b : ℂ) - z‖) := by
      rw [Complex.sin_arg, toHalf_im, toHalf, norm_div]
      field_simp
    have hsin := Real.sin_le (sub_nonneg.mpr hθ'.le)
    rw [Real.sin_pi_sub, he] at hsin
    refine le_trans ?_ hsin
    exact div_le_div₀ (mul_nonneg (hd.le.trans hab) hz.le)
      (mul_le_mul_of_nonneg_right hab hz.le) (by positivity)
      (by rw [sq]; exact mul_le_mul ha hb h₂.le hR.le)
  have hp : 0 < π + θ := by positivity
  calc
    _ = d * z.im / R^2 / (2 * π) := by unfold intervalRate; ring
    _ ≤ (π - θ) / (π + θ) :=
      div_le_div₀ (sub_nonneg.mpr hθ'.le) hs hp (by linarith only [hθ'])
    _ = 1 - θ / ((π + θ) / 2) := by field_simp; ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The exact angular factor for a strip chosen halfway to the pole. -/
theorem halfPlane_angle_decay {F : ℂ → E} {B L : ℝ}
    (hhol : DifferentiableOn ℂ F {w : ℂ | 0 < w.im})
    (hcont : ContinuousOn F {w : ℂ | 0 ≤ w.im})
    (hglobal : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (hlocal : ∀ t ∈ Ioo a b, ‖F t‖ ≤ B * Real.exp (-L))
    (hL : 0 ≤ L) (hab' : a < b) (hz : 0 < z.im) :
    ‖F z‖ ≤ B * Real.exp (-(L * (1 - (toHalf a b z).arg /
      ((π + (toHalf a b z).arg) / 2)))) := by
  let w := Complex.log (toHalf a b z)
  let u := (π + w.im) / 2
  have hi := toHalf_pos hab' hz
  have hw : 0 ≤ w.im := by rw [show w.im = _ from Complex.log_im _]; exact arg_nonneg_iff.mpr hi.le
  have hw' : w.im < π := by rw [show w.im = _ from Complex.log_im _]; exact arg_lt_pi_iff.mpr (.inr hi.ne')
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < π := by unfold u; linarith
  have hm (v : ℂ) (hv : v.im ∈ Icc 0 u) : v.im ∈ Ico 0 π :=
    ⟨hv.1, hv.2.trans_lt hu'⟩
  have hf := fromStrip_differentiable a b hu'
  have hd' : DifferentiableOn ℂ (F ∘ fromStrip a b) (im ⁻¹' Ioo 0 u) :=
    hhol.comp (hf.mono (preimage_mono Ioo_subset_Icc_self)) fun _ hv =>
      fromStrip_pos hab' ⟨hv.1, hv.2.trans hu'⟩
  have hc' : ContinuousOn (F ∘ fromStrip a b) (im ⁻¹' Icc 0 u) :=
    hcont.comp hf.continuousOn fun v hv => fromStrip_nonneg hab' (hm v hv)
  have h₀ (v : ℂ) (hv : v.im = 0) : ‖(F ∘ fromStrip a b) v‖ ≤ B * Real.exp (-L) := by
    obtain ⟨t, ht, he⟩ := fromStrip_real hab' hv
    rw [Function.comp_apply, he]
    exact hlocal t ht
  have h := strip_decay hu hL hd' hc'
    (fun v hv => hglobal _ (fromStrip_nonneg hab' (hm v hv))) h₀
    (z := w) ⟨hw, by unfold u; linarith⟩
  have he : fromStrip a b w = z := fromStrip_log hab' hz
  rw [Function.comp_apply, he] at h
  simpa only [u, w, Complex.log_im] using h

/-- Vector-valued two-constants estimate from an interval of the real axis. -/
theorem halfPlane_decay {F : ℂ → E} {B L : ℝ}
    (hhol : DifferentiableOn ℂ F {w : ℂ | 0 < w.im})
    (hcont : ContinuousOn F {w : ℂ | 0 ≤ w.im})
    (hglobal : ∀ w : ℂ, 0 ≤ w.im → ‖F w‖ ≤ B)
    (hlocal : ∀ t ∈ Ioo a b, ‖F t‖ ≤ B * Real.exp (-L))
    (hL : 0 ≤ L) (hab : d ≤ b - a) (hd : 0 < d) (hz : 0 < z.im)
    (ha : ‖z - a‖ ≤ R) (hb : ‖(b : ℂ) - z‖ ≤ R) :
    ‖F z‖ ≤ B * Real.exp (-(L * (intervalRate d R * z.im))) := by
  have h := halfPlane_angle_decay hhol hcont hglobal hlocal hL (sub_pos.mp (hd.trans_le hab)) hz
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    ((norm_nonneg _).trans (hglobal z hz.le)))
  exact neg_le_neg (mul_le_mul_of_nonneg_left (toHalf_angle hab hd hz ha hb) hL)

end UniqueCFT.Diamond.Domain
end
