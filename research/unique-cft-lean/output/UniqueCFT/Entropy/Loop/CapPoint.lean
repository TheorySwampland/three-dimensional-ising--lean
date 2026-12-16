module

public import UniqueCFT.Entropy.Loop.Derivative
import Mathlib.Tactic.LinearCombination

/-! The polar parameter of a new point is exactly the usual circular
cap parameter. Endpoints are included so the pressure comparison
holds on the closed semicircle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Metric Set

variable {d r φ θ : ℝ}

theorem Gap.cap_pythagorean (h : Gap d r) (φ : ℝ) :
    capRadius d r φ ^ 2 = (d + r * cos φ) ^ 2 + (r * sin φ) ^ 2 := by
  rw [h.cap_sq]
  linear_combination -r ^ 2 * sin_sq_add_cos_sq φ

theorem Gap.cap_ratio (h : Gap d r) (φ : ℝ) :
    cutCos d r (capRadius d r φ) = (d + r * cos φ) / capRadius d r φ := by
  have hh := h.cap_pos φ
  have hd := h.large
  rw [cutCos, h.cap_sq]
  field_simp
  ring

theorem Gap.cap_aperture (h : Gap d r) (φ : ℝ) :
    aperture d r (capRadius d r φ) ∈ Ico 0 (π/2) ∧
      capRadius d r φ * cos (aperture d r (capRadius d r φ)) = d + r * cos φ := by
  have hh := h.cap_pos φ
  have hp : 0 < d + r * cos φ := by
    linarith only [h.inner_pos, mul_le_mul_of_nonneg_left (neg_one_le_cos φ) h.pos.le]
  have ht : d + r * cos φ ≤ capRadius d r φ := by
    rw [← sq_le_sq₀ hp.le hh.le, h.cap_pythagorean]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hl := div_pos hp hh
  have hu := (div_le_one hh).mpr ht
  rw [aperture, h.cap_ratio]
  refine ⟨⟨arccos_nonneg _, ?_⟩, ?_⟩
  · rw [← arccos_zero]
    exact strictAntiOn_arccos (by norm_num) ⟨by linarith, hu⟩ hl
  rw [cos_arccos (by linarith) hu, mul_div_cancel₀ _ hh.ne']

theorem Gap.cap_sin (h : Gap d r) (hφ : φ ∈ Icc 0 π) :
    capRadius d r φ * sin (aperture d r (capRadius d r φ)) = r * sin φ := by
  obtain ⟨hu, he⟩ := h.cap_aperture φ
  have hk := sin_nonneg_of_nonneg_of_le_pi hu.1 (by linarith [hu.2, pi_pos])
  apply (sq_eq_sq₀ (mul_nonneg (h.cap_pos φ).le hk)
    (mul_nonneg h.pos.le (sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2))).mp
  have hv := congrArg (· ^ 2) he
  have hp := h.cap_pythagorean φ
  linear_combination capRadius d r φ ^ 2 * sin_sq_add_cos_sq (aperture d r (capRadius d r φ)) - hv + hp

theorem Gap.cap_point (h : Gap d r) (θ : ℝ) (hφ : φ ∈ Icc 0 π) :
    tracePoint d r θ (capRadius d r φ) = orbit d θ + orbit r (θ + φ) := by
  have hc := (h.cap_aperture φ).2
  have hs := h.cap_sin hφ
  apply Complex.ext
  · rw [tracePoint, Complex.add_re, orbit_re, orbit_re, orbit_re, cos_add, cos_add]
    linear_combination cos θ * hc - sin θ * hs
  · rw [tracePoint, Complex.add_im, orbit_im, orbit_im, orbit_im, sin_add, sin_add]
    linear_combination sin θ * hc + cos θ * hs

theorem Gap.cap_clock (h : Gap d r) (hθ : θ ∈ Icc 0 (π/2)) (φ : ℝ) :
    clock d r (tracePoint d r θ (capRadius d r φ)) = θ := by
  have ht := (h.cap_aperture φ).1
  have hu : θ + aperture d r (capRadius d r φ) ∈ Ioc (-π) π :=
    ⟨by linarith [hθ.1, ht.1, pi_pos], by linarith [hθ.2, ht.2]⟩
  rw [clock, tracePoint, arg_orbit (h.cap_pos φ) hu, orbit_norm (h.cap_pos φ), add_sub_cancel_right]

end UniqueCFT.Entropy.Sweep.ArcLoop
end
