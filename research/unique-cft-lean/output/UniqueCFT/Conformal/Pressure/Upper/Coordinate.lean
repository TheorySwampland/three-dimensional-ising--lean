module

public import UniqueCFT.Conformal.Pressure.Upper.Cross
public import UniqueCFT.Conformal.Pressure.Cost.Limit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The strip coordinate whose complex translation is exactly a
heat operator. Its real displacement has derivative zero at the
endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Upper

open UniqueCFT.Modular.Borchers Geometry.Wedge Diamond.Domain Filter Complex
open scoped Topology Real ComplexConjugate ENNReal

def shift (t : ℝ) : ℝ := -Real.log (Real.cos t)

def path (t : ℝ) : ℂ := shift t + t * I

def back (t : ℝ) : ℂ := -conj (path t)

@[simp] theorem path_im (t : ℝ) : (path t).im = t := by simp [path]
@[simp] theorem back_im (t : ℝ) : (back t).im = t := by simp [back]

theorem path_inside {t : ℝ} (ht : 0 < t) (hp : t < π / 2) : path t ∈ interior := by
  change 0 < (path t).im ∧ (path t).im < π
  rw [path_im]
  exact ⟨ht, hp.trans (half_lt_self Real.pi_pos)⟩

theorem small : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < π / 2 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds
    (half_pos Real.pi_pos))] with t ht hu
  exact ⟨ht,hu⟩

theorem path_vertical (s : ℝ) {t : ℝ} (ht : 0 < t) (hp : t < π / 2) :
    (Complex.exp (path t) - 1) * s = vertical (s * Real.tan t) := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨(neg_neg_of_pos (half_pos Real.pi_pos)).trans ht,hp⟩
  have hr : Real.exp (shift t) = (Real.cos t)⁻¹ := by
    rw [shift, Real.exp_neg, Real.exp_log hc]
  apply Complex.ext
  · simp [path, Diamond.Domain.vertical, exp_re, hr, hc.ne']
  · change ((Complex.exp (path t) - 1) * (s : ℂ)).im = ((s * Real.tan t : ℝ) * I).im
    rw [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, sub_im, one_im, sub_zero,
      exp_im, path_im, show (path t).re = shift t by simp [path], hr, mul_im,
      ofReal_re, ofReal_im, zero_mul, add_zero, I_im, mul_one, Real.tan_eq_sin_div_cos]
    ring

theorem path_re_zero : (path 0).re = 0 := by simp [path,shift]
theorem back_re_zero : (back 0).re = 0 := by simp [back,path_re_zero]

theorem path_deriv : HasDerivAt (fun t => (path t).re) 0 0 := by
  have he : HasDerivAt shift 0 0 := by
    simpa [shift] using! ((Real.hasDerivAt_cos 0).log (by simp)).neg
  simpa [path] using he

theorem back_deriv : HasDerivAt (fun t => (back t).re) 0 0 := by
  simpa [back] using! path_deriv.neg

theorem tan_ratio : Tendsto (fun t : ℝ => Real.tan t / t) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.tan 1 0 := by simpa using Real.hasDerivAt_tan (x := 0) (by simp)
  simpa only [zero_add, Real.tan_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
    using hd.tendsto_slope_zero_right

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A : TubeAxis H} {U : Flow (Motion H)} {ψ : H}

theorem loss_le (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) (hp : cost A ψ ≠ ⊤)
    {u : ℝ} (hu : 0 < u) : loss A ψ u ≤ (cost A ψ).toReal * u := by
  have hh := ENNReal.toReal_mono hp (rate_le_cost A ψ hu)
  rw [rate, ENNReal.toReal_ofReal (div_nonneg (loss_nonneg h ψ hu.le) hu.le)] at hh
  exact (div_le_iff₀ hu).mp hh

end UniqueCFT.Entropy.Pressure.Upper
end
