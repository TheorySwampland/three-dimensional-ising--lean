module

public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Analysis.Modular.Logarithm.Motion
import Mathlib.Tactic.Ring

/-! Complex powers on a low-frequency window. The Gaussian multiplier
in the entire regularization is cancelled by injectivity, before taking
any spectral integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Complex MeasureTheory UniqueCFT.Modular.Inclusion
open scoped InnerProductSpace Real

/-- Complex phase with a vanishing window at the two endpoints. -/
def windowPower (n : ℕ) (z : ℂ) (s : ℝ) : ℂ :=
  Complex.exp (z * (I * (frequency n s : ℂ))) * middle n s

theorem windowPower_continuous (n : ℕ) (z : ℂ) : Continuous (windowPower n z) := by
  unfold windowPower
  fun_prop

def windowMap (n : ℕ) (z : ℂ) : C(Axis, ℂ) :=
  ⟨fun s => windowPower n z s.val, (windowPower_continuous n z).comp continuous_subtypeVal⟩

theorem windowPower_eq (n : ℕ) (z : ℂ) (s : ℝ) :
    windowPower n z s = Complex.exp (z * (I * angular s)) * middle n s := by
  by_cases h : middle n s = 0
  · simp [windowPower,h]
  rw [windowPower, frequency_of_middle h, angular]

theorem norm_windowPower (n : ℕ) (z : ℂ) (s : ℝ) :
    ‖windowPower n z s‖ = Real.exp (-z.im * angular s) * middle n s := by
  rw [windowPower_eq, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (middle_mem n s).1, mul_re, I_mul_re, I_mul_im, ofReal_im, ofReal_re,
    neg_zero, mul_zero, zero_sub, neg_mul]

private theorem wave_window (n : ℕ) (z : ℂ) :
    waveMap (-z * I / (2 * π)) * middleMap n = waveMap 0 * windowMap n z := by
  ext s
  change wave _ s.val * (middle n s.val : ℂ) = wave 0 s.val * windowPower n z s.val
  rw [windowPower_eq, wave, wave, Contour.phi, Contour.phi, ← mul_assoc]
  congr 1
  rw [mul_assoc, ← Complex.exp_add]
  unfold angular
  congr 2
  push_cast
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

theorem smooth_lift (n : ℕ) (z : ℂ) :
    smooth S n z x = lift S (windowMap n z) x := by
  have hz : zeroOperator S = lift S (waveMap 0) :=
    (lift_real S continuous_zeroWave.continuousOn (fun s => (zeroWave_eq s.val).symm)).symm
  have hw : zeroOperator S * lift S (waveMap (-z * I / (2 * π))) =
      lift S (waveMap (-z * I / (2 * π))) * zeroOperator S := by
    rw [hz, ← map_mul, ← map_mul, mul_comm]
  have he : zeroOperator S * UniqueCFT.Modular.Inclusion.factor S n = low S n := (low_zero_factor S n).choose_spec.symm
  apply zeroOperator_injective S
  rw [smooth, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← mul_assoc, hw, mul_assoc,
    he, ← lift_middle, hz, ← map_mul, ← map_mul, wave_window]

theorem inner_smooth_integral (n : ℕ) (z : ℂ) :
    ⟪x,smooth S n z x⟫_ℂ = ∫ s, windowPower n z s.val ∂spectral S x := by
  rw [smooth_lift]
  exact inner_lift_integral S x _ (windowPower_continuous n z).continuousOn (fun _ => rfl)

theorem norm_smooth_integral (n : ℕ) (z : ℂ) :
    ‖smooth S n z x‖ ^ 2 = ∫ s, ‖windowPower n z s.val‖ ^ 2 ∂spectral S x := by
  rw [smooth_lift, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp, ← map_star, ← map_mul]
  have he : lift S (star (windowMap n z) * windowMap n z) =
      cfc (fun s : ℝ => ‖windowPower n z s‖ ^ 2) (transform S) := by
    refine lift_real S ((windowPower_continuous n z).norm.pow 2).continuousOn ?_
    intro s
    change star (windowPower n z s.val) * windowPower n z s.val = _
    rw [star_def, mul_comm, mul_conj, ← Complex.sq_norm]
  rw [he]
  exact re_inner_real_cfc S x ((windowPower_continuous n z).norm.pow 2).continuousOn

end UniqueCFT.Modular.Logarithm
end
