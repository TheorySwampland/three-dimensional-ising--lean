module

public import UniqueCFT.Analysis.Modular.Borchers.Strip
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform boundary estimates in a horizontal strip

Damping by exp(−z²) controls both tails. It does not change local
uniform convergence and never vanishes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Filter Borchers
open scoped Real Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {C : ℝ}

theorem base_point (t : ℝ) : (t : ℂ) ∈ strip := by
  exact ⟨(ofReal_im _).ge, (ofReal_im _).le.trans Real.pi_pos.le⟩

theorem top_point (t : ℝ) : (t : ℂ) + π * I ∈ strip := by
  change 0 ≤ _ ∧ _ ≤ π
  simp [Real.pi_pos.le]

theorem strip_bound (hd : Differentiable ℂ f) (hb : ∃ B, ∀ z ∈ strip, ‖f z‖ ≤ B)
    (hl : ∀ t : ℝ, ‖f t‖ ≤ C) (hu : ∀ t : ℝ, ‖f (t + π * I)‖ ≤ C)
    {z : ℂ} (hz : z ∈ strip) : ‖f z‖ ≤ C := by
  apply PhragmenLindelof.horizontal_strip hd.diffContOnCl _ _ _ hz.1 hz.2
  · obtain ⟨B,hB⟩ := hb
    refine ⟨0, by rw [sub_zero, div_self Real.pi_ne_zero]; exact zero_lt_one,
      0, Asymptotics.IsBigO.of_bound B ?_⟩
    filter_upwards [mem_inf_of_right (mem_principal_self _)] with w hw
    rw [zero_mul, Real.exp_zero, norm_one, mul_one]
    exact hB w ⟨hw.1.le, hw.2.le⟩
  · intro w hw
    have he := re_add_im w
    rw [hw, ofReal_zero, zero_mul, add_zero] at he
    exact he ▸ hl w.re
  · intro w hw
    have he := re_add_im w
    rw [hw] at he
    exact he ▸ hu w.re

def damp (z : ℂ) : ℂ := Complex.exp (-(z^2))

theorem damp_diff : Differentiable ℂ damp := by unfold damp; fun_prop

theorem damp_ne (z : ℂ) : damp z ≠ 0 := Complex.exp_ne_zero _

theorem damp_bound {z : ℂ} (hz : z ∈ strip) :
    ‖damp z‖ ≤ Real.exp (π^2) / (1+z.re^2) := by
  rw [damp, Complex.norm_exp, neg_re, sq, mul_re,
    show -(z.re*z.re-z.im*z.im) = z.im^2-z.re^2 by ring, Real.exp_sub]
  exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (pow_le_pow_left₀ hz.1 hz.2 _))
    (by positivity) (by simpa [add_comm] using Real.add_one_le_exp (z.re^2))

theorem damp_le {z : ℂ} (hz : z ∈ strip) : ‖damp z‖ ≤ Real.exp (π^2) :=
  (damp_bound hz).trans (div_le_self (Real.exp_pos _).le (le_add_of_nonneg_right (sq_nonneg _)))

theorem damp_tail (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ R, ∀ z ∈ strip, R < |z.re| → ‖damp z‖ * C < ε := by
  refine ⟨Real.exp (π^2) * |C| / ε, fun z hz hR => ?_⟩
  have h := hR.trans_le (show |z.re| ≤ 1+z.re^2 by
    nlinarith only [sq_nonneg (|z.re|-1/2), sq_abs z.re])
  apply lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (le_abs_self C) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (damp_bound hz) (abs_nonneg C)))
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  linarith only [(div_lt_iff₀ he).mp h]

end UniqueCFT.Modular.Inclusion
end
