module

public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Linarith

/-! The saving in the tariff dominates either sign of the variation
of the accumulated work, including at a zero of the latter. -/

@[expose] public section
namespace UniqueCFT.Rigidity.Chain.Tariff

open Filter
open scoped Topology

theorem abs_rise {f g : ℝ → ℝ} {a b : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (h : b < -|a|) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, |f 0| - g 0 < |f t| - g t := by
  filter_upwards [self_mem_nhdsWithin,
    hg.tendsto_slope_zero_right.eventually_lt hf.tendsto_slope_zero_right.abs.neg h]
    with t ht hh
  have ht' : 0 < t := ht
  simp only [zero_add,smul_eq_mul,abs_mul,abs_inv,abs_of_pos ht',←mul_neg,
    mul_lt_mul_iff_right₀ (inv_pos.mpr ht')] at hh
  linarith only [hh,neg_le_abs (f t-f 0),le_abs_self (f t-f 0),
    abs_sub_abs_le_abs_sub (f 0) (f t),abs_sub_comm (f 0) (f t)]

end UniqueCFT.Rigidity.Chain.Tariff
