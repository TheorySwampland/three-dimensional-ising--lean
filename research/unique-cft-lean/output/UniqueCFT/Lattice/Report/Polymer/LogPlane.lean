module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Linarith

/-! Elementary principal logarithm estimates on the open right
half-plane. The decomposition introduces no winding ambiguity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open Complex

variable {z u : ℂ} {m C : ℝ}

theorem lower_norm (h : m ≤ z.re) : m ≤ ‖z‖ :=
  h.trans ((le_abs_self z.re).trans (abs_re_le_norm z))

theorem log_cost (hm : 0 < m) (hl : m ≤ z.re) (hu : ‖z‖ ≤ C) :
    ‖log z‖ ≤ |Real.log m| + |Real.log C| + Real.pi := by
  have ht := lower_norm hl
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  rw [log_re,log_im]
  refine add_le_add ?_ (abs_arg_le_pi _)
  rw [abs_le]
  exact ⟨by linarith only [Real.log_le_log hm ht,neg_le_abs (Real.log m),
      abs_nonneg (Real.log C)],
    by linarith only [Real.log_le_log (hm.trans_le ht) hu,le_abs_self (Real.log C),
      abs_nonneg (Real.log m)]⟩

theorem right_product (hz : 0 < z.re) (hu : 0 < u.re) :
    log (z*u) = log z + log u := by
  have ha := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz))
  have hb := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  exact log_mul (ne_zero_of_re_pos hz) (ne_zero_of_re_pos hu)
    ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩

theorem log_remainder (hz : 0 < z.re) (hu : ‖u‖ ≤ 1/2) :
    log (z*(1-u)) = log z + log (1-u) := by
  apply right_product hz
  rw [sub_re,one_re]
  linarith only [hu,lower_norm (z := u) le_rfl]

end UniqueCFT.Report.Polymer
end
