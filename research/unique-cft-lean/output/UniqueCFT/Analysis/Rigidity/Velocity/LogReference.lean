module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single nonzero reference chord determines the velocity to
first order on its full radius. The estimate is absolute at that
scale, including arbitrarily short or vanishing second chords. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p V : ι → E} {F : E → ℝ} {C ε : ℝ}

private theorem scale_dist {d r a b : ℝ} (he : 0 ≤ ε) (hd : 0 < d) (hr : d ≤ r)
    (ha : a ≤ b+ε+ε*max (Real.log r-Real.log d) 0)
    (hb : b ≤ a+ε+ε*max (Real.log d-Real.log r) 0) :
    |a-b| * d ≤ ε*r := by
  have hl := Real.log_le_log hd hr
  rw [max_eq_left (sub_nonneg.mpr hl)] at ha
  rw [max_eq_right (sub_nonpos.mpr hl),mul_zero,add_zero] at hb
  have ht := Real.log_le_sub_one_of_pos (div_pos (hd.trans_le hr) hd)
  rw [Real.log_div (hd.trans_le hr).ne' hd.ne'] at ht
  have hu := mul_le_mul_of_nonneg_right ht hd.le
  rw [sub_mul (r / d),div_mul_cancel₀ _ hd.ne',one_mul] at hu
  rw [← abs_of_pos hd,← abs_mul,abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hb hd.le,mul_le_mul_of_nonneg_left hr he]
  linarith only [mul_le_mul_of_nonneg_right ha hd.le,mul_le_mul_of_nonneg_left hu he]

theorem LogRates.reference (h : LogRates ε p V) (hv : Linked F C ε p V)
    (he : 0 ≤ ε) {a b : ι × ι} (hr : ‖chord p a‖ ≤ ‖chord p b‖) :
    ‖chord V a-rate (chord p b) (chord V b) • chord p a‖ ≤ 2*ε*‖chord p b‖ := by
  let r := rate (chord p a) (chord V a)
  let t := rate (chord p b) (chord V b)
  have hh : ‖r • chord p a-t • chord p a‖ ≤ ε*‖chord p b‖ := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    rcases (norm_nonneg (chord p a)).eq_or_lt with hz|hz
    · rw [← hz,mul_zero]
      exact mul_nonneg he (norm_nonneg _)
    exact scale_dist he hz hr (h a b hz (hz.trans_le hr)) (h b a (hz.trans_le hr) hz)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (r • chord p a) _).trans
  apply (add_le_add (hv.error a) hh).trans
  linarith only [mul_le_mul_of_nonneg_left hr he]

end UniqueCFT.Rigidity.Velocity
end
