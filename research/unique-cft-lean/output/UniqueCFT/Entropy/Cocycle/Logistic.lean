module

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In logarithmic scale a scalar resolvent is a translated sigmoid.
Its displacement is integrable, with signed mass equal to minus the
logarithmic translation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Cocycle

open Real MeasureTheory Filter Set
open scoped Topology

/-- Resolvent in logarithmic coordinates, centered at spectral value one. -/
def shift (a u : ℝ) : ℝ := sigmoid (u - a) - sigmoid u

theorem sigmoid_sub (u a : ℝ) :
    sigmoid (u - a) = exp u / (exp u + exp a) := by
  rw [sigmoid_def, neg_sub, Real.exp_sub]
  field_simp

theorem continuous_shift (a : ℝ) : Continuous (shift a) :=
  (continuous_sigmoid.comp (continuous_id.sub (continuous_const (y := a)))).sub continuous_sigmoid

private def soft (x : ℝ) := log (1 + exp x)

private theorem soft_deriv (x : ℝ) : HasDerivAt soft (sigmoid x) x := by
  have h := ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  simpa only [show sigmoid x = exp x / (1 + exp x) by
    simpa [add_comm] using sigmoid_sub x 0] using! h

private theorem soft_neg (x : ℝ) : soft x = x + soft (-x) := by
  unfold soft
  conv_lhs => rw [show 1 + exp x = exp x * (1 + exp (-x)) by
    rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero, add_comm]]
  rw [log_mul (by positivity) (by positivity), log_exp]

private theorem soft_bot : Tendsto soft atBot (𝓝 0) := by
  simpa only [add_zero, log_one] using!
    (Real.tendsto_exp_atBot.const_add 1).log (by norm_num)

private theorem shift_limit (a : ℝ) :
    Tendsto (fun r : ℝ => ∫ u in -r..r, shift a u) atTop (𝓝 (-a)) := by
  have hd (x : ℝ) : HasDerivAt (fun u => soft (u - a) - soft u) (shift a x) x := by
    simpa only [mul_one, Function.comp_def, shift] using!
      ((soft_deriv (x - a)).comp x ((hasDerivAt_id' x).sub_const a)).sub (soft_deriv x)
  have hb : Tendsto (fun r : ℝ => soft (-r - a)) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg, Function.comp_def] using
      soft_bot.comp (tendsto_atBot_add_const_right atTop (-a) tendsto_neg_atTop_atBot)
  have hc := soft_bot.comp (tendsto_neg_atTop_atBot)
  have he : Tendsto (fun r : ℝ => soft (-(r - a))) atTop (𝓝 0) := by
    simpa only [sub_eq_add_neg, Function.comp_def, id_eq] using
      soft_bot.comp (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id))
  have h := (((he.sub hc).sub_const a).sub (hb.sub hc))
  simp only [Function.comp_def, sub_zero, zero_sub] at h
  refine h.congr fun r => ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((continuous_shift a).intervalIntegrable _ _), soft_neg (r - a), soft_neg r]
  ring

theorem shift_integrable (a : ℝ) : Integrable (shift a) := by
  apply integrable_of_intervalIntegral_norm_tendsto |a|
    (fun _ => (continuous_shift a).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id
  rcases le_total a 0 with ha | ha
  · have he (u : ℝ) : ‖shift a u‖ = shift a u :=
      Real.norm_of_nonneg (sub_nonneg.mpr (sigmoid_le (by linarith)))
    simpa only [id_eq, he, abs_of_nonpos ha] using shift_limit a
  · have he (u : ℝ) : ‖shift a u‖ = -shift a u :=
      Real.norm_of_nonpos (sub_nonpos.mpr (sigmoid_le (by linarith)))
    simpa only [id_eq, he, abs_of_nonneg ha, intervalIntegral.integral_neg, neg_neg]
      using (shift_limit a).neg

theorem integral_shift (a : ℝ) : (∫ u, shift a u) = -a :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral (shift_integrable a)
    tendsto_neg_atTop_atBot tendsto_id) (shift_limit a)

end UniqueCFT.Entropy.Cocycle
end
