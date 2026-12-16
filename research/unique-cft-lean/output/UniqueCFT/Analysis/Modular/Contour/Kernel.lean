module

public import UniqueCFT.Analysis.Modular.Contour.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The mass of the real boundary kernel, computed by a bounded primitive. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Contour

open MeasureTheory Filter Real
open scoped Topology

theorem k_pos (x : ℝ) : 0 < k x := by
  unfold k
  positivity

theorem continuous_k : Continuous k :=
  (by fun_prop : Continuous (fun x : ℝ => exp (x / 2))).div
    (by fun_prop) (fun _ => by positivity)

theorem k_le_half (x : ℝ) : k x ≤ 1 / 2 := by
  unfold k
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : exp x = exp (x / 2) ^ 2 := by rw [sq, ← exp_add, add_halves]
  rw [he]
  nlinarith [sq_nonneg (exp (x / 2) - 1)]

private def primitive (x : ℝ) : ℝ := 2 * arctan (exp (x / 2))

private theorem primitive_deriv (x : ℝ) : HasDerivAt primitive (k x) x := by
  have h := ((((hasDerivAt_id' x).div_const 2).exp).arctan).const_mul 2
  have he : exp (x / 2) ^ 2 = exp x := by rw [sq, ← exp_add, add_halves]
  convert h using 1
  · rfl
  unfold k
  rw [he]
  ring

private theorem primitive_limit :
    Tendsto (fun r : ℝ => ∫ x in -r..r, k x) atTop (𝓝 π) := by
  have h₁ : Tendsto (fun r : ℝ => arctan (exp (r / 2))) atTop (𝓝 (π / 2)) :=
    (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)))
  have h₂ : Tendsto (fun r : ℝ => arctan (exp (-r / 2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, arctan_zero] using
      (continuous_arctan.tendsto 0).comp (tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.atBot_div_const (by norm_num : (0 : ℝ) < 2)))
  have h := (h₁.const_mul 2).sub (h₂.const_mul 2)
  rw [show 2 * (π / 2) - 2 * 0 = π by ring] at h
  exact h.congr fun r =>
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => primitive_deriv x)
      (continuous_k.intervalIntegrable _ _)).symm

theorem k_integrable : Integrable k := by
  apply integrable_of_intervalIntegral_norm_tendsto π
    (fun _ => continuous_k.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    tendsto_neg_atTop_atBot tendsto_id
  simpa only [id_eq, Real.norm_eq_abs, abs_of_pos (k_pos _)] using primitive_limit

theorem integral_k : (∫ x : ℝ, k x) = π :=
  tendsto_nhds_unique (intervalIntegral_tendsto_integral k_integrable
    tendsto_neg_atTop_atBot tendsto_id) primitive_limit

end UniqueCFT.Modular.Contour
end
