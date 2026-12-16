module

public import UniqueCFT.Observation.Likelihood
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One-sided entropy and its symmetrized bound on a common dominating
measure. The log increment is square-integrable under both observation
laws. No lower bound on either positive density is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A positive probability density with respect to Γ. -/
structure IsDensity (Γ : Measure Ω) (u : Ω → ℝ) : Prop where
  positive : ∀ᵐ x ∂Γ, 0 < u x
  integrable : Integrable u Γ
  integral_eq_one : (∫ x, u x ∂Γ) = 1

/-- A common upper bound for the two weighted second moments of the log
increment, expressed as a bound on the root mean square under each law. -/
structure LogSquareBound (Γ : Measure Ω) (u v : Ω → ℝ) (E : ℝ) : Prop where
  left_integrable : Integrable (fun x => u x * (Real.log (v x) - Real.log (u x)) ^ 2) Γ
  right_integrable : Integrable (fun x => v x * (Real.log (v x) - Real.log (u x)) ^ 2) Γ
  left_le : (∫ x, u x * (Real.log (v x) - Real.log (u x)) ^ 2 ∂Γ) ≤ E ^ 2
  right_le : (∫ x, v x * (Real.log (v x) - Real.log (u x)) ^ 2 ∂Γ) ≤ E ^ 2

variable {Γ : Measure Ω} {u v : Ω → ℝ} {E : ℝ}

theorem LogSquareBound.symm (h : LogSquareBound Γ u v E) : LogSquareBound Γ v u E := by
  constructor
  · simpa only [sub_sq_comm (Real.log (u _)) (Real.log (v _))] using h.right_integrable
  · simpa only [sub_sq_comm (Real.log (u _)) (Real.log (v _))] using h.left_integrable
  · simpa only [sub_sq_comm (Real.log (u _)) (Real.log (v _))] using h.right_le
  · simpa only [sub_sq_comm (Real.log (u _)) (Real.log (v _))] using h.left_le

theorem LogSquareBound.integrable_majorant (h : LogSquareBound Γ u v E) :
    Integrable (fun x => (u x + v x) * (Real.log (v x) - Real.log (u x)) ^ 2) Γ := by
  simp only [add_mul]
  exact h.left_integrable.add h.right_integrable

theorem LogSquareBound.integral_majorant_le (h : LogSquareBound Γ u v E) :
    (∫ x, (u x + v x) * (Real.log (v x) - Real.log (u x)) ^ 2 ∂Γ) ≤ 2 * E ^ 2 := by
  simp only [add_mul]
  rw [integral_add h.left_integrable h.right_integrable, two_mul]
  exact add_le_add h.left_le h.right_le

/-- Integrability of the nonlinear error follows from the two squared log bounds. -/
theorem LogSquareBound.integrable_residual (h : LogSquareBound Γ u v E)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) :
    Integrable (fun x => logResidual (u x) (v x)) Γ := by
  have ha := hu.integrable.aemeasurable
  have hb := hv.integrable.aemeasurable
  refine h.integrable_majorant.mono_nonneg ?_ ?_ ?_
  · exact ((hb.sub ha).sub (ha.mul (hb.log.sub ha.log))).aestronglyMeasurable
  · filter_upwards [hu.positive, hv.positive] with x hx hy using logResidual_nonneg hx hy
  · filter_upwards [hu.positive, hv.positive] with x hx hy using logResidual_le_log_square hx hy

/-- The weighted first log moment is integrable on the original measure. -/
theorem LogSquareBound.integrable_log (h : LogSquareBound Γ u v E)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) :
    Integrable (fun x => u x * (Real.log (v x) - Real.log (u x))) Γ := by
  refine ((hv.integrable.sub hu.integrable).sub (h.integrable_residual hu hv)).congr ?_
  exact Filter.Eventually.of_forall fun x => by simp [logResidual]

/-- The integrated likelihood residual is the relative entropy of u with
respect to v, as the densities have equal mass. -/
theorem integral_residual_eq_entropy (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (h : LogSquareBound Γ u v E) :
    (∫ x, logResidual (u x) (v x) ∂Γ) =
      ∫ x, u x * (Real.log (u x) - Real.log (v x)) ∂Γ := by
  have hsub : Integrable (fun x => v x - u x) Γ := hv.integrable.sub hu.integrable
  unfold logResidual
  rw [integral_sub hsub (h.integrable_log hu hv),
    integral_sub hv.integrable hu.integrable, hu.integral_eq_one, hv.integral_eq_one,
    sub_self, zero_sub, ← integral_neg]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- The absolute Taylor remainder used in the observation argument. -/
theorem integral_ratio_error_eq_entropy (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (h : LogSquareBound Γ u v E) :
    (∫ x, u x * |v x / u x - 1 - Real.log (v x / u x)| ∂Γ) =
      ∫ x, u x * (Real.log (u x) - Real.log (v x)) ∂Γ := by
  rw [← integral_residual_eq_entropy hu hv h]
  apply integral_congr_ae
  filter_upwards [hu.positive, hv.positive] with x hx hy
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hy hx))),
    logResidual_eq_ratio hx hy]

/-- Jeffreys divergence is the sum of both integrated one-sided errors
and is at most twice the common second-moment bound. -/
theorem jeffreys_bound (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (h : LogSquareBound Γ u v E) :
    (∫ x, logResidual (u x) (v x) ∂Γ) + (∫ x, logResidual (v x) (u x) ∂Γ) ≤ 2 * E ^ 2 := by
  have hi := h.integrable_residual hu hv
  have hj := h.symm.integrable_residual hv hu
  rw [← integral_add hi hj]
  refine (integral_mono_ae (hi.add hj) h.integrable_majorant ?_).trans h.integral_majorant_le
  filter_upwards [hu.positive, hv.positive] with x hx hy
  simp only [Pi.add_apply, logResidual_add_reverse]
  exact jeffreys_le_log_square hx hy

/-- The one-sided estimate needed for each of the two signs. -/
theorem LogSquareBound.integral_residual_le (h : LogSquareBound Γ u v E)
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) :
    (∫ x, logResidual (u x) (v x) ∂Γ) ≤ 2 * E ^ 2 := by
  refine (le_add_of_nonneg_right ?_).trans (jeffreys_bound hu hv h)
  apply integral_nonneg_of_ae
  filter_upwards [hu.positive, hv.positive] with x hx hy using logResidual_nonneg hy hx

end UniqueCFT.Observation
end
