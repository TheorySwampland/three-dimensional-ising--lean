module

public import UniqueCFT.Observation.Entropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded observation of the perturbed laws can be replaced by its
covariance with the log likelihood contrast under the original law. The
exponent loss in the log estimate is allowed explicitly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The mean of F under the density u on the reference measure Γ. -/
def expectation (Γ : Measure Ω) (u F : Ω → ℝ) : ℝ := ∫ x, u x * F x ∂Γ

/-- Only the bounded observable needs to be centered. The density u sets
the observation law while v and w supply the log contrast. -/
def logCovariance (Γ : Measure Ω) (u v w F : Ω → ℝ) : ℝ :=
  ∫ x, u x * (Real.log (v x) - Real.log (w x)) * (F x - expectation Γ u F) ∂Γ

variable {Γ : Measure Ω} {u v w F : Ω → ℝ} {E h : ℝ}

theorem IsDensity.abs_expectation_le_one (hu : IsDensity Γ u)
    (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) : |expectation Γ u F| ≤ 1 := by
  rw [expectation, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hu.integrable ?_).trans_eq hu.integral_eq_one
  filter_upwards [hu.positive, hF] with x hx hf
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx]
  exact mul_le_of_le_one_right hx.le hf

theorem IsDensity.centered_bound (hu : IsDensity Γ u) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    ∀ᵐ x ∂Γ, ‖F x - expectation Γ u F‖ ≤ 2 := by
  have h := hu.abs_expectation_le_one hF
  filter_upwards [hF] with x hx
  rw [Real.norm_eq_abs]
  exact (abs_sub _ _).trans ((add_le_add hx h).trans_eq (by norm_num))

theorem IsDensity.centered_expectation (hv : IsDensity Γ v) (hm : AEMeasurable F Γ)
    (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) (z : ℝ) :
    (∫ x, v x * (F x - z) ∂Γ) = expectation Γ v F - z := by
  have hi := hv.integrable.mul_bdd hm.aestronglyMeasurable
    (show ∀ᵐ x ∂Γ, ‖F x‖ ≤ 1 by simpa only [Real.norm_eq_abs] using hF)
  simp only [mul_sub]
  rw [integral_sub hi (hv.integrable.mul_const z), integral_mul_const, hv.integral_eq_one, one_mul]
  rfl

/-- A constant log shift does not contribute to the centered integral. -/
theorem IsDensity.integral_centered_zero (hu : IsDensity Γ u) (hm : AEMeasurable F Γ)
    (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    (∫ x, u x * (F x - expectation Γ u F) ∂Γ) = 0 := by
  rw [hu.centered_expectation hm hF, sub_self]

/-- Subtracting two integrable log increments cancels the reference logarithm. -/
theorem logCovariance_sub (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    logCovariance Γ u v w F = logCovariance Γ u v u F - logCovariance Γ u w u F := by
  have hmc : AEStronglyMeasurable (fun x => F x - expectation Γ u F) Γ :=
    hm.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hbc := hu.centered_bound hF
  unfold logCovariance
  rw [← integral_sub ((hv'.integrable_log hu hv).mul_bdd hmc hbc)
      ((hw'.integrable_log hu hw).mul_bdd hmc hbc)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- Replacing the perturbed density by its log increment costs at most
twice the one-sided relative entropy for an observable bounded by one. -/
theorem likelihood_increment_le (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (hv' : LogSquareBound Γ u v E) (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    |expectation Γ v F - expectation Γ u F - logCovariance Γ u v u F| ≤
      2 * ∫ x, logResidual (u x) (v x) ∂Γ := by
  let G := fun x => F x - expectation Γ u F
  have hmc : AEStronglyMeasurable G Γ :=
    hm.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hbc := hu.centered_bound hF
  have hd : Integrable (fun x => v x * G x - u x * G x) Γ :=
    (hv.integrable.mul_bdd hmc hbc).sub (hu.integrable.mul_bdd hmc hbc)
  have he : expectation Γ v F - expectation Γ u F - logCovariance Γ u v u F =
      ∫ x, logResidual (u x) (v x) * G x ∂Γ := by
    unfold logCovariance
    rw [← hv.centered_expectation hm hF (expectation Γ u F)]
    calc
      _ = ((∫ x, v x * G x ∂Γ) - ∫ x, u x * G x ∂Γ) -
            ∫ x, u x * (Real.log (v x) - Real.log (u x)) * G x ∂Γ := by
          simp only [G, hu.integral_centered_zero hm hF, sub_zero]
      _ = _ := by
          rw [← integral_sub (hv.integrable.mul_bdd hmc hbc) (hu.integrable.mul_bdd hmc hbc),
            ← integral_sub hd ((hv'.integrable_log hu hv).mul_bdd hmc hbc)]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x => by unfold logResidual; ring)
  rw [he, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hv'.integrable_residual hu hv).const_mul 2) ?_
  filter_upwards [hu.positive, hv.positive, hbc] with x hx hy hb
  have hp := logResidual_nonneg hx hy
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hb hp

/-- The signed difference has error at most 8 E² if both perturbations
satisfy the same two-sided log-square estimate E². -/
theorem likelihood_difference_le (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (hw : IsDensity Γ w) (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    |expectation Γ v F - expectation Γ w F - logCovariance Γ u v w F| ≤ 8 * E ^ 2 := by
  have hvb := likelihood_increment_le hu hv hv' hm hF
  have hwb := likelihood_increment_le hu hw hw' hm hF
  rw [logCovariance_sub hu hv hw hv' hw' hm hF,
    show expectation Γ v F - expectation Γ w F -
        (logCovariance Γ u v u F - logCovariance Γ u w u F) =
      (expectation Γ v F - expectation Γ u F - logCovariance Γ u v u F) -
      (expectation Γ w F - expectation Γ u F - logCovariance Γ u w u F) by ring]
  refine (abs_sub _ _).trans ?_
  linarith only [hvb, hwb, hv'.integral_residual_le hu hv, hw'.integral_residual_le hu hw]

/-- A symmetric finite difference in the observation parameter. -/
theorem likelihood_difference_quotient (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (hw : IsDensity Γ w) (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) (hh : 0 < h) :
    |(expectation Γ v F - expectation Γ w F) / (2 * h) -
      logCovariance Γ u v w F / (2 * h)| ≤ 4 * E ^ 2 / h := by
  have hp : 0 < 2 * h := by positivity
  rw [← sub_div, abs_div, abs_of_pos hp]
  exact (div_le_div_of_nonneg_right (likelihood_difference_le hu hv hw hv' hw' hm hF)
    hp.le).trans_eq (by ring)

/-- Ising II (8b), allowing a loss δ in the Hölder exponent of the
log-likelihood estimate. At δ = 0 the error is 4 B² N⁸ L² h. -/
theorem likelihood_difference_holder {B N L δ : ℝ}
    (hu : IsDensity Γ u) (hv : IsDensity Γ v) (hw : IsDensity Γ w)
    (hv' : LogSquareBound Γ u v (B * N ^ 4 * L * h ^ (1 - δ)))
    (hw' : LogSquareBound Γ u w (B * N ^ 4 * L * h ^ (1 - δ)))
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) (hh : 0 < h) :
    |(expectation Γ v F - expectation Γ w F) / (2 * h) -
      logCovariance Γ u v w F / (2 * h)| ≤
        4 * B ^ 2 * N ^ 8 * L ^ 2 * h ^ (1 - 2 * δ) := by
  refine (likelihood_difference_quotient hu hv hw hv' hw' hm hF hh).trans_eq ?_
  have hp : (h ^ (1 - δ)) ^ 2 / h = h ^ (1 - 2 * δ) := by
    rw [sq, ← Real.rpow_add hh, show 1 - δ + (1 - δ) = 1 - 2 * δ + 1 by ring,
      Real.rpow_add hh, Real.rpow_one, mul_div_cancel_right₀ _ hh.ne']
  rw [← hp]
  ring

end UniqueCFT.Observation
end
