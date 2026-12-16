module

public import UniqueCFT.Observation.FiniteDifference
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.Ring

/-! The likelihood estimates can be used either as weighted integrals on
the common reference space or as expectations and covariances under the
probability laws of the observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The measure with real density u against Γ. -/
def densityMeasure (Γ : Measure Ω) (u : Ω → ℝ) : Measure Ω :=
  Γ.withDensity (fun x => ENNReal.ofReal (u x))

variable {Γ : Measure Ω} {u v w F : Ω → ℝ} {E h : ℝ}

theorem IsDensity.isProbabilityMeasure (hu : IsDensity Γ u) :
    IsProbabilityMeasure (densityMeasure Γ u) := by
  constructor
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hu.integrable (hu.positive.mono fun _ h => h.le),
    hu.integral_eq_one, ENNReal.ofReal_one]

theorem IsDensity.integral_densityMeasure (hu : IsDensity Γ u) (F : Ω → ℝ) :
    (∫ x, F x ∂densityMeasure Γ u) = expectation Γ u F := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hu.integrable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hu.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

theorem IsDensity.integrable_densityMeasure_iff (hu : IsDensity Γ u) (F : Ω → ℝ) :
    Integrable F (densityMeasure Γ u) ↔ Integrable (fun x => u x * F x) Γ := by
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul₀'
    hu.integrable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hu.positive] with x hx
  rw [ENNReal.toReal_ofReal hx.le, smul_eq_mul]

/-- Recover the hypotheses in weighted-integral form from L² estimates
stated under each observation law. -/
theorem LogSquareBound.of_memLp (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (h₁ : MemLp (fun x => Real.log (v x) - Real.log (u x)) 2 (densityMeasure Γ u))
    (h₂ : MemLp (fun x => Real.log (v x) - Real.log (u x)) 2 (densityMeasure Γ v))
    (hb₁ : (∫ x, (Real.log (v x) - Real.log (u x)) ^ 2 ∂densityMeasure Γ u) ≤ E ^ 2)
    (hb₂ : (∫ x, (Real.log (v x) - Real.log (u x)) ^ 2 ∂densityMeasure Γ v) ≤ E ^ 2) :
    LogSquareBound Γ u v E := by
  rw [hu.integral_densityMeasure] at hb₁
  rw [hv.integral_densityMeasure] at hb₂
  exact ⟨(hu.integrable_densityMeasure_iff _).mp h₁.integrable_sq,
    (hv.integrable_densityMeasure_iff _).mp h₂.integrable_sq, hb₁, hb₂⟩

/-- The full log contrast is square-integrable under the original law. -/
theorem LogSquareBound.memLp_contrast (hv' : LogSquareBound Γ u v E)
    (hw' : LogSquareBound Γ u w E) (hu : IsDensity Γ u)
    (hv : IsDensity Γ v) (hw : IsDensity Γ w) :
    MemLp (fun x => Real.log (v x) - Real.log (w x)) 2 (densityMeasure Γ u) := by
  have ha : densityMeasure Γ u ≪ Γ := withDensity_absolutelyContinuous _ _
  have hlog (q : Ω → ℝ) (hq : IsDensity Γ q) (h : LogSquareBound Γ u q E) :
      MemLp (fun x => Real.log (q x) - Real.log (u x)) 2 (densityMeasure Γ u) := by
    have hm := (hq.integrable.aemeasurable.log.sub hu.integrable.aemeasurable.log)
    apply (memLp_two_iff_integrable_sq (hm.mono_ac ha).aestronglyMeasurable).mpr
    exact (hu.integrable_densityMeasure_iff _).mpr h.left_integrable
  have he : ((fun x => Real.log (v x) - Real.log (u x)) -
      (fun x => Real.log (w x) - Real.log (u x))) =
      (fun x => Real.log (v x) - Real.log (w x)) := by
    funext x
    simp only [Pi.sub_apply, sub_sub_sub_cancel_right]
  rw [← he]
  exact (hlog v hv hv').sub (hlog w hw hw')

/-- Centering the log contrast as well has no effect, since the observation
has already been centered. -/
theorem logCovariance_eq_covariance (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (hw : IsDensity Γ w) (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) :
    logCovariance Γ u v w F =
      covariance (fun x => Real.log (v x) - Real.log (w x)) F (densityMeasure Γ u) := by
  let X := fun x => Real.log (v x) - Real.log (w x)
  let m := expectation Γ u X
  let G := fun x => F x - expectation Γ u F
  have hi : Integrable (fun x => u x * X x) Γ := by
    have := hu.isProbabilityMeasure
    exact (hu.integrable_densityMeasure_iff _).mp
      ((hv'.memLp_contrast hw' hu hv hw).integrable (by norm_num))
  have hmg : AEStronglyMeasurable G Γ :=
    hm.aestronglyMeasurable.sub aestronglyMeasurable_const
  have hg : ∀ᵐ x ∂Γ, ‖G x‖ ≤ 2 := hu.centered_bound hF
  have hz : (∫ x, m * (u x * G x) ∂Γ) = 0 := by
    rw [integral_const_mul, hu.integral_centered_zero hm hF, mul_zero]
  unfold covariance
  rw [hu.integral_densityMeasure, hu.integral_densityMeasure, hu.integral_densityMeasure]
  change (∫ x, u x * X x * G x ∂Γ) = ∫ x, u x * ((X x - m) * G x) ∂Γ
  rw [← sub_zero (∫ x, u x * X x * G x ∂Γ), ← hz,
    ← integral_sub (hi.mul_bdd hmg hg) ((hu.integrable.mul_bdd hmg hg).const_mul m)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

/-- Symmetric finite differences written directly with the three probability
measures and the ordinary covariance of the two random variables. -/
theorem likelihood_quotient_covariance (hu : IsDensity Γ u) (hv : IsDensity Γ v)
    (hw : IsDensity Γ w) (hv' : LogSquareBound Γ u v E) (hw' : LogSquareBound Γ u w E)
    (hm : AEMeasurable F Γ) (hF : ∀ᵐ x ∂Γ, |F x| ≤ 1) (hh : 0 < h) :
    |((∫ x, F x ∂densityMeasure Γ v) - ∫ x, F x ∂densityMeasure Γ w) / (2 * h) -
      covariance (fun x => Real.log (v x) - Real.log (w x)) F (densityMeasure Γ u) /
        (2 * h)| ≤ 4 * E ^ 2 / h := by
  rw [hv.integral_densityMeasure, hw.integral_densityMeasure,
    ← logCovariance_eq_covariance hu hv hw hv' hw' hm hF]
  exact likelihood_difference_quotient hu hv hw hv' hw' hm hF hh

end UniqueCFT.Observation
end
