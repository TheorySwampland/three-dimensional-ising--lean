module

public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Test
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Shift
public import UniqueCFT.Field.GNS.Derivative
import OSReconstruction.Wightman.Reconstruction.TranslationInvariantSchwartz

/-! Translation differentiation for the Schwartz operator map. The
derivative of the translated test is the transpose derivative at the
insertion. Real magnetic tests therefore use the same sign convention. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Oscillation

open MeasureTheory Filter
open scoped ContDiff InnerProductSpace
open QFTInfra.Foundation UniqueCFT.Diamond UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped SchwartzMap
open UniqueCFT.GNS.Spectrum
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {K : ℝ}
open UniqueCFT Domain

/-- Translation by a displacement has the same sign as on magnetic letters. -/
theorem complexify_shift (v : Point 2) (f : 𝓢(Point 2, ℝ)) :
    complexify (GNS.shift v f) = (complexify f).compSubConstCLM ℂ v := by
  ext x
  rfl

theorem complexify_derivative (v : Point 2) (f : 𝓢(Point 2, ℝ)) :
    complexify (GNS.testDerivative v f) = LineDeriv.lineDerivOp (-v) (complexify f) := by
  ext x
  have hd : fderiv ℝ (complexify f) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
  rw [complexify_apply, GNS.testDerivative_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    hd, ContinuousLinearMap.comp_apply, map_neg]
  rfl

omit [CompleteSpace E] in
/-- Differentiation in operator norm even though the original point matrix
need only be strongly continuous. -/
theorem translation_deriv (T : 𝓢(Point 2, ℂ) →L[ℂ] (E →L[ℂ] E)) (v : Point 2)
    (f : 𝓢(Point 2, ℂ)) :
    HasDerivAt (fun s : ℝ => T (f.compSubConstCLM ℂ (s • v)))
      (T (LineDeriv.lineDerivOp (-v) f)) 0 := by
  have hh (s : ℝ) : SCV.translateSchwartz (s • (-v)) f = f.compSubConstCLM ℂ (s • v) := by
    ext x
    rw [SCV.translateSchwartz_apply, SchwartzMap.compSubConstCLM_apply, smul_neg, sub_eq_add_neg]
  have ht := ((T.restrictScalars ℝ).continuous.tendsto _).comp
    (OSReconstruction.tendsto_diffQuotient_translateSchwartz_zero f (-v))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [Function.comp_def, map_smul, map_sub, hh, zero_add, zero_smul,
    SchwartzMap.compSubConstCLM_zero] using! ht

/-- The operator commutator on the strong generator domain follows from
covariance and the test derivative, without a formal product rule for
unbounded operators. -/
theorem translation_energy (V : OneParameterUnitaryGroup E)
    (T : 𝓢(Point 2, ℂ) →L[ℂ] (E →L[ℂ] E)) (v : Point 2) (f : 𝓢(Point 2, ℂ))
    (ht : ∀ s : ℝ, ∀ z, V.U s (T f z) = T (f.compSubConstCLM ℂ (s • v)) (V.U s z))
    {x : E} (hx : x ∈ V.generatorDomain) :
    T f x ∈ V.generatorDomain ∧
      energy V (T f x) = Complex.I⁻¹ • T (LineDeriv.lineDerivOp (-v) f) x + T f (energy V x) := by
  have hd := ((ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0
    (translation_deriv T v f)).clm_apply (hasDerivAt_energy V hx)
  change HasDerivAt (fun s : ℝ => T (f.compSubConstCLM ℂ (s • v)) (V.U s x))
    (T (LineDeriv.lineDerivOp (-v) f) (V.U 0 x) +
      T (f.compSubConstCLM ℂ ((0:ℝ) • v)) (Complex.I • energy V x)) 0 at hd
  simp only [← ht, V.zero, one_apply_eq_self, zero_smul, SchwartzMap.compSubConstCLM_zero,
    map_smul] at hd
  apply energy_derivative_eq V
  rw [smul_add, smul_inv_smul₀ Complex.I_ne_zero]
  exact hd

variable (hU : PositiveSpectrum U) (i l : ℕ) (A : Place → E →L[ℂ] E)
    (ha : ∀ x, Continuous (fun y => A y x)) (hb : ∀ y, ‖A y‖ ≤ K)

theorem operator_energy (f : 𝓢(Point 2, ℂ)) {x : E} (hx : x ∈ U.generatorDomain) :
    operator hU i l A ha hb f x ∈ U.generatorDomain ∧
      energy U (operator hU i l A ha hb f x) =
        Complex.I⁻¹ • operator hU i l A ha hb (LineDeriv.lineDerivOp (-time) f) x +
          operator hU i l A ha hb f (energy U x) :=
  translation_energy U (operatorCLM hU i l A ha hb) time f (operator_time hU i l A ha hb f) hx

end StressTensor.IsingIII.RealTime.Oscillation
end
