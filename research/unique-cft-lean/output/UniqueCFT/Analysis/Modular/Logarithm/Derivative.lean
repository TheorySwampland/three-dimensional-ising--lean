module

public import UniqueCFT.Analysis.Modular.Logarithm.Fubini
public import UniqueCFT.Analysis.Modular.Logarithm.Motion
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The first derivative of a modular matrix coefficient at zero,
under only the integrability hypothesis for the resolvent gap. The
argument estimates a scalar first moment and never assumes that the
vector belongs to the domain of the infinitesimal generator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open MeasureTheory Filter Complex Set
open scoped Topology Real InnerProductSpace

/-- Differentiate a Fourier transform of a finite measure with finite
first moment. -/
theorem hasDerivAt_phase {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hi : Integrable f μ) :
    HasDerivAt (fun t : ℝ => ∫ y, Complex.exp (t * (I * f y)) ∂μ)
      (I * ((∫ y, f y ∂μ : ℝ) : ℂ)) 0 := by
  let F (t : ℝ) (y : X) := Complex.exp (t * (I * f y))
  let D (t : ℝ) (y : X) := F t y * (I * f y)
  have hm : AEStronglyMeasurable (fun y => (f y : ℂ)) μ :=
    continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable
  have he (t : ℝ) : AEStronglyMeasurable (F t) μ :=
    continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul (aestronglyMeasurable_const.mul hm))
  have hd : HasDerivAt (fun t => ∫ y, F t y ∂μ) (∫ y, D 0 y ∂μ) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := fun y => ‖f y‖) (s := univ) univ_mem
      (Eventually.of_forall he) ?_ ((he 0).mul (aestronglyMeasurable_const.mul hm))
      ?_ hi.norm ?_).2
    · simp [F]
    · refine ae_of_all _ fun y t _ => ?_
      unfold D F
      rw [norm_mul, norm_phase, norm_mul, norm_I, norm_real, one_mul, one_mul]
    · refine ae_of_all _ fun y t _ => ?_
      simpa only [ofReal_one, one_mul] using!
        ((hasDerivAt_id' t).ofReal_comp.mul_const (I * f y)).cexp
  simpa only [D, F, ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_const_mul, integral_complex_ofReal] using hd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

/-- The entropy is the first moment of the negative modular logarithm.
The factor 2π reflects the time convention used for the modular group. -/
theorem hasDerivAt_motion (hi : IntegrableOn (gap S x) (Ioi 0)) :
    HasDerivAt (fun t : ℝ => ⟪x, motion S t x⟫_ℂ)
      (I * ((entropy S x / (2 * π) : ℝ) : ℂ)) 0 := by
  obtain ⟨hlog, he⟩ := entropy_integral S x hi
  have ha : Integrable (fun s => angular s.val) (spectral S x) := hlog.div_const (2 * π)
  simp_rw [motion_integral S x, he, ← integral_div]
  exact hasDerivAt_phase ha

end UniqueCFT.Modular.Logarithm
end
