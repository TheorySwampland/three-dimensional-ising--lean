module

public import UniqueCFT.Observation.Rotation
public import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Convex comparison along the Gaussian interpolation. Only the derivative-side
integrability is assumed. Both the difference and centered estimates yield
integrability as part of the conclusion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open Set Filter

variable {f : E → ℝ} {g : ℝ → ℝ}

private def pathLaw : Measure ℝ := volume.restrict (Ioc 0 1)

private instance : IsProbabilityMeasure pathLaw :=
  ⟨by simp [pathLaw]⟩

/-- Derivative of the negative of the observable along the unit-time arc. -/
def arcSlope (f : E → ℝ) (z : E × E) : ℝ :=
  -(π / 2) * fderiv ℝ f z.1 z.2

theorem continuous_arcSlope (hf : ContDiff ℝ 1 f) : Continuous (arcSlope f) :=
  continuous_const.mul (hf.continuous_fderiv_apply one_ne_zero)

private theorem continuous_path (z : E × E) :
    Continuous (fun t : ℝ => rotation (t * (π / 2)) z) := by
  simp only [rotation_apply]
  fun_prop

private theorem integral_arcSlope (hf : ContDiff ℝ 1 f) (z : E × E) :
    (∫ t, arcSlope f (rotation (t * (π / 2)) z) ∂pathLaw) = f z.1 - f z.2 := by
  let F := fun t : ℝ => -f (rotation (t * (π / 2)) z).1
  have hd (t : ℝ) : HasDerivAt F (arcSlope f (rotation (t * (π / 2)) z)) t := by
    have ha := hasDerivAt_rotation_fst z (t * (π / 2))
    have hb := ((hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt _ ha)
    have h := (hb.scomp t ((hasDerivAt_id' t).mul_const (π / 2))).neg
    simpa only [F, Function.comp_def, Pi.neg_def, arcSlope, one_mul,
      neg_mul, smul_eq_mul] using h
  unfold pathLaw
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (((continuous_arcSlope hf).comp (continuous_path z)).intervalIntegrable _ _)]
  simp [F, rotation_start, rotation_end, sub_eq_add_neg, add_comm]

private theorem jensen_arcSlope (hf : ContDiff ℝ 1 f)
    (hg : Continuous g) (hc : ConvexOn ℝ univ g) (z : E × E) :
    g (f z.1 - f z.2) ≤ ∫ t, g (arcSlope f (rotation (t * (π / 2)) z)) ∂pathLaw := by
  rw [← integral_arcSlope hf z]
  have h := (continuous_arcSlope hf).comp (continuous_path z)
  exact hc.map_integral_le hg.continuousOn isClosed_univ (by simp)
    h.integrableOn_Ioc (hg.comp h).integrableOn_Ioc

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_rotated (h : E × E → ℝ) (hcont : Continuous h)
    (hpos : ∀ z, 0 ≤ h z) (hi : Integrable h ((stdGaussian E).prod (stdGaussian E))) :
    Integrable (fun z : E × E => ∫ t, h (rotation (t * (π / 2)) z) ∂pathLaw)
      ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫ z : E × E, ∫ t, h (rotation (t * (π / 2)) z) ∂pathLaw
      ∂(stdGaussian E).prod (stdGaussian E)) =
      ∫ z, h z ∂(stdGaussian E).prod (stdGaussian E) := by
  let μ := (stdGaussian E).prod (stdGaussian E)
  let H (p : ℝ × (E × E)) := h (rotation (p.1 * (π / 2)) p.2)
  have hH : Continuous H := by
    apply hcont.comp
    simp only [rotation_apply]
    fun_prop
  have he (t : ℝ) : (∫ z, H (t, z) ∂μ) = ∫ z, h z ∂μ := by
    have hp : MeasurePreserving (rotation (t * (π / 2))) μ μ := rotation_preserving _
    exact (integral_map hp.measurable.aemeasurable hcont.aestronglyMeasurable).symm.trans
      (by rw [hp.map_eq])
  have hI : Integrable H (pathLaw.prod μ) := by
    refine (integrable_prod_iff hH.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · exact Eventually.of_forall fun t =>
        (rotation_preserving (t * (π / 2))).integrable_comp_of_integrable hi
    · have hn (p : ℝ × (E × E)) : ‖H p‖ = H p :=
        Real.norm_of_nonneg (hpos _)
      simp only [hn, he]
      exact integrable_const _
  refine ⟨hI.integral_prod_right, ?_⟩
  change (∫ z, ∫ t, H (t, z) ∂pathLaw ∂μ) = ∫ z, h z ∂μ
  rw [← integral_prod_symm H hI, integral_prod H hI]
  simp [he]

/-- A convex function of a Gaussian difference is controlled by the same
function of the (rescaled) derivative evaluated on an independent Gaussian. -/
theorem convex_difference_le (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hc : ConvexOn ℝ univ g) (hn : ∀ a, 0 ≤ g a)
    (hi : Integrable (g ∘ arcSlope f) ((stdGaussian E).prod (stdGaussian E))) :
    Integrable (fun z : E × E => g (f z.1 - f z.2)) ((stdGaussian E).prod (stdGaussian E)) ∧
    (∫ z : E × E, g (f z.1 - f z.2) ∂(stdGaussian E).prod (stdGaussian E)) ≤
      ∫ z, g (arcSlope f z) ∂(stdGaussian E).prod (stdGaussian E) := by
  obtain ⟨hI, he⟩ := integral_rotated _ (hg.comp (continuous_arcSlope hf)) (fun _ => hn _) hi
  have hle := Eventually.of_forall (f := ae ((stdGaussian E).prod (stdGaussian E)))
    (jensen_arcSlope hf hg hc)
  have hdi : Integrable (fun z : E × E => g (f z.1 - f z.2))
      ((stdGaussian E).prod (stdGaussian E)) :=
    hI.mono_nonneg (hg.comp ((hf.continuous.comp continuous_fst).sub
      (hf.continuous.comp continuous_snd))).aestronglyMeasurable
        (Eventually.of_forall fun _ => hn _) hle
  exact ⟨hdi, (integral_mono_ae hdi hI hle).trans_eq he⟩

/-- Centering the observable does not increase the convex comparison bound. -/
theorem convex_centered_le (hf : ContDiff ℝ 1 f) (hfi : Integrable f (stdGaussian E))
    (hg : Continuous g) (hc : ConvexOn ℝ univ g) (hn : ∀ a, 0 ≤ g a)
    (hi : Integrable (g ∘ arcSlope f) ((stdGaussian E).prod (stdGaussian E))) :
    Integrable (fun x => g (f x - ∫ y, f y ∂stdGaussian E)) (stdGaussian E) ∧
    (∫ x, g (f x - ∫ y, f y ∂stdGaussian E) ∂stdGaussian E) ≤
      ∫ z, g (arcSlope f z) ∂(stdGaussian E).prod (stdGaussian E) := by
  obtain ⟨hI, he⟩ := convex_difference_le hf hg hc hn hi
  have hle : ∀ᵐ x ∂stdGaussian E, g (f x - ∫ y, f y ∂stdGaussian E) ≤
      ∫ y, g (f x - f y) ∂stdGaussian E := by
    filter_upwards [hI.prod_right_ae] with x hx
    have h := hc.map_integral_le hg.continuousOn isClosed_univ (by simp)
      ((integrable_const (f x)).sub hfi) hx
    simpa only [Pi.sub_apply, integral_sub (integrable_const _) hfi, integral_const,
      probReal_univ, one_smul] using h
  have hci : Integrable (fun x => g (f x - ∫ y, f y ∂stdGaussian E)) (stdGaussian E) :=
    hI.integral_prod_left.mono_nonneg
      (hg.comp (hf.continuous.sub continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hn _) hle
  rw [integral_prod _ hI] at he
  exact ⟨hci, (integral_mono_ae hci hI.integral_prod_left hle).trans he⟩

end UniqueCFT.Observation.Gaussian
end
