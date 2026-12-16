module

public import UniqueCFT.Entropy.Inner.Far.Track
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vertical sweep Jacobian is r cos θ. On the selected sector
it is bounded below by half the radius, uniformly in the aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set MeasureTheory Real

private def pairCoord (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-(r * sin p.2), r * (cos p.2 - 1) + p.1)

private def coordinateDerivative (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![0, -(r*cos p.2); 1, r*(-sin p.2)]).toContinuousLinearMap

private theorem coordinate_hasFDerivAt (r : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (pairCoord r) (coordinateDerivative r p) p := by
  have hu : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have ht : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  unfold coordinateDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (ht.sin.const_mul r).neg.prodMk (((ht.cos.sub_const 1).const_mul r).add hu) using 1
  ext <;> simp

private theorem coordinate_det (r : ℝ) (p : ℝ × ℝ) :
    (coordinateDerivative r p).det = r * cos p.2 := by
  simp only [coordinateDerivative, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

variable {r : ℝ} {g : Column}

theorem Column.Valid.track_integral (h : g.Valid) (hr : 0 < r) (f : ℂ → ℝ) :
    (∫ z in g.track r, f z) =
      ∫ p in g.sweepBand, r * cos p.2 * f (pass r p) := by
  have he : g.track r = Complex.measurableEquivRealProd.symm '' (pairCoord r '' g.sweepBand) := by
    rw [image_image]
    rfl
  have hi : InjOn (pairCoord r) g.sweepBand := by
    intro x hx y hy hxy
    exact h.pass_injOn hr hx hy (congrArg Complex.measurableEquivRealProd.symm hxy)
  have hd (x) (_ : x ∈ g.sweepBand) :
      HasFDerivWithinAt (pairCoord r) (coordinateDerivative r x) g.sweepBand x :=
    (coordinate_hasFDerivAt r x).hasFDerivWithinAt
  rw [he, Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume g.measurable_sweepBand hd hi]
  refine setIntegral_congr_fun g.measurable_sweepBand fun p hp => ?_
  rw [coordinate_det, abs_of_pos (mul_pos hr (h.cos_pos (h.section_angle hp.2))), smul_eq_mul]
  rfl

theorem Column.Valid.track_control (h : g.Valid) (hr : 0 < r) {f : ℂ → ℝ} {B : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ B)
    {d : ℝ → ℝ} (hi : IntegrableOn d (sectionArc g.β g.b)) (hn : ∀ θ, 0 ≤ d θ)
    (hu : ∀ x ∈ g.sweepBand, d x.2 ≤ f (pass r x)) :
    g.ρ * (r/2 * ∫ θ in sectionArc g.β g.b, d θ) ≤ ∫ z in g.track r, f z := by
  let μ := (volume : Measure ℝ).restrict (Ioo 0 g.ρ)
  let ν := (volume : Measure ℝ).restrict (sectionArc g.β g.b)
  have : IsFiniteMeasure μ := by unfold μ; infer_instance
  have : IsFiniteMeasure ν := by unfold ν sectionArc; infer_instance
  have hhi : Integrable (fun p : ℝ × ℝ => r/2 * d p.2) (μ.prod ν) := (hi.const_mul (r/2)).comp_snd μ
  have hhf : Integrable (fun p : ℝ × ℝ => r * cos p.2 * f (pass r p)) (μ.prod ν) := by
    apply Integrable.of_bound ((measurable_const.mul
      (measurable_cos.comp measurable_snd)).mul
        (hf.comp (pass_continuous r).measurable)).aestronglyMeasurable (r*B)
    refine .of_forall fun p => ?_
    change ‖r * cos p.2 * f (pass r p)‖ ≤ r*B
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_pos hr]
    exact mul_le_mul (mul_le_of_le_one_right hr.le (abs_cos_le_one _))
      (hb _) (abs_nonneg _) hr.le
  rw [h.track_integral hr]
  have ha : ∀ᵐ p ∂μ.prod ν, p ∈ g.sweepBand := by
    unfold μ ν
    rw [Measure.prod_restrict]
    exact ae_restrict_mem g.measurable_sweepBand
  change _ ≤ ∫ p in Ioo 0 g.ρ ×ˢ sectionArc g.β g.b, r * cos p.2 * f (pass r p) ∂volume.prod volume
  rw [← Measure.prod_restrict]
  refine le_trans (le_of_eq ?_) (integral_mono_ae hhi hhf ?_)
  · rw [integral_prod _ hhi]
    simp only [μ,ν,integral_const_mul,setIntegral_const,volume_real_Ioo,sub_zero,
      max_eq_left h.depth_pos.le,smul_eq_mul]
    ring
  · filter_upwards [ha] with p hp
    have hc : r/2 ≤ r*cos p.2 := by
      linarith only [mul_le_mul_of_nonneg_left (h.cos_lower (h.section_angle hp.2)) hr.le]
    exact mul_le_mul hc (hu p hp)
      (hn _) (mul_nonneg hr.le (h.cos_pos (h.section_angle hp.2)).le)

end UniqueCFT.Entropy.Sweep.Inner.Far
end
