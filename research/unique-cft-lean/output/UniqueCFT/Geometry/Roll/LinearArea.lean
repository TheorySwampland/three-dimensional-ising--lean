module

public import UniqueCFT.Geometry.Roll.LinearClock
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Jacobian on a strictly exposed sector of the shrinking disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory

private def chart (R κ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1+live R κ p.1*sin p.2,live R κ p.1*cos p.2)

private def differential (R κ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![1-κ*sin p.2, live R κ p.1*cos p.2; -(κ*cos p.2), -live R κ p.1*sin p.2]).toContinuousLinearMap

private theorem hasFDerivAt_chart (R κ : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (chart R κ) (differential R κ p) p := by
  have hu : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have ht : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  have hv := (hu.const_mul κ).const_sub R
  unfold differential
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (hu.add (hv.mul ht.sin)).prodMk (hv.mul ht.cos) using 1
  ext <;> simp [live] <;> ring

private theorem det_chart (R κ : ℝ) (p : ℝ × ℝ) :
    (differential R κ p).det = -(live R κ p.1 * (sin p.2-κ)) := by
  simp only [differential,LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  linear_combination live R κ p.1 * κ * sin_sq_add_cos_sq p.2

private theorem region_image (R κ h η : ℝ) :
    region R κ h η = Complex.measurableEquivRealProd.symm ''
      (chart R κ '' (Ioo 0 h ×ˢ sector κ η)) := by
  rw [image_image]
  rfl

variable {R κ h η : ℝ} {f : ℂ → ℝ}

theorem Run.integral_region (g : Run R κ h) (hη : 0 < η)
    (hf : IntegrableOn f (region R κ h η)) :
    IntegrableOn (fun s => ∫ θ in sector κ η, live R κ s * (sin θ-κ) * f (mark R κ s θ)) (Ioo 0 h) ∧
    (∫ z in region R κ h η, f z) =
      ∫ s in Ioo 0 h, ∫ θ in sector κ η, live R κ s * (sin θ-κ) * f (mark R κ s θ) := by
  let A := Ioo 0 h ×ˢ sector κ η
  let F := f ∘ Complex.measurableEquivRealProd.symm
  let J (p : ℝ × ℝ) := live R κ p.1 * (sin p.2-κ) * f (mark R κ p.1 p.2)
  have hm : MeasurableSet A := measurableSet_Ioo.prod (sector_measurable κ η)
  have hd : ∀ p ∈ A, HasFDerivWithinAt (chart R κ) (differential R κ p) A p :=
    fun p _ => (hasFDerivAt_chart R κ p).hasFDerivWithinAt
  have hu : InjOn (chart R κ) A :=
    fun _ hx _ hy he => g.mark_inj hη hx hy (congrArg Complex.measurableEquivRealProd.symm he)
  have he : EqOn (fun p => |(differential R κ p).det| • F (chart R κ p)) J A := by
    intro p hp
    dsimp only
    rw [det_chart, abs_neg, abs_of_pos (mul_pos (g.pos (Ioo_subset_Icc_self hp.1))
      (sub_pos.mpr ((lt_add_of_pos_right κ hη).trans hp.2.2))),smul_eq_mul]
    rfl
  rw [region_image,Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at hf
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd hu F).mp hf
  have hj : IntegrableOn J A := hi.congr_fun he hm
  have hh : (∫ z in region R κ h η, f z) = ∫ p in A, J p := by
    rw [region_image,Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hu F).trans
      (setIntegral_congr_fun hm he)
  change Integrable J ((volume.prod volume).restrict (Ioo 0 h ×ˢ sector κ η)) at hj
  rw [hh]
  change _ ∧ (∫ p in Ioo 0 h ×ˢ sector κ η, J p ∂volume.prod volume) = _
  rw [← Measure.prod_restrict] at hj ⊢
  exact ⟨hj.integral_prod_left,integral_prod J hj⟩

end UniqueCFT.Geometry.Roll.Linear
end
