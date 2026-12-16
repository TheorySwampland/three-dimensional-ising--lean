module

public import UniqueCFT.Geometry.Crown.SweepChart
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.LinearCombination

/-! Change of variables on the swept portion of the actual circle.
The Jacobian includes both the physical radius and the loss of speed
at a fixed point of tangency. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real MeasureTheory

variable (g : Layout)

def differential (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![sin p.2 - g.s, p.1 * cos p.2; cos p.2 - g.c, -p.1 * sin p.2]).toContinuousLinearMap

theorem hasFDerivAt_chart (p : ℝ × ℝ) :
    HasFDerivAt g.chart (g.differential p) p := by
  unfold differential
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert!
    HasFDerivAt.prodMk (𝕜 := ℝ)
      ((hasFDerivAt_fst.mul (((hasDerivAt_sin p.2).comp_hasFDerivAt p
        hasFDerivAt_snd).sub_const g.s)).const_add g.X)
      (hasFDerivAt_fst.mul (((hasDerivAt_cos p.2).comp_hasFDerivAt p
        hasFDerivAt_snd).sub_const g.c)) using 2 <;>
    simp [smul_smul, add_comm, neg_mul, smul_neg, neg_smul _ (ContinuousLinearMap.snd ℝ ℝ ℝ)]

theorem det_chart (p : ℝ × ℝ) :
    (g.differential p).det = -(p.1 * g.speed p.2) := by
  unfold differential speed
  simp only [LinearMap.det_toContinuousLinearMap,LinearMap.det_toLin,Matrix.det_fin_two_of]
  linear_combination -p.1 * sin_sq_add_cos_sq p.2

theorem area_image (n : ℕ) (b e : ℝ) :
    g.area n b e = Complex.measurableEquivRealProd.symm ''
      (g.chart '' (Ioo b e ×ˢ Ioo 0 (cut n))) := by
  rw [image_image]
  rfl

variable {g} {n : ℕ} {N b e : ℝ} {f : ℂ → ℝ}

theorem Track.integral_area (h : g.Track n N b e)
    (hf : IntegrableOn f (g.area n b e)) :
    IntegrableOn (fun r => ∫ θ in Ioo 0 (cut n), r * g.speed θ * f (g.tip r θ)) (Ioo b e) ∧
    (∫ z in g.area n b e, f z) =
      ∫ r in Ioo b e, ∫ θ in Ioo 0 (cut n), r * g.speed θ * f (g.tip r θ) := by
  let A := Ioo b e ×ˢ Ioo 0 (cut n)
  let F := f ∘ Complex.measurableEquivRealProd.symm
  let J (p : ℝ × ℝ) := p.1 * g.speed p.2 * f (g.tip p.1 p.2)
  have hm : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hd : ∀ p ∈ A, HasFDerivWithinAt g.chart (g.differential p) A p :=
    fun p _ => (g.hasFDerivAt_chart p).hasFDerivWithinAt
  have he : EqOn (fun p => |(g.differential p).det| • F (g.chart p)) J A := by
    intro p hp
    dsimp only
    rw [det_chart, abs_neg, abs_of_pos (mul_pos (h.pos (Ioo_subset_Icc_self hp.1))
      (h.speed_pos hp.2)),smul_eq_mul]
    rfl
  rw [area_image,Complex.volume_preserving_equiv_real_prod.symm.integrableOn_image
    Complex.measurableEquivRealProd.symm.measurableEmbedding] at hf
  have hi := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hd
    h.chart_inj F).mp hf
  have hj : IntegrableOn J A := hi.congr_fun he hm
  have hh : (∫ z in g.area n b e, f z) = ∫ p in A, J p := by
    rw [area_image,Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume hm hd h.chart_inj F).trans
      (setIntegral_congr_fun hm he)
  change Integrable J ((volume.prod volume).restrict (Ioo b e ×ˢ Ioo 0 (cut n))) at hj
  rw [hh]
  change _ ∧ (∫ p in Ioo b e ×ˢ Ioo 0 (cut n), J p ∂volume.prod volume) = _
  rw [← Measure.prod_restrict] at hj ⊢
  exact ⟨hj.integral_prod_left,integral_prod J hj⟩

end UniqueCFT.Geometry.Crown.Layout
end
