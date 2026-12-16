module

public import UniqueCFT.Entropy.Inner.Radial.Chart
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Area measure on a moving circular arc in radius and normal angle.
The graph is one-to-one on each open arc throughout the motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set Geometry.Polygon MeasureTheory

private def chartPair (n : ℕ) (q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((q - p.1) * tan (turn n / 2) + p.1 * sin p.2, q - p.1 + p.1 * cos p.2)

private theorem chartPair_eq (n : ℕ) (q : ℝ) (p : ℝ × ℝ) :
    Complex.measurableEquivRealProd.symm (chartPair n q p) = radialChart n q p := by
  simp only [radialChart, radialVertex, capPoint, zero_add]
  rfl

private def chartDerivative (n : ℕ) (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![sin p.2 - tan (turn n / 2), p.1 * cos p.2; cos p.2 - 1, -p.1 * sin p.2]).toContinuousLinearMap

private theorem chart_hasFDerivAt (n : ℕ) (q : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (chartPair n q) (chartDerivative n p) p := by
  have hr : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) p := hasFDerivAt_fst
  have ht : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) p := hasFDerivAt_snd
  unfold chartDerivative
  rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
  convert! (((hr.const_sub q).mul_const (tan (turn n / 2))).add
    (hr.mul ht.sin)).prodMk ((hr.const_sub q).add (hr.mul ht.cos)) using 1
  ext <;> simp <;> ring

private theorem chart_det (n : ℕ) (p : ℝ × ℝ) :
    (chartDerivative n p).det = p.1 * radialWeight n p.2 := by
  simp only [chartDerivative, radialWeight, LinearMap.det_toContinuousLinearMap,
    LinearMap.det_toLin, Matrix.det_fin_two_of]
  linarith only [congrArg (fun u => p.1 * u) (sin_sq_add_cos_sq p.2)]

variable {n : ℕ} {s t : ℝ}

theorem radialChart_integral (hn : 2 ≤ n) (q : ℝ) (hs : 0 < s) (f : ℂ → ℝ) :
    (∫ z in radialChart n q '' (Ioc s t ×ˢ Ioo 0 (turn n)), f z) =
      ∫ p in Ioc s t ×ˢ Ioo 0 (turn n), (p.1 * radialWeight n p.2) * f (radialChart n q p) := by
  let E := Ioc s t ×ˢ Ioo 0 (turn n)
  have hm : MeasurableSet E := measurableSet_Ioc.prod measurableSet_Ioo
  have he : radialChart n q '' E =
      Complex.measurableEquivRealProd.symm '' (chartPair n q '' E) := by
    rw [image_image]
    simp_rw [chartPair_eq]
  have hi : InjOn (chartPair n q) E := by
    intro x hx y hy hxy
    exact radialChart_injOn hn q hs hx hy (by rw [← chartPair_eq, ← chartPair_eq, hxy])
  have hd (x) (_ : x ∈ E) : HasFDerivWithinAt (chartPair n q) (chartDerivative n x) E x :=
    (chart_hasFDerivAt n q x).hasFDerivWithinAt
  rw [he, Complex.volume_preserving_equiv_real_prod.symm.setIntegral_image_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume hm hd hi]
  refine setIntegral_congr_fun hm fun p hp => ?_
  rw [chart_det, abs_of_pos (mul_pos (hs.trans hp.1.1) (radialWeight_pos hn hp.2)),
    smul_eq_mul, chartPair_eq]

theorem radialChart_integral_open (hn : 2 ≤ n) (q : ℝ) (hs : 0 < s) (f : ℂ → ℝ) :
    (∫ z in radialChart n q '' (Ioc s t ×ˢ Ioo 0 (turn n)), f z) =
      ∫ p in Ioo s t ×ˢ Ioo 0 (turn n), (p.1 * radialWeight n p.2) * f (radialChart n q p) := by
  rw [radialChart_integral hn q hs]
  exact setIntegral_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Ioc.symm .rfl)

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
