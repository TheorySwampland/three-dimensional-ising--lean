module

public import StressTensor.IsingIII.Covariance.Scalar.Laplace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrating the nonnegative Laplace kernel in both orders gives
the coefficient of the even subtracted cosine. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Scalar

open MeasureTheory Set Real

/-- The integral of every positive row equals a Cauchy density.
This supplies absolute integrability before exchanging the variables. -/
theorem weight_integrable :
    Integrable weight ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hc : Continuous weight := by unfold weight; fun_prop
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact (weight_row hs).1
  refine integrable_inv_one_add_sq.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro s hs
  simp only [Real.norm_of_nonneg (weight_nonneg hs _)]
  exact (weight_row hs).2.symm

theorem integrable_half :
    IntegrableOn (fun t : ℝ => (cos t - 1 + t ^ 2 / 2) / t ^ 4) (Ioi 0) := by
  refine (weight_integrable.integral_prod_right.div_const 6).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [weight_column ht, mul_div_cancel_left₀ _ (by norm_num : (6 : ℝ) ≠ 0)]

/-- The positive half of the subtracted cosine integral. -/
theorem integral_half :
    (∫ t : ℝ in Ioi 0, (cos t - 1 + t ^ 2 / 2) / t ^ 4) = π / 12 := by
  have he : 6 * (∫ t : ℝ in Ioi 0, (cos t - 1 + t ^ 2 / 2) / t ^ 4) = π / 2 := by
    rw [← integral_const_mul]
    calc
      _ = ∫ t : ℝ in Ioi 0, ∫ s : ℝ in Ioi 0, weight (s, t) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ ht => (weight_column ht).symm
      _ = ∫ s : ℝ in Ioi 0, ∫ t : ℝ in Ioi 0, weight (s, t) :=
        (integral_prod_symm weight weight_integrable).symm.trans
          (integral_prod weight weight_integrable)
      _ = ∫ s : ℝ in Ioi 0, (1 + s ^ 2)⁻¹ :=
        setIntegral_congr_fun measurableSet_Ioi fun _ hs => (weight_row hs).2
      _ = π / 2 := by rw [integral_Ioi_inv_one_add_sq, arctan_zero, sub_zero]
  linarith only [he]

/-- At unit frequency both halves give the same absolutely convergent integral. -/
theorem cosine_unit :
    Integrable (fun t : ℝ => (cos t - 1 + t ^ 2 / 2) / t ^ 4) volume ∧
    (∫ t : ℝ, (cos t - 1 + t ^ 2 / 2) / t ^ 4) = π / 6 := by
  let f := fun t : ℝ => (cos t - 1 + t ^ 2 / 2) / t ^ 4
  have hneg (t : ℝ) : f (-t) = f t := by
    simp only [f, Real.cos_neg, neg_sq, show (-t) ^ 4 = t ^ 4 by ring]
  have hp : IntegrableOn f (Ioi (-(0 : ℝ))) := by
    rw [neg_zero]
    exact integrable_half
  have hi : Integrable f volume := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := 0), integrableOn_union,
      integrableOn_Iic_iff_integrableOn_Iio]
    exact ⟨by simpa only [hneg] using hp.comp_neg_Iio, integrable_half⟩
  refine ⟨hi, ?_⟩
  have hn : (∫ t in Iic (0 : ℝ), f t) = ∫ t in Ioi (0 : ℝ), f t := by
    simpa only [hneg, neg_zero] using (integral_comp_neg_Ioi 0 f).symm
  change (∫ t, f t) = _
  rw [← integral_add_compl (s := Ioi 0) measurableSet_Ioi hi, compl_Ioi, hn]
  rw [integral_half]
  ring

private theorem rescale {r : ℝ} (hr : 0 < r) (t : ℝ) :
    (cos (r * t) - 1 + (r * t) ^ 2 / 2) / t ^ 4 =
      r ^ 4 * ((cos (r * t) - 1 + (r * t) ^ 2 / 2) / (r * t) ^ 4) := by
  rw [mul_pow r t 4, mul_comm (r ^ 4) (t ^ 4), div_mul_eq_div_div,
    mul_div_cancel₀ _ (pow_ne_zero 4 hr.ne')]

theorem integrable_cosine {r : ℝ} (hr : 0 < r) :
    Integrable (fun t : ℝ => (cos (r * t) - 1 + (r * t) ^ 2 / 2) / t ^ 4) volume := by
  simp_rw [rescale hr]
  exact (cosine_unit.1.comp_mul_left' hr.ne').const_mul _

/-- The full line contributes a cubic frequency factor and coefficient π/6. -/
theorem integral_cosine {r : ℝ} (hr : 0 < r) :
    (∫ t : ℝ, (cos (r * t) - 1 + (r * t) ^ 2 / 2) / t ^ 4) = π * r ^ 3 / 6 := by
  simp_rw [rescale hr]
  rw [integral_const_mul, Measure.integral_comp_mul_left
    (fun t : ℝ => (cos t - 1 + t ^ 2 / 2) / t ^ 4) r, cosine_unit.2,
    abs_of_pos (inv_pos.mpr hr), smul_eq_mul]
  field_simp

end StressTensor.IsingIII.Covariance.Scalar
end
