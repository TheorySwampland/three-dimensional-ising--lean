module

public import UniqueCFT.Selection.PotentialFixed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! The log-radius square supplies a bounded physical-radius marginal.
The joint label density need not factor into one-dimensional functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Filter Set Real

variable {a b B : ℝ} {χ : ℝ × ℝ → ℝ}

/-- Pushforward of a compact log-interval by the exponential map. -/
theorem exp_interval (hab : a ≤ b) :
    Measure.map exp (volume.restrict (Ioc a b)) ≤
      ENNReal.ofReal (exp a)⁻¹ • volume.restrict (Ioc (exp a) (exp b)) := by
  apply Measure.le_iff.mpr
  intro s hs
  let f := s.indicator (1 : ℝ → ℝ)
  have hm : Measurable f := measurable_one.indicator hs
  have he := exp_le_exp.mpr hab
  have hi : IntervalIntegrable f volume (exp a) (exp b) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le he]
    exact (integrable_const (1 : ℝ)).indicator hs
  have hd : ∀ r ∈ Ioo (min a b) (max a b), HasDerivAt exp (exp r) r :=
    fun _ _ => hasDerivAt_exp _
  have hp := fun r (_ : r ∈ Ioo (min a b) (max a b)) => (exp_pos r).le
  have ht := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    continuous_exp.continuousOn hd hp).mpr hi
  have hj : IntervalIntegrable (f ∘ exp) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrable_const (1 : ℝ)).indicator (measurable_exp hs)
  have hu := intervalIntegral.integral_mono_on hab (hj.const_mul (exp a)) ht (by
    intro r hr
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr hr.1) (by
      simp [f, Set.indicator, apply_ite]))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    continuous_exp.continuousOn hd hp, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le he] at hu
  rw [smul_apply, smul_eq_mul, ← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (exp_pos a).le), le_inv_mul_iff₀ (exp_pos a)]
  change exp a * ((Measure.map exp (volume.restrict (Ioc a b))).real s) ≤
    (volume.restrict (Ioc (exp a) (exp b))).real s
  rw [← integral_indicator_one hs, ← integral_indicator_one hs,
    integral_map measurable_exp.aemeasurable hm.aestronglyMeasurable]
  exact hu

def marginal (a b B : ℝ) : ℝ := B * (b - a)⁻¹ * (exp a)⁻¹

theorem marginal_nonneg (h : LabelTest χ a b B) : 0 ≤ marginal a b B :=
  mul_nonneg (mul_nonneg h.nonneg (inv_nonneg.mpr (sub_nonneg.mpr h.width.le)))
    (inv_nonneg.mpr (exp_pos _).le)

theorem label_upper (h : LabelTest χ a b B) :
    labelLaw a b χ ≤ ENNReal.ofReal B • labelSquare a b := by
  rw [labelLaw, ← withDensity_const]
  apply withDensity_mono
  filter_upwards [h.bound] with z hz
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hz)

/-- After exponentiation, the second label is the physical radius r. -/
theorem radius_marginal (h : LabelTest χ a b B) :
    Measure.map (fun z => exp z.2) (labelLaw a b χ) ≤
      ENNReal.ofReal (marginal a b B) • volume.restrict (Ioc (exp a) (exp b)) := by
  have := uniformLabel.probability h.width
  apply (Measure.map_mono (label_upper h) (measurable_exp.comp measurable_snd)).trans
  rw [Measure.map_smul _ (measurable_exp.comp measurable_snd).aemeasurable, labelSquare,
    ← Measure.map_map measurable_exp measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    uniformLabel, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, Measure.map_smul _ measurable_exp.aemeasurable]
  apply Measure.le_iff.mpr
  intro s hs
  simp only [smul_apply, smul_eq_mul, marginal,
    ENNReal.ofReal_mul (inv_nonneg.mpr (sub_nonneg.mpr h.width.le)),
    ENNReal.ofReal_mul h.nonneg, ENNReal.ofReal_inv_of_pos (sub_pos.mpr h.width), mul_assoc]
  exact mul_le_mul_right (mul_le_mul_right (Measure.le_iff.mp (exp_interval h.width.le) s hs) _) _

end UniqueCFT.Selection.Loop
end
