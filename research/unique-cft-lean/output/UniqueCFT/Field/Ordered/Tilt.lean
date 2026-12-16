module

public import UniqueCFT.Field.Ordered.Cylinder

/-! Testing against a real L² density. Equal polynomial pairings of
the positive and negative tilts imply that the density integrates to
zero over every local event. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

theorem memLp_exp_abs (hμ : IsSubsequentialScalingLimit ν p a μ) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) :
    MemLp (fun ω : TemperedField => Real.exp |ω f|) 2 μ.toMeasure := by
  have hm := Real.continuous_exp.comp (continuous_abs.comp
    (continuous_eval_const f : Continuous (fun ω : TemperedField => ω f)))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hc : HasCompactSupport (⇑((2 : ℝ) • f)) :=
    hf.of_isClosed_subset (isClosed_tsupport _)
      (tsupport_smul_subset_right (fun _ => (2 : ℝ)) (⇑f))
  convert integrable_exp_abs_test hμ hc using 1
  funext ω
  rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul,
    Real.exp_add, sq]
  rfl

private def tilt (μ : FieldLaw) (w : TemperedField → ℝ) : Measure TemperedField :=
  μ.toMeasure.withDensity (fun ω => ENNReal.ofReal (w ω))

variable {w : TemperedField → ℝ}

private theorem finite_tilt (hw : MemLp w 2 μ.toMeasure) (hp : ∀ ω, 0 ≤ w ω) :
    IsFiniteMeasure (tilt μ w) := by
  constructor
  rw [tilt, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mp
    (hw.integrable (by norm_num)).hasFiniteIntegral

private theorem tilt_exp (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hw : MemLp w 2 μ.toMeasure) (hm : Measurable w) (hp : ∀ ω, 0 ≤ w ω)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Integrable (fun ω : TemperedField => Real.exp |ω f|) (tilt μ w) := by
  rw [tilt, integrable_withDensity_iff_integrable_smul' hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  exact hw.integrable_mul (memLp_exp_abs hμ hf)

private theorem integral_tilt (μ : FieldLaw) (hm : Measurable w) (hp : ∀ ω, 0 ≤ w ω)
    (f : TemperedField → ℝ) :
    (∫ ω, f ω ∂tilt μ w) = ∫ ω, w ω * f ω ∂μ.toMeasure := by
  rw [tilt, integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

private theorem mass_tilt (μ : FieldLaw) (hm : Measurable w) (hp : ∀ ω, 0 ≤ w ω)
    {s : Set TemperedField} (hs : MeasurableSet s) :
    (tilt μ w s).toReal = ∫ ω in s, w ω ∂μ.toMeasure := by
  rw [tilt, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable).symm

theorem integral_zero_of_power_pairings (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hw : MemLp w 2 μ.toMeasure) (hm : Measurable w) {V : Set (Point 2)}
    (h : ∀ (f : Cylinder.Test V) (n : ℕ), ∫ ω, w ω * ω f.val ^ n ∂μ.toMeasure = 0)
    {s : Set TemperedField} (hs : MeasurableSet[localField V] s) :
    ∫ ω in s, w ω ∂μ.toMeasure = 0 := by
  let u (ω : TemperedField) := max (w ω) 0
  let v (ω : TemperedField) := max (-w ω) 0
  have hu : Measurable u := hm.max measurable_const
  have hv : Measurable v := hm.neg.max measurable_const
  have hu' (ω) : 0 ≤ u ω := le_max_right _ _
  have hv' (ω) : 0 ≤ v ω := le_max_right _ _
  have hdiff (ω) : u ω - v ω = w ω := posPart_sub_negPart (w ω)
  let : IsFiniteMeasure (tilt μ u) := finite_tilt hw.pos_part hu'
  let : IsFiniteMeasure (tilt μ v) := finite_tilt hw.neg_part hv'
  have he : ∀ (f : Cylinder.Test V) (n : ℕ),
      (∫ ω, (ω f.val) ^ n ∂tilt μ u) = ∫ ω, (ω f.val) ^ n ∂tilt μ v := by
    intro f n
    have hp : MemLp (fun ω : TemperedField => ω f.val ^ n) 2 μ.toMeasure := by
      simpa only [Fin.prod_const] using field_product_memLp hμ (fun _ : Fin n => f.val)
    have hi : Integrable (fun ω => u ω * ω f.val ^ n) μ.toMeasure := hw.pos_part.integrable_mul hp
    have hj : Integrable (fun ω => v ω * ω f.val ^ n) μ.toMeasure := hw.neg_part.integrable_mul hp
    rw [integral_tilt μ hu hu', integral_tilt μ hv hv', ← sub_eq_zero, ← integral_sub hi hj]
    simpa only [← sub_mul, hdiff] using h f n
  have he' := congrArg ENNReal.toReal (local_eq_of_moments
    (fun f => tilt_exp hμ hw.pos_part hu hu' f.property.1)
    (fun f => tilt_exp hμ hw.neg_part hv hv' f.property.1) he _ hs)
  rw [mass_tilt μ hu hu' (localField_le V _ hs), mass_tilt μ hv hv' (localField_le V _ hs),
    ← sub_eq_zero, ← integral_sub (hw.pos_part.integrable (by norm_num)).integrableOn
      (hw.neg_part.integrable (by norm_num)).integrableOn] at he'
  change (∫ ω in s, u ω - v ω ∂μ.toMeasure) = 0 at he'
  simpa only [hdiff] using he'

end UniqueCFT.OrderedTest
end
