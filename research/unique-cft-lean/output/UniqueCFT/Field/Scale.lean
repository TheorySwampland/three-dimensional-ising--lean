module

public import QFTModel.Ising3D.QuantumFieldTheory.ScaleAndConformalCovariance.Definition

/-! A nonzero reflected two-point pairing detects a positive change of field
units and determines the dimension in a joint dilation law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {δ Δ : ℝ}

/-- One nonzero second moment suffices to detect positive changes of units. -/
theorem reflected_moment_ne_zero (hp : HasPositiveReflectedPairing μ) :
    ∃ f : Fin 2 → RealTest, mixedMoment μ f ≠ 0 := by
  obtain ⟨f, _, _, hf⟩ := hp
  refine ⟨![reflectTest f, f], ?_⟩
  simpa [mixedMoment, Fin.prod_univ_two] using hf.ne'

/-- Positive multipliers act freely on any law with a positive reflected pairing. -/
theorem rescale_injective (hp : HasPositiveReflectedPairing μ) :
    Function.Injective (fun b : NormalizationFactor => μ.map (fun ω => (b : ℝ) • ω)) := by
  obtain ⟨f, hf⟩ := reflected_moment_ne_zero hp
  intro b c h
  have he := congrArg (fun ν : FieldLaw => mixedMoment ν f) h
  change mixedMoment (μ.map (fun ω => (b : ℝ) • ω)) f =
    mixedMoment (μ.map (fun ω => (c : ℝ) • ω)) f at he
  rw [mixedMoment_rescale, mixedMoment_rescale] at he
  exact Subtype.ext ((sq_eq_sq₀ b.property.le c.property.le).mp (mul_right_cancel₀ hf he))

private theorem continuous_field_vector {n : ℕ} (f : Fin n → RealTest) :
    Continuous (fun ω : TemperedField => fun i => ω (f i)) :=
  continuous_pi fun i => continuous_eval_const (f i)

private theorem continuous_scaled_vector {n : ℕ} (f : Fin n → RealTest) (s : ℝ) :
    Continuous (fun ω : TemperedField => fun i => s * ω (f i)) :=
  continuous_pi fun i => continuous_const.mul (continuous_eval_const (f i))

/-- Dilation covariance commutes with a constant change of field units. -/
theorem scale_covariant_rescale (h : IsScaleCovariant μ Δ) (c : ℝ) :
    IsScaleCovariant (μ.map (fun ω => c • ω)) Δ := by
  intro r hr n f
  have hv := (continuous_field_vector fun i => dilateTest r hr (f i)).measurable
  have hu := (continuous_scaled_vector f (r ^ (Δ - 3))).measurable
  have hf : Measurable (fun ω : TemperedField => c • ω) := (continuous_const_smul _).measurable
  have hg : Measurable (fun x : Fin n → ℝ => c • x) := (continuous_const_smul _).measurable
  have he := congrArg (fun ρ : Measure (Fin n → ℝ) => ρ.map (fun x => c • x)) (h r hr n f)
  rw [Measure.map_map hg hv, Measure.map_map hg hu] at he
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_map hv hf, Measure.map_map hu hf]
  refine he.trans (congrArg (fun g => μ.toMeasure.map g) ?_)
  funext ω i
  simp only [Function.comp_apply, Pi.smul_apply, smul_apply, smul_eq_mul]
  exact mul_left_comm _ _ _

/-- The joint dilation law gives the exact scaling factor for every product test. -/
theorem mixedMoment_dilation (h : IsScaleCovariant μ Δ)
    {r : ℝ} (hr : 0 < r) {n : ℕ} (f : Fin n → RealTest) :
    mixedMoment μ (fun i => dilateTest r hr (f i)) =
      (r ^ (Δ - 3)) ^ n * mixedMoment μ f := by
  have hp : Continuous (fun x : Fin n → ℝ => ∏ i, x i) :=
    continuous_finsetProd _ fun i _ => continuous_apply i
  have he := congrArg (fun ρ : Measure (Fin n → ℝ) => ∫ x, ∏ i, x i ∂ρ) (h r hr n f)
  have hv := (continuous_field_vector fun i => dilateTest r hr (f i)).measurable
  have hu := (continuous_scaled_vector f (r ^ (Δ - 3))).measurable
  rw [integral_map hv.aemeasurable hp.measurable.aestronglyMeasurable,
    integral_map hu.aemeasurable hp.measurable.aestronglyMeasurable] at he
  simpa only [mixedMoment, Finset.prod_mul_distrib, Fin.prod_const, integral_const_mul] using he

/-- Comparing the same nonzero second moment at dilation two determines the dimension. -/
theorem scale_dimension_unique (hp : HasPositiveReflectedPairing μ)
    (hδ : IsScaleCovariant μ δ) (hΔ : IsScaleCovariant μ Δ) : δ = Δ := by
  obtain ⟨f, hf⟩ := reflected_moment_ne_zero hp
  have hr : (0 : ℝ) < 2 := by norm_num
  have he := (mixedMoment_dilation hδ hr f).symm.trans (mixedMoment_dilation hΔ hr f)
  have hpow := (sq_eq_sq₀ (Real.rpow_pos_of_pos hr _).le (Real.rpow_pos_of_pos hr _).le).mp
    (mul_right_cancel₀ hf he)
  exact sub_left_inj.mp ((Real.rpow_right_inj hr (by norm_num)).mp hpow)

end UniqueCFT
end
