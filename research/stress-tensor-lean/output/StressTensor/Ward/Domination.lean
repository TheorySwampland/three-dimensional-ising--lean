module

public import StressTensor.Ward.Contact
import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel
import UniqueCFT.Lattice.TwoPoint.TestSum
import UniqueCFT.Field.PlaneRemovalTest
import NonzeroQFT.OSCorrelationPositivity
import NonzeroQFT.Magnetization
import IsingI.Comparison

/-! Uniform control of a moving magnetic test at arbitrary positive mesh.
The first Griffiths inequality on all ordered spin tuples allows a fixed
majorant without any bound on the multiplier z(a) itself. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (criticalBeta_nonneg continuous_rawMagnetization isMagnetizationAtMesh)
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor} {m : ℕ}
    {a : ℝ} {f g : Fin m → RealTest}

private theorem compare_normalized (ν : CriticalState) (p : NormalizationTest) (ha : 0 < a)
    (h : ∀ i x, |f i x| ≤ g i x) :
    |mixedMoment (normalizedFieldLaw ν p a) f| ≤ mixedMoment (normalizedFieldLaw ν p a) g := by
  refine le_of_tendsto_of_tendsto' (lattice_product_sum ν p ha f).2.abs
    (lattice_product_sum ν p ha g).2 fun s => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hspin : 0 ≤ ∫ σ, ∏ i, spinValue σ (x i) ∂ν.val.toMeasure :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.integral_prod_spinValue_nonneg
      ν.property criticalBeta_nonneg x
  have hn : 0 ≤ spinMomentDensity ν p a x :=
    div_nonneg hspin (pow_nonneg (Real.sqrt_nonneg _) _)
  rw [abs_mul, abs_of_nonneg hn, abs_mul, abs_of_nonneg (pow_nonneg ha.le _)]
  apply mul_le_mul_of_nonneg_right _ hn
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ha.le _)
  unfold productWeight
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => h i _

/-- Rescaling from the fixed selection probe is exact at each positive mesh. -/
private theorem rescaled_law (ν : CriticalState) (ha : 0 < a) (u : NormalizationFactor) :
    rescaledFieldLaw ν a u = (normalizedFieldLaw ν IsingI.selectionTest a).map
      (fun ω => ((u : ℝ) * normalization ν IsingI.selectionTest a) • ω) := by
  have hp := IsingI.selectionTest_normalization_pos ν ha
  have hm : Measurable (normalizedMagnetization ν IsingI.selectionTest a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rescaledFieldLaw, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable hm]
  simp only [Function.comp_def, normalizedMagnetization, smul_smul, mul_inv_cancel_right₀ hp.ne']

/-- Ordered moment domination, including coincident supports. -/
theorem compare_moment (ν : CriticalState) (ha : 0 < a) (u : NormalizationFactor)
    (h : ∀ i x, |f i x| ≤ g i x) :
    |mixedMoment (rescaledFieldLaw ν a u) f| ≤ mixedMoment (rescaledFieldLaw ν a u) g := by
  rw [rescaled_law ν ha, mixedMoment_rescale, mixedMoment_rescale, abs_mul,
    abs_of_nonneg (pow_nonneg (mul_pos u.property (IsingI.selectionTest_normalization_pos ν ha)).le _)]
  exact mul_le_mul_of_nonneg_left (compare_normalized ν _ ha h)
    (pow_nonneg (mul_pos u.property (IsingI.selectionTest_normalization_pos ν ha)).le _)

theorem rescaled_integrable (ν : CriticalState) (ha : 0 < a) (u : NormalizationFactor) :
    IntegrableFieldProducts (rescaledFieldLaw ν a u) := by
  intro n F
  have hφ : Continuous (fun σ => (u : ℝ) • rawMagnetization a σ) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization ha)
  have hF : Continuous (fun ω : TemperedField => ∏ i, ω (F i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (F i)
  rw [rescaledFieldLaw, ProbabilityMeasure.toMeasure_map]
  exact (integrable_map_measure hF.aestronglyMeasurable hφ.measurable.aemeasurable).mpr
    ((hF.comp hφ).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- Replacing one test by an error controlled by a shrinking scalar times
a fixed Schwartz window has vanishing cost. -/
theorem tendsto_update_zero (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (i : Fin m) {e : ℝ → RealTest} {δ : ℝ → ℝ}
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0)) (χ : RealTest)
    (he : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, |e a x| ≤ δ a * χ x) :
    Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a)) (Function.update f i (e a)))
      (𝓝[>] 0) (𝓝 0) := by
  choose F G hF hbound hG using fun j => PlaneRemoval.exists_majorant (f j) (hf j)
  have ht := hd.mul (hl.2 m (Function.update F i χ)).2.2
  rw [zero_mul] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin, he] with a ha he'
  rw [Real.norm_eq_abs, id_eq, ← moment_update_smul]
  apply compare_moment ν ha
  intro j x
  by_cases h : j = i
  · subst j
    rw [Function.update_self, Function.update_self, smul_apply, smul_eq_mul]
    exact he' x
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact hbound j x

theorem tendsto_moving_moment (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (i : Fin m) {F : ℝ → RealTest} {u : RealTest} {δ : ℝ → ℝ}
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0)) (χ : RealTest)
    (he : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, |F a x - u x| ≤ δ a * χ x) :
    Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a)) (Function.update f i (F a)))
      (𝓝[>] 0) (𝓝 (mixedMoment μ (Function.update f i u))) := by
  have ht := (hl.2 m (Function.update f i u)).2.2.add
    (tendsto_update_zero hl hf i (e := fun a => F a - u) hd χ he)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  simpa only [id_eq, one_mul, one_smul, add_sub_cancel] using
    (moment_update_add_smul (rescaled_integrable ν ha (z a)) f i u (F a - u) 1).symm

end StressTensor.Ward
end
