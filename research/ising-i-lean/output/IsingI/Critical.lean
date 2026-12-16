module

public import QFTModel.Ising3D.StatisticalMechanics.Definition
import NonzeroQFT.GriffithsBox
import NonzeroQFT.Center
import NonzeroQFT.EuclideanCutoff
import AtlasTangent.Normalization

/-! The free critical spin law and the lattice magnetization. The diagonal
contribution of a single site gives positive variance once the lattice
meets the open set where the chosen normalization test is positive. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (criticalState_nonempty
  continuous_rawMagnetization isMagnetizationAtMesh translationSite
  norm_latticePoint_translationSite_sub_le probeFieldLaw_centered)

/-- Ferromagnetic volume monotonicity supplies the free-box limit, and
the probabilities of the finite spin cylinders determine it uniquely. -/
theorem exists_unique_critical_free_state :
    ∃! ν : ProbabilityMeasure SpinConfiguration, IsFreeBoundaryState criticalBeta ν := by
  obtain ⟨ν⟩ := criticalState_nonempty
  refine ⟨ν.val, ν.property, fun η hη => ?_⟩
  exact ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.unique
    (β := criticalBeta) (ν := η) hη ν.property

/-- One site near a point of strict positivity detects the field on
every sufficiently fine positive mesh. -/
private theorem normalization_pos_near_zero (ν : CriticalState) (p : NormalizationTest) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < normalization ν p a := by
  obtain ⟨v, hv⟩ : ∃ v, p.test v ≠ 0 := by
    by_contra! hz
    exact p.nonzero (SchwartzMap.ext hz)
  obtain ⟨r, hr, hpos⟩ := Metric.eventually_nhds_iff.mp
    ((p.test.continuous.tendsto v).eventually_const_lt ((p.nonnegative v).lt_of_ne hv.symm))
  filter_upwards [Ioo_mem_nhdsGT hr] with a ha
  have hpa : 0 < p.test (latticePoint a (translationSite a v)) := by
    apply hpos
    rw [dist_eq_norm]
    exact (norm_latticePoint_translationSite_sub_le ha.1 v).trans_lt ha.2
  exact Real.sqrt_pos.mpr ((pow_pos (mul_pos (pow_pos ha.1 3) hpa) 2).trans_le
    (AtlasTangent.singleSite_le_secondMoment ν ha.1 p.test p.nonnegative (translationSite a v)))

/-- The random magnetization exists at every positive spacing, and all
sufficiently fine meshes give centered fields of unit reference variance. -/
theorem critical_magnetization (ν : CriticalState) :
    (∀ a : ℝ, 0 < a → IsMagnetizationAtMesh a) ∧
    ∀ p : NormalizationTest,
      (∀ a : ℝ, 0 < a →
        Integrable (fun σ => (rawMagnetization a σ p.test) ^ 2) ν.val.toMeasure) ∧
      ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < normalization ν p a ∧
        Measurable (normalizedMagnetization ν p a) ∧
        IsVarianceNormalized p (normalizedFieldLaw ν p a) := by
  refine ⟨fun _ ha => isMagnetizationAtMesh ha, fun p => ?_⟩
  have hi (a : ℝ) (ha : 0 < a) :
      Integrable (fun σ => (rawMagnetization a σ p.test) ^ 2) ν.val.toMeasure := by
    have hc : Continuous (fun σ => rawMagnetization a σ p.test) :=
      (continuous_eval_const _).comp (continuous_rawMagnetization ha)
    exact (hc.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨hi, ?_⟩
  filter_upwards [self_mem_nhdsWithin, normalization_pos_near_zero ν p] with a ha hp
  have hmeas : Measurable (normalizedMagnetization ν p a) :=
    (continuous_const_smul _).measurable.comp (isMagnetizationAtMesh ha).2
  have heval : Continuous (fun ω : TemperedField => (ω p.test)^2) :=
    (continuous_eval_const _).pow 2
  refine ⟨hp, hmeas, probeFieldLaw_centered ν ⟨p.test, p.nonnegative, p.nonzero⟩ ha, ?_⟩
  rw [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  constructor
  · apply (integrable_map_measure heval.measurable.aestronglyMeasurable hmeas.aemeasurable).mpr
    simpa only [Function.comp_def, normalizedMagnetization, smul_apply, smul_eq_mul, mul_pow]
      using (hi a ha).const_mul ((normalization ν p a)⁻¹ ^ 2)
  · have hsq : normalization ν p a ^ 2 =
        ∫ σ, (rawMagnetization a σ p.test) ^ 2 ∂ν.val.toMeasure :=
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    rw [integral_map hmeas.aemeasurable heval.measurable.aestronglyMeasurable]
    simp only [normalizedMagnetization, smul_apply, smul_eq_mul, mul_pow, integral_const_mul]
    rw [← hsq, ← mul_pow, inv_mul_cancel₀ hp.ne', one_pow]

end IsingI
end
