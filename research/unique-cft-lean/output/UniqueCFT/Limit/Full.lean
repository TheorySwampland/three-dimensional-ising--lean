module

public import UniqueCFT.Limit.Unit
import IsingI.Critical
import IsingI.Moments
import NonGaussianQFT.ProbeTransfer

/-! Full convergence in any positive constant multiple of a variance unit.
A variance probe may vanish at coarse spacings, so the lattice multiplier
is extended there before the right limit is taken. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- In the range where the standard deviation is positive, use c divided
by the standard deviation. Elsewhere choose the constant c. -/
def varianceUnit (ν : CriticalState) (p : NormalizationTest) (c : NormalizationFactor)
    (a : ℝ) : NormalizationFactor :=
  if ha : 0 < normalization ν p a then
    ⟨(c : ℝ) / normalization ν p a, div_pos c.property ha⟩
  else c

/-- The arbitrary extension does not affect any sufficiently small spacing. -/
theorem varianceUnit_eventually (ν : CriticalState) (p : NormalizationTest)
    (c : NormalizationFactor) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), (varianceUnit ν p c a : ℝ) = (c : ℝ) / normalization ν p a := by
  filter_upwards [((IsingI.critical_magnetization ν).2 p).2] with a ha
  simp only [varianceUnit, dite_eq_left ha.1]

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

/-- The full variance limit is centered and normalized at the reference probe. -/
theorem variance_normalized_of_full (hl : IsFullScalingLimit ν p μ) :
    IsVarianceNormalized p μ := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : IsVanishingMesh a := ⟨hp, hz⟩
  exact (IsingI.mixed_moments_converge ν p a μ (hl.isSubsequentialScalingLimit ha)).2

/-- A change of units by a nonzero real scalar preserves nondegeneracy. -/
theorem nonzero_rescaled_law (hv : IsVarianceNormalized p μ) {c : ℝ} (hc : c ≠ 0) :
    IsNonzeroLaw (μ.map (fun ω => c • ω)) := by
  have he : (∫ ω : TemperedField, (ω p.test)^2 ∂(μ.map (fun ω => c • ω)).toMeasure) =
      c ^ 2 * (∫ ω : TemperedField, (ω p.test)^2 ∂μ.toMeasure) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.integral_pow_fieldLaw_smul μ c p.test 2
  intro hz
  simp [hz, hv.2.2] at he
  exact pow_ne_zero 2 hc he.symm

/-- A prescribed positive constant fixes the continuum unit. The resulting
convergence in law and in all mixed moments holds through all positive spacings. -/
theorem rescaled_field_limit (hl : IsFullScalingLimit ν p μ) {c : ℝ} (hc : 0 < c) :
    IsFieldLimit ν (𝓝[>] 0) id (varianceUnit ν p ⟨c, hc⟩)
      (μ.map (fun ω => c • ω)) ∧ IsNonzeroLaw (μ.map (fun ω => c • ω)) := by
  have hn := nonzero_rescaled_law (variance_normalized_of_full (ν := ν) hl) hc.ne'
  refine ⟨full_field_limit_of_weak ?_ hn, hn⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with a ha
    exact (IsingI.critical_magnetization ν).1 a ha
  · have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (normalizedFieldLaw ν p) μ hl (continuous_const_smul c)
    refine ht.congr' ?_
    filter_upwards [varianceUnit_eventually ν p ⟨c, hc⟩,
      ((IsingI.critical_magnetization ν).2 p).2] with a hz ha
    apply ProbabilityMeasure.toMeasure_injective
    simp only [rescaledFieldLaw, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
      id_eq, hz]
    rw [Measure.map_map (continuous_const_smul _).measurable ha.2.1]
    simp only [Function.comp_def, normalizedMagnetization, smul_smul, div_eq_mul_inv]

/-- The multiplier needed in the full-field statement can be chosen after
the continuum field unit has been fixed. -/
theorem exists_rescaled_field_limit (hl : IsFullScalingLimit ν p μ) {c : ℝ} (hc : 0 < c) :
    ∃ z : ℝ → NormalizationFactor,
      IsFieldLimit ν (𝓝[>] 0) id z (μ.map (fun ω => c • ω)) ∧
      IsNonzeroLaw (μ.map (fun ω => c • ω)) :=
  ⟨_, rescaled_field_limit (ν := ν) hl hc⟩

end UniqueCFT
end
