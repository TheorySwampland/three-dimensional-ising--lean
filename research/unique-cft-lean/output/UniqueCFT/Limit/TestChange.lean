module

public import UniqueCFT.Limit.Unit
import UniqueCFT.Analysis.Multiplicative
import IsingI.Moments
import IsingI.Critical
import NonGaussianQFT.ProbeRescaling

/-! Changing the variance probe after passing to all positive spacings.
The limiting scalar is read from the old law. The lattice exponents are
independent of the probe even when the amplitude is slowly varying. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}

/-- Undo arbitrary lattice units at a nonzero weak full limit. The new
probe has unit variance after division by its continuum standard deviation. -/
theorem full_scaling_limit_of_weak {z : ℝ → NormalizationFactor}
    (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ) (q : NormalizationTest) :
    IsFullScalingLimit ν q
      (μ.map (fun ω => (Real.sqrt (∫ φ : TemperedField, (φ q.test) ^ 2 ∂μ.toMeasure))⁻¹ • ω)) := by
  obtain ⟨hp, ht⟩ := full_weak_limit_scale h hn q
  apply tendsto_of_vanishing_mesh
  intro a ha
  have hw := weak_limit_along_mesh h ha
  have hm : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  refine (ConstructiveQFT.Model.Ising3D.ScalingLimit.tendsto_fieldLaw_smul
    hw.2 ((ht.comp hm).inv₀ hp.ne')).congr' ?_
  filter_upwards [hw.1] with j hj
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rescaledFieldLaw, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_const_smul _).measurable (hj.measurable_smul _)]
  simp only [Function.comp_apply, Function.comp_def,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ (z (a j)).property.ne', mul_one]
  rfl

/-- The full limit exists in any variance unit whenever it exists in
some positive deterministic units with nonzero limiting law. -/
theorem exists_full_scaling_limit_of_weak {z : ℝ → NormalizationFactor}
    (h : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ) (q : NormalizationTest) :
    ∃ c : ℝ, 0 < c ∧ IsFullScalingLimit ν q (μ.map (fun ω => c • ω)) :=
  ⟨_, inv_pos.mpr (full_weak_limit_scale h hn q).1, full_scaling_limit_of_weak h hn q⟩

/-- Along the full mesh, the quotient of the lattice standard deviations
has a strictly positive limit given by the new probe in the old units. -/
theorem full_normalization_ratio (hl : IsFullScalingLimit ν p μ) (q : NormalizationTest) :
    0 < Real.sqrt (∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure) ∧
    Tendsto (fun a => normalization ν q a / normalization ν p a) (𝓝[>] 0)
      (𝓝 (Real.sqrt (∫ ω : TemperedField, (ω q.test) ^ 2 ∂μ.toMeasure))) := by
  obtain ⟨a, _, hp, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have ha : IsVanishingMesh a := ⟨hp, hz⟩
  exact ⟨Real.sqrt_pos.mpr (IsingI.variance_pos (ν := ν)
    (hl.isSubsequentialScalingLimit ha) q),
    tendsto_of_vanishing_mesh fun b hb =>
      IsingI.tendsto_normalization_ratio (ν := ν) (hl.isSubsequentialScalingLimit hb) q⟩

/-- A full scaling limit persists for every probe. Only a constant scalar
in the limiting law changes. -/
theorem full_change_test (hl : IsFullScalingLimit ν p μ) (q : NormalizationTest) :
    IsFullScalingLimit ν q
      (μ.map (fun ω => (Real.sqrt (∫ φ : TemperedField, (φ q.test) ^ 2 ∂μ.toMeasure))⁻¹ • ω)) := by
  apply tendsto_of_vanishing_mesh
  intro a ha
  have ht := hl.isSubsequentialScalingLimit ha
  have hp : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsProbeTangent ν
      (IsingI.asProbe p) a μ := ht
  exact (hp.changeProbe_of_pos (ν := ν) (IsingI.mixed_moments_converge ν p a μ ht).1
    (IsingI.asProbe q) (IsingI.variance_pos (ν := ν) ht q)).2

/-- Existence of a full variance-normalized limit is independent of
which admissible test is chosen before taking the limit. -/
theorem exists_full_limit_for_test (hl : IsFullScalingLimit ν p μ) (q : NormalizationTest) :
    ∃ η : FieldLaw, IsFullScalingLimit ν q η :=
  ⟨_, full_change_test hl q⟩

/-- The positive limit of the quotient of probe units cancels out of
every fixed dilation ratio. This transports a regular-variation exponent
without assuming a limiting amplitude. -/
theorem scaling_exponent_change_test (hl : IsFullScalingLimit ν p μ)
    {Δ : ℝ} (hΔ : HasScalingExponent ν p Δ) (q : NormalizationTest) :
    HasScalingExponent ν q Δ := by
  intro r hr
  obtain ⟨hpos, hratio⟩ := full_normalization_ratio (ν := ν) hl q
  have hmul := tendsto_pos_mul_zero hr
  have hlim := ((hratio.comp hmul).div hratio hpos.ne').mul (hΔ r hr)
  apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (r ^ Δ)) by simpa [hpos.ne'] using hlim)
  have hp := ((IsingI.critical_magnetization ν).2 p).2
  filter_upwards [hp, hmul.eventually hp] with a ha hra
  rw [div_div_div_comm, div_mul_cancel₀ _ (div_ne_zero hra.1.ne' ha.1.ne')]

/-- Whenever two probe exponents exist and one probe gives a full limit,
the two exponents are equal. -/
theorem scaling_exponent_unique_across_tests (hl : IsFullScalingLimit ν p μ)
    {q : NormalizationTest} {Δ δ : ℝ} (hΔ : HasScalingExponent ν p Δ)
    (hδ : HasScalingExponent ν q δ) : Δ = δ :=
  (scaling_exponent_change_test (ν := ν) hl hΔ q).unique hδ

end UniqueCFT
end
