module

public import ConstructiveQFT.Model.Ising3D.Definition
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit
import NonzeroQFT.Magnetization

/-! The critical state, field law and observables in the two Ising interfaces. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D Filter MeasureTheory
open scoped Topology

/-- The old Boolean plus boundary and the new plus boundary give the same
finite-volume magnetization in the defining infimum. -/
theorem criticalBeta_eq : criticalBeta = ScalingLimit.criticalBeta := rfl

/-- The indicator of a spin pattern is inside the expectation in the newer
definition. The old numerator sums the weights subject to that indicator. -/
theorem cylinder_eq (β : ℝ) (r : ℕ) (s : Finset Site) (p : ↥s → Bool) :
    boxCylinderProbability β r s p = ScalingLimit.boxCylinderProbability β r s p := by
  classical
  unfold boxCylinderProbability ScalingLimit.boxCylinderProbability ScalingLimit.boxExpectation
  simp only [ite_mul, one_mul, zero_mul]
  rfl

theorem freeBoundary_iff (β : ℝ) (ν : ProbabilityMeasure SpinConfiguration) :
    IsFreeBoundaryState β ν ↔ ScalingLimit.IsFreeBoundaryState β ν := by
  unfold IsFreeBoundaryState ScalingLimit.IsFreeBoundaryState
  simp_rw [cylinder_eq]

theorem criticalFreeBoundary (ν : ScalingLimit.CriticalState) :
    IsFreeBoundaryState criticalBeta ν.val :=
  (freeBoundary_iff _ _).mpr ν.property

/-- Both laws use the Borel sets of the strong Schwartz dual. -/
theorem fieldMeasurableSpace_eq :
    instMeasurableSpaceTemperedField = ScalingLimit.instMeasurableSpaceTemperedField := rfl

variable {ν : ProbabilityMeasure SpinConfiguration} {p : ScalingLimit.NormalizationProbe}
  {a : ℕ → ℝ} {μ : ScalingLimit.FieldLaw}

/-- Return from a field-law integral to the spin integral. The all-mesh
integrability comes from continuity on the compact space of spin configurations. -/
private theorem observable (ha : ∀ j, 0 < a j) {F : TemperedField → ℝ}
    (hc : Continuous F)
    (ht : Tendsto (fun j => ∫ ω, F ω ∂(ScalingLimit.probeFieldLaw ν p (a j)).toMeasure)
      atTop (𝓝 (∫ ω, F ω ∂μ.toMeasure))) :
    (∀ t : ℝ, 0 < t → Integrable (fun σ => F (ScalingLimit.normalizedMagnetization ν p t σ))
      ν.toMeasure) ∧
    Tendsto (fun t => ∫ σ, F (ScalingLimit.normalizedMagnetization ν p t σ) ∂ν.toMeasure)
      (Filter.map a atTop) (𝓝 (∫ ω, F ω ∂μ.toMeasure)) := by
  have hcont {t : ℝ} (hh : 0 < t) : Continuous (ScalingLimit.normalizedMagnetization ν p t) :=
    (continuous_const_smul _).comp (ScalingLimit.continuous_rawMagnetization hh)
  refine ⟨fun _ hh => (hc.comp (hcont hh)).integrable_of_hasCompactSupport
    (.of_compactSpace _), tendsto_map'_iff.mpr (ht.congr fun j => ?_)⟩
  rw [ScalingLimit.probeFieldLaw, ProbabilityMeasure.toMeasure_map,
    integral_map (hcont (ha j)).measurable.aemeasurable hc.measurable.aestronglyMeasurable]
  rfl

theorem inLaw (ht : ScalingLimit.IsProbeTangent ν p a μ) :
    ConvergesInLawAlong (Filter.map a atTop) ν (ScalingLimit.normalizedMagnetization ν p) μ := by
  intro F
  exact ⟨F.integrable μ.toMeasure, observable (ν := ν) (p := p) (μ := μ) ht.1.1
    F.continuous (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht.2 F)⟩

theorem inMixedMoments (ha : ∀ j, 0 < a j) (hm : ScalingLimit.ProbeMomentsConverge ν p a μ) :
    ConvergesInMixedMomentsAlong (Filter.map a atTop) ν
      (ScalingLimit.normalizedMagnetization ν p) μ := by
  intro n f
  exact ⟨(hm n f).1, observable (ν := ν) (p := p) (μ := μ) ha
    (continuous_finsetProd _ fun i _ => continuous_eval_const (f i)) (hm n f).2.2⟩

end AtlasTangent
end
