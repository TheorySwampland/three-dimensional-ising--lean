module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit

/-! Centering and probe normalization under mixed moment convergence. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- Eventual centering at each test passes to the mixed moment limit. -/
theorem ProbeMomentsConverge.centered {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (h : ProbeMomentsConverge ν p a μ)
    (hcenter : ∀ f : RealTest, ∀ᶠ j in atTop,
      (∫ ω, ω f ∂(probeFieldLaw ν p (a j)).toMeasure) = 0) :
    ∀ f : RealTest, (∫ ω, ω f ∂μ.toMeasure) = 0 := by
  intro f
  have hmean : Tendsto (fun j => ∫ ω, ω f ∂(probeFieldLaw ν p (a j)).toMeasure)
      atTop (𝓝 (∫ ω, ω f ∂μ.toMeasure)) := by
    simpa [mixedMoment, Fin.prod_const] using (h 1 (fun _ => f)).2.2
  exact tendsto_nhds_unique_of_eventuallyEq hmean tendsto_const_nhds (hcenter f)

/-- Eventual centering and a unit second moment at the probe pass to the mixed moment limit. -/
theorem ProbeMomentsConverge.isVarianceNormalized {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (h : ProbeMomentsConverge ν p a μ)
    (hnorm : ∀ᶠ j in atTop, IsVarianceNormalized p (probeFieldLaw ν p (a j))) :
    IsVarianceNormalized p μ := by
  have hcenter := h.centered fun f => hnorm.mono fun _ hj => (hj.1 f).2
  refine ⟨fun f => ⟨?_, hcenter f⟩, ?_, ?_⟩
  · simpa [Fin.prod_const] using (h 1 (fun _ => f)).1
  · simpa [Fin.prod_const] using (h 2 (fun _ => p.test)).1
  · have hsecond : Tendsto
        (fun j => ∫ ω, (ω p.test) ^ 2 ∂(probeFieldLaw ν p (a j)).toMeasure)
        atTop (𝓝 (∫ ω, (ω p.test) ^ 2 ∂μ.toMeasure)) := by
      simpa [mixedMoment, Fin.prod_const] using (h 2 (fun _ => p.test)).2.2
    exact tendsto_nhds_unique_of_eventuallyEq hsecond tendsto_const_nhds
      (hnorm.mono fun _ hj => hj.2.2)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
