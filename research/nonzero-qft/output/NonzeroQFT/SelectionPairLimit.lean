module

public import NonzeroQFT.FreeTupleMoment

/-! Two-point spin correlations in the free-boundary thermodynamic limit. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- The free-box two-point functions converge at any fixed sites, including coincident sites. -/
theorem IsFreeBoundaryState.tendsto_pair {β : ℝ} {ν : ProbabilityMeasure SpinConfiguration}
    (hν : IsFreeBoundaryState β ν) (x y : Site) :
    Tendsto (fun r => boxExpectation r β .free (fun σ => localSpin .free σ x * localSpin .free σ y))
      atTop (𝓝 (∫ σ, spinValue σ x * spinValue σ y ∂ν.toMeasure)) := by
  simpa [Fin.prod_univ_two] using hν.tendsto_boxTupleMoment ![x, y]

end ConstructiveQFT.Model.Ising3D.ScalingLimit
