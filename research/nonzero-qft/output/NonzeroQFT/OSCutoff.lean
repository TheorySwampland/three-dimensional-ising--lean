module

public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.ContinuumField

/-! The joint lattice moment before taking the scaling limit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

/-- The product of normalized lattice measures of a single spin sample, averaged
over the spin law. A tuple of sites is ordered and may have repeated sites. -/
def cutoffJointMoment (ν : ProbabilityMeasure SpinConfiguration) (p : NormalizationProbe)
    (a : ℝ) (n : ℕ) (f : Test 2 n) : ℂ :=
  ∫ σ : SpinConfiguration, ∑' z : Fin n → Site,
    ((∏ i, (normalization ν p a)⁻¹ * (a ^ 3 * spinValue σ (z i)) : ℝ) : ℂ) *
      f (fun i => latticePoint a (z i)) ∂ν.toMeasure

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
