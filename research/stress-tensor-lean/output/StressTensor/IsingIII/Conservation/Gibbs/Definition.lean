module

public import QFTModel.Ising3D.StatisticalMechanics.LocalConservation.Definition

/-! # Gibbs specification on finite observations -/

@[expose] public section
noncomputable section
namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

open MeasureTheory

/-- Resample the spins inside the box with the exterior fixed. Every
filling has positive weight for every real inverse temperature. -/
def conditionalAverage (β : ℝ) (m : ℕ) (F : Reading) (σ : SpinConfiguration) : ℝ :=
  (∑ η : BoxConfig m, F (fill m σ η) * blockWeight β m (fill m σ η)) /
    ∑ η : BoxConfig m, blockWeight β m (fill m σ η)

/-- The finite-cylinder Dobrushin–Lanford–Ruelle equations. In particular
they allow a test depending on both the box and its exterior. -/
def IsGibbs (β : ℝ) (ν : ProbabilityMeasure SpinConfiguration) : Prop :=
  ∀ (m : ℕ) (S : Finset Site) (F : Reading), Reads S F →
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, conditionalAverage β m F σ ∂ν.toMeasure

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
