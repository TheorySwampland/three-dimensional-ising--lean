module

public import UniqueCFT.Field.HarmonicExclusion
public import UniqueCFT.Lattice.FourPoint

/-! Exclusion of the Coulomb two-point function for any critical subsequential limit. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- A critical scaling limit cannot have a two-point kernel proportional to
the Newtonian potential, even without assuming scale covariance. -/
theorem not_coulomb {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K) (A : ℝ) :
    ¬ ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v) :=
  (fourth_moment_bound_of_limit hμ).not_coulomb hμ hK A

end UniqueCFT
