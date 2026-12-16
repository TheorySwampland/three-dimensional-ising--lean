module

public import UniqueCFT.Field.Harmonic
public import UniqueCFT.Field.Coulomb

/-! Exclusion of the Coulomb two-point function for any critical subsequential limit. -/

@[expose] public section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

/-- A critical scaling limit cannot have a two-point kernel proportional to
the Newtonian potential, even without assuming scale covariance. -/
theorem FourthMomentBound.not_coulomb {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}
    (hm : FourthMomentBound μ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hK : RepresentsSeparatedMoments μ K) (A : ℝ) :
    ¬ ∀ u v : Point 2, u ≠ v → K 2 ![u, v] = A / radius (u - v) := by
  intro h₂
  exact not_coulomb_of_harmonic (ν := ν) hμ hK hm h₂
    (fun _ hx => laplacian3_fourthDeficit_eq_zero (ν := ν) hμ hK h₂ hx)

end UniqueCFT
