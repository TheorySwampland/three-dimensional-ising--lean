module

public import StressTensor.Affine.Norm.Scalar.Basic

/-! Uniform score estimate for arbitrary bounded changes of amplitude.
There is no continuity or derivative hypothesis on the scalar field. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm.Scalar

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open UniqueCFT.Overlap UniqueCFT.Observation

def GlobalBound (ν : CriticalState) (dmax : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
    ∀ (o : Site) (D : Finset Site), (∀ i ∈ D, (latticeRadius (i-o) : ℝ) ≤ M*s) →
    ∀ b : Site → ℝ, (∀ i, b i ^ 2 ≤ dmax / varianceScale ν s) →
    ∀ (T : Finset ↥D) (L : ℝ), 0 ≤ L → ∀ γ : Site → ℝ,
      (∀ i ∈ D, |γ i| ≤ L) →
      L2Bound (Local.reportLaw (prior ν D) (fun ω => select T (signal D b ω) 0))
        (score ν D b 0 γ) (C*M^3*L)

end StressTensor.Affine.Norm.Scalar
end
