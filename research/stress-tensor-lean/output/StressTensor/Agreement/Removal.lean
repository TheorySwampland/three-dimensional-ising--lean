module

public import StressTensor.Agreement.Outer

/-! The two estimates needed to remove a microscopic exclusion. The
outer radius is fixed first. The mesh threshold for the second estimate
may depend on both the test family and the radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- Loss from deleting magnetic legs inside the lattice-centered cube. -/
def NearRemoval (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ a in 𝓝[>] (0 : ℝ),
        |smearedMoment ν z ℓ a H f - ∫ p, cutStep ν z ℓ H f ρ a p| ≤ ε

/-- The same kernel gives the signed exterior measurements. -/
def ExteriorLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (K : MixedKernel) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → ∀ ρ : ℝ, 0 < ρ →
      IntegrableOn (integrand K H f) (outside ρ) volume ∧
      Tendsto (fun a => ∫ p, cutStep ν z ℓ H f ρ a p) (𝓝[>] 0)
        (𝓝 (∫ p in outside ρ, integrand K H f p))

end StressTensor.Agreement
end
