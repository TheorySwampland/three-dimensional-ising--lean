module

public import UniqueCFT.Lattice.Signed.Statement

/-! A small prefactor at one fixed aspect ratio for each tolerance.
Iteration over separating shells will turn this into a power gain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open MeasureTheory Entropy IsingI.BoxHit
open ConstructiveQFT.Model.Ising3D.ScalingLimit

def SignedPivotSmall (ν : CriticalState) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 2 ≤ b ∧
    ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
      (∀ x ∈ V, R ≤ latticeRadius (x-o)) →
    ∀ (u : Pattern U) (v : Pattern V),
      |oddBias ν u v * oddBias ν (plusPattern U) (plusPattern V) -
       oddBias ν u (plusPattern V) * oddBias ν (plusPattern U) v| ≤
        ε * (density ν R / density ν r)

def SignedDeterminantSmall (ν : CriticalState) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, 2 ≤ b ∧
    ∀ (o : Site) (r R : ℕ), 0 < r → b*r ≤ R →
    ∀ U V : Finset Site, (∀ x ∈ U, latticeRadius (x-o) ≤ r) →
      (∀ x ∈ V, R ≤ latticeRadius (x-o)) →
    ∀ F G H J : SpinConfiguration → ℝ,
      SpinLocal U F → SpinLocal U G → SpinLocal V H → SpinLocal V J →
      |spinCov ν F H * spinCov ν G J - spinCov ν F J * spinCov ν G H| ≤
        ε * (density ν R / density ν r) *
        (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, |G σ| ∂ν.val.toMeasure) *
        (∫ σ, |H σ| ∂ν.val.toMeasure) * (∫ σ, |J σ| ∂ν.val.toMeasure)

end UniqueCFT.Mixing
end
