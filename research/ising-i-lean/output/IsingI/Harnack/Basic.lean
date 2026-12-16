module

public import NonGaussianQFT.Grid.Basic
public import NonzeroQFT.BalancedSusceptibility

/-! Interior comparison in an arbitrary finite induced lattice domain. -/

@[expose] public section
noncomputable section
namespace IsingI.Harnack

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

/-- Only the buffer around the observation box is required to be intact.
The two correlations are evaluated in exactly the same finite graph. -/
def Comparison (L : ℕ) (C : ℝ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (o : Site) (T : Finset Site),
    translate o (box (L * r)) ⊆ T → ∀ y : Site, L * r ≤ latticeRadius (y - o) →
    ∀ z ∈ translate o (box r), ∀ x ∈ translate o (box r),
      G T y z ≤ C * G T y x

end IsingI.Harnack
end
