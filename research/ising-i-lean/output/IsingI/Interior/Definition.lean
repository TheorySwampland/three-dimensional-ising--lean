module

public import IsingI.BoxHit.Definition

/-! Uniform comparison inside an intact cube of a finite lattice domain. -/

@[expose] public section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid

/-- At every scale covering the separation, the free correlation controls
the mean infinite-volume correlation at that scale. -/
def InteriorLower (ν : CriticalState) (L : ℕ) (c : ℝ) : Prop :=
  ∀ (T : Finset Site) (o : Site) (r : ℕ), 0 < r → translate o (box (L * r)) ⊆ T →
    ∀ z ∈ translate o (box (6 * r)), ∀ w ∈ translate o (box (6 * r)),
      ∀ s : ℕ, 0 < s → latticeRadius (w - z) ≤ 12 * s → c * BoxHit.density ν s ≤ G T z w

end IsingI
