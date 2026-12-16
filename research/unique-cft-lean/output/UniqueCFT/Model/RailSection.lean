module

public import UniqueCFT.Model.Cut
public import UniqueCFT.Lattice.Planar.Horizontal
public import UniqueCFT.Lattice.Planar.Spacelike

/-! Matrix tests and horizontal seam removal on the completed net,
in the same orientation as the rails and their openings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy.Planar Entropy.Pulse Geometry.Wedge Geometry.Pulse Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

theorem completed_horizontal :
    HorizontalRemoval (completedGround hμ hR).net := by
  let D := canonical (ν := ν) hμ
  exact D.horizontal_removal (ν := ν) hμ (Wick.orientedPlane hμ hR)
    (represented_disk hμ hR D)

theorem completed_slice_tests {V : Set Geometry.Wedge.Point} (ho : IsOpen V)
    (σ : Slice) (hs : ∀ x ∈ V, ∀ y ∈ σ.graph, ¬spacelike x y → y ∈ V) :
    Nonempty (CompactTests (completedGround hμ hR).net V) := by
  let D := canonical (ν := ν) hμ
  exact D.compactTests_of_slice (ν := ν) (S := (completedKinematics hμ hR).system)
    hμ (Wick.orientedPlane hμ hR) (represented_disk hμ hR D) (completed_covariant hμ hR)
    (completedGround hμ hR).locality ho σ hs

end UniqueCFT.GNS
end
