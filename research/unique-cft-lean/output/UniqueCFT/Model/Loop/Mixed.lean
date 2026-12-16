module

public import UniqueCFT.Lattice.Planar.Mixed.Net
public import UniqueCFT.Model.PlaneLocality

/-! The classical part of a physical slice acts by bounded
multiplication in the same planar representation as the completed
magnetic net. No additional Hilbert space or law is chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U V W : Set ℂ}

def diagonal (W : Set ℂ) := represent (Wick.orientedPlane hμ hR) (Planar.diagonal μ W)

def mixed (U W : Set ℂ) :=
  join (planeNet (completedGround hμ hR).net U) (diagonal hμ hR W)

theorem mixed_eq (D : Records μ) (ho : IsOpen U) (W : Set ℂ) :
    mixed hμ hR U W = represent (Wick.orientedPlane hμ hR) (D.mixed U W) := by
  rw [mixed,diagonal,reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,
    Function.comp_apply,D.openNet_eq ho,Records.mixed,represent_join]

theorem mixed_local (h : PlanePartition U W V) :
    Apart (mixed hμ hR U W) (mixed hμ hR V W) := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D h.left,mixed_eq hμ hR D h.right]
  exact represent_apart _ (D.mixed_local (ν := ν) hμ h)

end UniqueCFT.GNS
end
