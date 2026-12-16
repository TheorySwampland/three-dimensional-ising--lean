module

public import UniqueCFT.Model.PlaneLocality
public import UniqueCFT.Entropy.TypeI.Local
public import UniqueCFT.Lattice.Planar.Rejoin

/-! The record-space splitting and thickened duality estimates on the
physical completed plane. Only identifications on open sets enter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {mesh : ℕ → ℝ} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)

theorem completed_local_split : TypeI.LocalSplit (planeNet (completedGround hμ hR).net) := by
  let D := canonical (ν := ν) hμ
  intro U V ho hi
  rw [reconstructed_plane,physicalPlane_eq hμ hR D,Function.comp_apply,Function.comp_apply,
    D.openNet_eq ho,D.openNet_eq hi.isOpen]
  obtain ⟨hs⟩ := D.localSplit (ν := ν) hμ ho hi
  exact ⟨hs.move (Wick.orientedPlane hμ hR)⟩

theorem completed_thick_dual : TypeI.ThickDual (planeNet (completedGround hμ hR).net) := by
  let D := canonical (ν := ν) hμ
  rw [reconstructed_plane,physicalPlane_eq hμ hR D]
  intro A K U W V ho hk hu hw hv
  simp only [Function.comp_apply,D.openNet_eq (ho.sdiff isClosed_closure),D.openNet_eq hu.isOpen,
    D.openNet_eq hv.isOpen]
  simpa only [represent_join,represent_commutant] using
    represent_mono (Wick.orientedPlane hμ hR) (D.thickDual (ν := ν) hμ ho hk hu hw hv)

end UniqueCFT.GNS
end
