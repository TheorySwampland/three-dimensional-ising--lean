module

public import UniqueCFT.Lattice.Curve.MeasuredLift
public import UniqueCFT.Lattice.Planar.Mixed.Partition
public import UniqueCFT.Model.Loop.MixedOutside
public import UniqueCFT.Entropy.Curve.MixedExact
import UniqueCFT.Lattice.Planar.Mixed.Support

/-! Two ways to localize a buffered measurement in the reconstructed
net. A free probe enters an open containing region. A recorded probe
commutes with the same record and a separated exterior core. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Sweep Entropy.Pulse Spectrum PulseWord.Algebra
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Filter Real

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {A B L P V Y : Set ℂ}

theorem measured_patch_net (u : Planar.Patch) (ho : IsOpen Y) (hi : u.window ⊆ Y) :
    mixed hμ hR u.core u.window ≤ planeNet (completedGround hμ hR).net Y := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D u.open_core,reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,
    Function.comp_apply,D.openNet_eq ho]
  exact represent_mono _ (ContactTransfer.patch_net D hμ u ho hi)

theorem measured_patch_dual (u : Planar.Patch) (ho : IsOpen V)
    (hc : Disjoint u.core P) (hw : Disjoint u.window V) :
    mixed hμ hR u.core u.window ≤ (mixed hμ hR V P).commutant := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D u.open_core,mixed_eq hμ hR D ho,represent_commutant]
  exact represent_mono _ (ContactTransfer.patch_commutant D hμ u hc hw)

theorem measured_patch_collar (u : Planar.Patch) :
    mixed hμ hR u.core u.window ≤ mixed hμ hR u.core (u.window \ closure u.core) := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D u.open_core,mixed_eq hμ hR D u.open_core]
  apply represent_mono
  have he := D.diagonal_complement hμ (PlanePartition.patch u)
  rw [compl_compl] at he
  exact PulseWord.Algebra.join_le.mpr ⟨le_join_left _ _,
    (Planar.diagonal_mono μ subset_closure).trans he⟩

theorem measured_apart (ha : IsOpen A) (hb : IsOpen B)
    (hd : Disjoint (A ∪ L) (B ∪ P)) :
    Apart (mixed hμ hR A L) (mixed hμ hR B P) := by
  let D := canonical (ν := ν) hμ
  rw [mixed_eq hμ hR D ha,mixed_eq hμ hR D hb]
  apply represent_apart
  exact (((D.local_of_limit (ν := ν) hμ).locality
    (hd.mono subset_union_left subset_union_left)).join_right
    (D.diagonal_local (hd.mono subset_union_left subset_union_right))).join_left
    ((D.diagonal_local (hd.symm.mono subset_union_left subset_union_right)).symm.join_right
      (diagonal_apart _ _ _))

theorem measured_exact (hb : IsOpen B) (hp : IsOpen P)
    (cb : Narrow.CurveCover (frontier B)) (cp : Narrow.CurveCover (frontier P))
    (hd : Disjoint B P)
    (he : Curve.MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) B P) :
    mixed hμ hR B P = (mixed hμ hR (closure (B ∪ P))ᶜ P).commutant :=
  le_antisymm (mixed_local hμ hR (PlanePartition.standard hb hp cb cp hd)) he

end UniqueCFT.GNS
end
