module

public import UniqueCFT.Model.Loop.Mixed
public import UniqueCFT.Model.Loop.Seam
import UniqueCFT.Lattice.Planar.Mixed.Support

/-! Joining two classical records and promoting one to a full
localized algebra. Both operations use the same representation of
the magnetic field as the reconstructed planar net. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open Coupling Narrow Set Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {U V W : Set ℂ}

include hμ in
theorem Entropy.Planar.diagonal_join (hu : IsOpen U) (hv : IsOpen V)
    (hc : CurveCover (frontier U)) (hd : CurveCover (frontier V)) :
    Planar.diagonal μ (U ∪ V) = join (Planar.diagonal μ U) (Planar.diagonal μ V) := by
  refine le_antisymm ?_ (PulseWord.Algebra.join_le.mpr
    ⟨diagonal_mono μ subset_union_left,diagonal_mono μ subset_union_right⟩)
  let S (i : Bool) := if i then U else V
  let M : FieldRecord := ⟨⨆ i, localGerm (S i),iSup_le fun i => localGerm_le _⟩
  have hloc : ∀ z ∈ interior (U ∪ V) \ (∅ : Set ℂ),
      ∃ d : ℝ, 0 < d ∧ localGerm (ball z d) ≤ M.val := by
    intro z hz
    rcases interior_subset hz.1 with he|he
    · obtain ⟨d,hd,hi⟩ := Metric.isOpen_iff.mp hu z he
      exact ⟨d,hd,(localGerm_mono hi).trans (le_iSup (fun i => localGerm (S i)) true)⟩
    · obtain ⟨d,hd,hi⟩ := Metric.isOpen_iff.mp hv z he
      exact ⟨d,hd,(localGerm_mono hi).trans (le_iSup (fun i => localGerm (S i)) false)⟩
  have ht : CurveCover (frontier (U ∪ V)) := (hc.union hd).mono
    ((frontier_union_subset _ _).trans (union_subset_union inter_subset_left inter_subset_right))
  rw [Planar.diagonal,algebra_le]
  refine readings_mem_of_generation (R := fun i => localGerm (S i))
    (localGerm_le_globalGerm _) (fun _ => localGerm_le_globalGerm _)
    ((locallyGenerated (ν := ν) hμ).events M ht CurveCover.empty hloc) ?_
  intro i _ hx
  cases i
  · exact le_join_right _ _ (reading_diagonal V hx)
  · exact le_join_left _ _ (reading_diagonal U hx)

namespace GNS

theorem diagonal_union (hu : IsOpen U) (hv : IsOpen V)
    (hc : CurveCover (frontier U)) (hd : CurveCover (frontier V)) :
    diagonal hμ hR (U ∪ V) = join (diagonal hμ hR U) (diagonal hμ hR V) := by
  unfold diagonal
  rw [Planar.diagonal_join hμ hu hv hc hd,represent_join]

theorem diagonal_le (ho : IsOpen W) (hc : CurveCover (frontier W)) :
    diagonal hμ hR W ≤ planeNet (completedGround hμ hR).net W := by
  let D := canonical (ν := ν) hμ
  rw [diagonal,reconstructed_plane hμ hR,physicalPlane_eq hμ hR D,Function.comp_apply,
    D.openNet_eq ho]
  exact represent_mono _ (D.diagonal_le (ν := ν) hμ ho hc interior_subset)

theorem plane_empty_le (A : VonNeumannAlgebra (space R)) :
    planeNet (completedGround hμ hR).net ∅ ≤ A :=
  completed_cover hμ hR 1 ∅ isOpen_empty Bornology.isBounded_empty 0 A
    (fun _ hx => False.elim hx.1)

theorem diagonal_empty_le (A : VonNeumannAlgebra (space R)) : diagonal hμ hR ∅ ≤ A :=
  (diagonal_le hμ hR isOpen_empty (by rw [frontier_empty]; exact CurveCover.empty)).trans
    (plane_empty_le hμ hR A)

theorem join_diagonal_empty (A : VonNeumannAlgebra (space R)) : join A (diagonal hμ hR ∅) = A :=
  le_antisymm (PulseWord.Algebra.join_le.mpr ⟨le_rfl,diagonal_empty_le hμ hR A⟩) (le_join_left _ _)

end GNS
end UniqueCFT
end
