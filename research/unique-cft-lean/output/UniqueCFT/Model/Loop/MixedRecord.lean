module

public import UniqueCFT.Model.Loop.MixedBuffer
public import UniqueCFT.Model.Loop.MixedPatch
public import UniqueCFT.Lattice.Planar.Mixed.Partition
public import UniqueCFT.Entropy.Curve.MixedExact

/-! For a purely classical side the complementary mixed algebra is
already the full commutant. In particular any exterior quantum window
may be removed by taking the relative commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Planar Entropy.Pulse Entropy.PulseWord.Algebra Spectrum Set Narrow
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R) {P E : Set ℂ}

theorem mixed_empty (P : Set ℂ) : mixed hμ hR ∅ P = diagonal hμ hR P :=
  le_antisymm (PulseWord.Algebra.join_le.mpr ⟨plane_empty_le hμ hR _,le_rfl⟩)
    (le_join_right _ _)

theorem mixedExact_empty (ho : IsOpen P) (hc : CurveCover (frontier P)) :
    Sweep.Curve.MixedExact (planeNet (completedGround hμ hR).net) (diagonal hμ hR) ∅ P := by
  have h := PlanePartition.standard isOpen_empty ho
    (by rw [frontier_empty]; exact CurveCover.empty) hc (by simp)
  exact (mixed_separated hμ hR h (.inl Bornology.isBounded_empty)
    (by simp)).le

theorem diagonal_commutant (ho : IsOpen P) (hc : CurveCover (frontier P)) :
    (diagonal hμ hR P).commutant = mixed hμ hR (closure P)ᶜ P := by
  have h := PlanePartition.standard isOpen_empty ho
    (by rw [frontier_empty]; exact CurveCover.empty) hc (by simp)
  have he := mixed_separated hμ hR h (.inl Bornology.isBounded_empty)
    (by simp)
  rw [empty_union,mixed_empty hμ hR] at he
  rw [← he,VonNeumannAlgebra.commutant_commutant]

theorem diagonal_closed (ho : IsOpen P) (hc : CurveCover (frontier P))
    (he : IsOpen E) (ce : CurveCover (frontier E)) (hi : E ⊆ (closure P)ᶜ) :
    ClosedOver (diagonal hμ hR P) (planeNet (completedGround hμ hR).net E) := by
  let M := planeNet (completedGround hμ hR).net
  have h := completed_local hμ hR
  have ha : Apart (M ((closure P)ᶜ \ closure E)) (M E) :=
    h.locality (disjoint_left.mpr fun _ hz h => hz.2 (subset_closure h))
  have hp : Apart (diagonal hμ hR P) (M E) :=
    (h.locality (disjoint_left.mpr (fun _ hp he => hi he (subset_closure hp)) :
      Disjoint P E)).mono (diagonal_le hμ hR ho hc) le_rfl
  refine closedOver_of_rejoin hp (ha.join_left hp) ?_
  rw [diagonal_commutant hμ hR ho hc,mixed,split_curve hμ hR isClosed_closure.isOpen_compl he hi ce,
    join_assoc (planeNet (completedGround hμ hR).net E),
    join_comm (planeNet (completedGround hμ hR).net E)]

end UniqueCFT.GNS
end
