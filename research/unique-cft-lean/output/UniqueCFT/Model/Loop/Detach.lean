module

public import UniqueCFT.Model.Loop.Cost
public import UniqueCFT.Lattice.Curve.Addition

/-! Taking an observed piece out of a recovered full wing. The
record is inserted as a separate step in the chain. Both remaining
increments have lower bounds, so the middle cost is recovered. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real Set

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {P B U V T : Set ℂ}
    (h : FixedArmLimit hμ hR α t)

include h

theorem detach (hw : Addition P B U V T) (hb : GNS.exactRecorded hμ hR B P)
    (hm : GNS.exactRecorded hμ hR B (P ∪ T))
    (he : GNS.exactRecorded hμ hR (B ∪ U) (P ∪ T))
    (ht : GNS.pinTransfer hμ hR t P B (U ∪ T) V) :
    GNS.pinTransfer hμ hR t (P ∪ T) B U V := by
  have hl := GNS.completed_local hμ hR
  change GNS.incrementTransfer hμ hR t P B P (B ∪ (U ∪ T)) V at ht
  rw [← union_assoc] at ht
  exact Curve.IncrementTransfers.middle ht (h.mark_lower hw.mark hb)
    (h.extend_lower hw.recorded hm) (h.promote_lower hw.after he) (GNS.vacuum_information R)
    (hl.matrix _ hw.current.right.isOpen hw.current.right.bounded)
    (GNS.mixed_le_mixed hμ hR Subset.rfl subset_union_left)
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl)
    (GNS.mixed_promote hμ hR hw.current.prior hw.after.base.isOpen hw.extra)
    (GNS.mixed_apart_probe hμ hR hw.current.prior hw.after.right_free hw.after.prior_right)

theorem mark_transfer (hw : RecordedWindows P B T V)
    (hs : Disjoint (closure (B ∪ V)) (closure T))
    (he : GNS.exactRecorded hμ hR B P) (he' : GNS.exactRecorded hμ hR (B ∪ V) P) :
    GNS.incrementTransfer hμ hR t P B (P ∪ T) B V := by
  let M := planeNet (completedGround hμ hR).net
  let D := GNS.diagonal hμ hR
  have m := GNS.completed_local hμ hR
  have v := GNS.vacuum_information R
  have hl := hw.base.union hw.right
  have h₁ := h.classical_transfer (hw.prior.windows hw.base hw.left
    hw.prior_base hw.prior_left hw.base_left) hw.prior.curve hw.base.curve hw.left.curve
    (hs.mono_left (closure_mono subset_union_left)) he
  have h₂ := h.classical_transfer (hw.prior.windows hl hw.left
    (disjoint_union_right.mpr ⟨hw.prior_base,hw.prior_right⟩) hw.prior_left
    (disjoint_union_left.mpr ⟨hw.base_left,hw.gap.symm⟩)) hw.prior.curve hl.curve hw.left.curve hs he'
  have hap := GNS.diagonal_le hμ hR hw.prior.isOpen hw.prior.curve
  have hat := GNS.diagonal_le hμ hR hw.left.isOpen hw.left.curve
  have hB : Apart (join (D P) (D T)) (M B) :=
    ((m.locality hw.prior_base).mono hap le_rfl).join_left
      ((m.locality hw.base_left.symm).mono hat le_rfl)
  have hV : Apart (join (D P) (D T)) (M V) :=
    ((m.locality hw.prior_right).mono hap le_rfl).join_left ((m.locality hw.gap).mono hat le_rfl)
  have heq : chargeAt (GNS.vacuum R) (D P) (join (D P) (D T)) (M (B ∪ V)) =
      chargeAt (GNS.vacuum R) (D P) (join (D P) (D T)) (M B) +
      comparison (GNS.vacuum R) M D P B (P ∪ T) B V := by
    unfold comparison M D
    rw [GNS.union_plane hμ hR hw.base.isOpen hw.right.isOpen,
      GNS.diagonal_union hμ hR hw.prior.isOpen hw.left.isOpen hw.prior.curve hw.left.curve,
      join_comm _ (GNS.diagonal hμ hR P),
      join_comm _ (join (GNS.diagonal hμ hR P) (GNS.diagonal hμ hR T))]
    exact v.recovery.split v.unit v.finite (adjoins _) (le_join_left _ _) hB hV
      (m.locality hw.base_right) (m.matrix _ hw.base.isOpen hw.base.bounded)
      (m.matrix _ hw.right.isOpen hw.right.bounded)
  refine (h₂.diff h₁ heq).congr (.of_forall fun n => ?_) rfl
  exact (increment_read _ (exp_pos (t n)) hw.prior.window hw.base.window hw.right.window
    hw.left.window).symm

theorem remove_guard (hw : Addition P B U V T)
    (hs : Disjoint (closure (B ∪ V)) (closure T))
    (hb : GNS.exactRecorded hμ hR B P) (hu : GNS.exactRecorded hμ hR (B ∪ U) P)
    (hv : GNS.exactRecorded hμ hR (B ∪ V) P)
    (ht : GNS.pinTransfer hμ hR t (P ∪ T) B U V) :
    GNS.pinTransfer hμ hR t P B U V := by
  have hl := GNS.completed_local hμ hR
  have v := GNS.vacuum_information R
  have hx := hl.matrix _ hw.current.right.isOpen hw.current.right.bounded
  have ha := GNS.mixed_apart_probe hμ hR hw.recorded.prior hw.recorded.right_free
    hw.recorded.prior_right
  have hg := h.mark_transfer hw.mark hs hb hv
  have hf := Curve.IncrementTransfers.compose hg ht v hx
    (GNS.mixed_le_mixed hμ hR Subset.rfl subset_union_left)
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl) ha
  exact hf.first (h.extend_lower hw.current hb) (h.mark_lower hw.after hu) v hx
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl)
    (GNS.mixed_le_mixed hμ hR Subset.rfl subset_union_left) ha

end UniqueCFT.FixedArmLimit
end
