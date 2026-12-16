module

public import UniqueCFT.Model.Loop.Detach

/-! Restoring a distant part of one quantum wing. The two absolute
readings have the same classical prior. Their difference is taken only
after proving convergence and finiteness of both readings. -/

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

theorem far_transfer (hw : RecordedWindows P B T V)
    (hs : Disjoint (closure T) (closure (B ∪ V)))
    (ht : GNS.exactRecorded hμ hR T P) (hb : GNS.exactRecorded hμ hR B P)
    (he : GNS.exactRecorded hμ hR (B ∪ V) P) :
    GNS.pinTransfer hμ hR t P B T V := by
  have m := GNS.completed_local hμ hR
  have v := GNS.vacuum_information R
  have hl := hw.base.union hw.right
  have h₁ := (h.common_transfer (hw.prior.windows hw.left hw.base hw.prior_left hw.prior_base
    hw.base_left.symm) hw.prior.curve hw.left.curve hw.base.curve
    (hs.mono_right (closure_mono subset_union_left)) ht hb).quantum
  have h₂ := (h.common_transfer (hw.prior.windows hw.left hl hw.prior_left
    (disjoint_union_right.mpr ⟨hw.prior_base,hw.prior_right⟩)
    (disjoint_union_right.mpr ⟨hw.base_left.symm,hw.gap⟩))
    hw.prior.curve hw.left.curve hl.curve hs ht he).quantum
  rw [join_comm (GNS.diagonal hμ hR P)] at h₁ h₂
  have heq := v.charge_inclusion (le_join_right _ (GNS.diagonal hμ hR P))
    (GNS.mixed_le_mixed hμ hR (subset_union_left (s := B) (t := V)) Subset.rfl)
    (GNS.mixed_apart_probe hμ hR hw.prior hw.symm.right_free hw.prior_left)
    (m.matrix _ hw.left.isOpen hw.left.bounded)
  apply GNS.pin_swap hμ hR hw.symm
  rw [GNS.pin_limit hμ hR hw.symm]
  refine (h₂.diff h₁ heq).congr (.of_forall fun n => ?_) rfl
  exact (pinReading_far _ (exp_pos (t n)) hw.prior.window hw.base.window
    hw.left.window hw.right.window).symm.trans (pinReading_symm _ _ _ _ _ _)

theorem attach_far (hw : Addition P B U V T)
    (hs : Disjoint (closure T) (closure (B ∪ U ∪ V)))
    (ht : GNS.exactRecorded hμ hR T P) (hb : GNS.exactRecorded hμ hR (B ∪ U) P)
    (he : GNS.exactRecorded hμ hR (B ∪ U ∪ V) P)
    (hn : GNS.pinTransfer hμ hR t P B U V) :
    GNS.pinTransfer hμ hR t P B (U ∪ T) V := by
  have m := GNS.completed_local hμ hR
  have hf := h.far_transfer hw.after hs ht hb he
  change GNS.incrementTransfer hμ hR t P B P (B ∪ (U ∪ T)) V
  rw [← union_assoc]
  exact Curve.IncrementTransfers.compose hn hf (GNS.vacuum_information R)
    (m.matrix _ hw.current.right.isOpen hw.current.right.bounded)
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl)
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl)
    (GNS.mixed_apart_probe hμ hR hw.current.prior hw.after.right_free hw.after.prior_right)

end UniqueCFT.FixedArmLimit
end
