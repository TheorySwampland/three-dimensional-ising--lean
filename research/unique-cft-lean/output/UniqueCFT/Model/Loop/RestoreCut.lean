module

public import UniqueCFT.Model.Loop.GateCut
public import UniqueCFT.Model.Loop.Promote

/-! Return the complete quantum cut from its classical record.
Restoring the cut requires two distinct positive-distance estimates,
one at the current joint region and one at its unread exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse Entropy.PulseWord.Algebra GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Narrow

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {g : Gate} (h : FixedArmLimit hμ hR α t)

include h

theorem restore_cut_side (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded) (i : Bool)
    (he : g.CutDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i)
    (ht : GNS.pinTransfer hμ hR t (g.priorCut i ∪ g.cut i) g.joint
      (g.rest i) (g.cutOther i)) :
    GNS.pinTransfer hμ hR t (g.priorCut i) g.joint (g.wing i) (g.cutOther i) := by
  have m := GNS.completed_local hμ hR
  have v := GNS.vacuum_information R
  have hx := m.matrix _ (hw.cutOther i).isOpen (hw.cutOther i).bounded
  have hl := hg.cut_addition hw i
  have h₁ := h.mark_transfer hl.mark (hg.cut_opposite_gap hw hs i) he.base he.opposite
  have h₂ := h.promote_transfer hl.after (hg.cut_exterior_gap hw hs i)
    he.before he.after he.before_both he.after_both
  have h₃ := Curve.IncrementTransfers.compose h₁ ht v hx
    (GNS.mixed_le_mixed hμ hR Subset.rfl subset_union_left)
    (GNS.mixed_le_mixed hμ hR subset_union_left Subset.rfl)
    (GNS.mixed_apart_probe hμ hR hl.recorded.prior hl.recorded.right_free hl.recorded.prior_right)
  have h₄ := Curve.IncrementTransfers.compose h₃ h₂ v hx
    (GNS.mixed_le_mixed hμ hR subset_union_left subset_union_left)
    (GNS.mixed_promote hμ hR hl.current.prior hl.after.base.isOpen hl.extra)
    (GNS.mixed_apart_probe hμ hR hl.after.prior hl.after.right_free hl.after.prior_right)
  rw [union_assoc g.joint] at h₄
  exact GNS.pin_congr hμ hR hl.final (hg.cut_full hw i)
    (OffSeam.remove (hw.cut i) (hg.cut_wing i)) (.refl _) h₄

theorem restore_cuts (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded)
    (he : ∀ i, g.CutDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i)
    (ht : GNS.pinTransfer hμ hR t g.marks g.joint (g.rest false) (g.rest true)) :
    GNS.pinTransfer hμ hR t g.guards g.joint (g.wing false) (g.wing true) := by
  have hu := GNS.pin_swap hμ hR (hg.rest_windows hw) ht
  have hm : g.marks = g.priorCut true ∪ g.cut true := by
    change g.cut false ∪ g.guard false ∪ (g.cut true ∪ g.guard true) =
      g.guard false ∪ g.guard true ∪ g.cut false ∪ g.cut true
    ac_rfl
  rw [hm] at hu
  have h₁ := h.restore_cut_side hg hs hw true (he true) hu
  have h₂ := GNS.pin_swap hμ hR (hg.cut_full hw true) h₁
  exact h.restore_cut_side hg hs hw false (he false) h₂

end UniqueCFT.FixedArmLimit
end
