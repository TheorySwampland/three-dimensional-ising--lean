module

public import UniqueCFT.Model.Loop.GateWindow
public import UniqueCFT.Model.Loop.FarGeometry
public import UniqueCFT.Model.Loop.Far
public import UniqueCFT.Model.Loop.PinCongr

/-! Restore the left distant portion first, then the right one
against the already restored left wing. The original recorded sets
are retained in all three windows. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {g : Gate} {P : Set ℂ}

theorem Entropy.Sweep.Curve.Gate.Cuts.rest_windows (h : g.Cuts P) (hw : g.Bounded) :
    RecordedWindows g.marks g.joint (g.rest false) (g.rest true) :=
  h.rest_regions false hw.marks hw.joint (hw.rest false) (hw.rest true) Subset.rfl Subset.rfl

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R}

theorem restore_far_side (h : FixedArmLimit hμ hR α t)
    (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded) (i : Bool)
    (he : g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i)
    (ht : GNS.pinTransfer hμ hR t g.marks g.joint (g.near i) (g.farOther i)) :
    GNS.pinTransfer hμ hR t g.marks g.joint (g.rest i) (g.farOther i) := by
  have ha := hg.far_addition i hw.marks hw.joint (hw.near i) (hw.farOther i) (hw.far i)
  have hd := (hg.far_apart i).closure hs (hw.far i).isOpen
    (((hw.joint.union (hw.near i)).union (hw.farOther i)).isOpen)
  have hr := hg.rest_regions i hw.marks hw.joint (hw.rest i) (hw.farOther i)
    Subset.rfl (hg.other_rest i)
  exact GNS.pin_congr hμ hR ha.final hr (hg.far_split i (hw.keep i).curve) (.refl _)
    (h.attach_far ha hd he.outside he.inside he.full ht)

theorem restore_far (h : FixedArmLimit hμ hR α t)
    (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded)
    (he : ∀ i, g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) i)
    (ht : GNS.pinTransfer hμ hR t g.marks g.joint (g.near false) (g.near true)) :
    GNS.pinTransfer hμ hR t g.marks g.joint (g.rest false) (g.rest true) := by
  have h₁ := h.restore_far_side hg hs hw false (he false) ht
  have ha := hg.rest_regions false hw.marks hw.joint (hw.rest false) (hw.near true)
    Subset.rfl (hg.near_rest true)
  have h₂ := h.restore_far_side hg hs hw true (he true) (GNS.pin_swap hμ hR ha h₁)
  exact GNS.pin_swap hμ hR (hg.rest_windows hw).symm h₂

end FixedArmLimit
end UniqueCFT
end
