module

public import UniqueCFT.Model.Loop.OpeningCost
public import UniqueCFT.Model.Loop.OpeningShape
public import UniqueCFT.Model.Loop.Split
import UniqueCFT.Lattice.Planar.SeamLimit

/-! Restore the original sides after moving all spare pieces of the
open condition into the base, first from the left and then from the
right. All three resulting open regions agree off their seams with
the prescribed regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse
open GNS.Spectrum Real Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V X Y Z : Set ℂ} {g : Gate}

theorem GNS.transfer_off_seam (hw : Windows B U V) (hw' : Windows X Y Z)
    (hb : OffSeam B X) (hu : OffSeam U Y) (hv : OffSeam V Z)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) B U V) :
    Transfers (planeEntropy ν) (exp ∘ t) (vacuum R)
      (planeNet (completedGround hμ hR).net) X Y Z := by
  refine ht.converges.congr (.of_forall fun n => hb.conditional_eq hu hv _ (exp_pos (t n))) ?_
  rw [charge,charge,off_seam hμ hR hw.base hw'.base hb,off_seam hμ hR hw.left hw'.left hu,
    off_seam hμ hR hw.right hw'.right hv]

theorem GNS.deep_exact
    (he : Gate.OpeningDual (planeNet (completedGround hμ hR).net) g B U V)
    (hh : g.Opens ∅ B U V) (hr : g.Regions) (ho : g.OpenSets)
    (hw : GeneralWindows B U V) :
    ExactUnions (planeNet (completedGround hμ hR).net) (g.openedBase B ∪ U) g.hole V := by
  have hx : IsOpen (g.openedBase B) := hw.base.sdiff isClosed_closure
  have hs : OffSeam (g.openedBase B ∪ U ∪ g.hole) (B ∪ U) := by
    rw [union_right_comm]
    exact (hh.base_seam hr).union (.refl _)
  have hp := (hx.union hw.left).union ho.hole
  have hu := hw.base.union hw.left
  exact ⟨he.opened.left,off_seam_exact hμ hR hp hu hs he.full.left,he.opened.full,
    off_seam_exact hμ hR (hp.union hw.right) (hu.union hw.right)
      (hs.union (.refl _)) he.full.full⟩

theorem FixedArmLimit.split_opening (h : FixedArmLimit hμ hR α t)
    (hg : g.Cuts ∅) (hh : g.Opens ∅ B U V) (hs : CurveCover g.seam)
    (hr : g.Regions) (ho : g.OpenSets)
    (he : Gate.OpeningDual (planeNet (completedGround hμ hR).net) g B U V)
    (hj : Exact (planeNet (completedGround hμ hR).net) g.joint)
    (hopp : Exact (planeNet (completedGround hμ hR).net) (g.joint ∪ g.wing true))
    (hw : GeneralWindows B U V)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.wing false) (g.wing true)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (g.openedBase B) U V := by
  have hΩ := (GNS.vacuum_information R).unit
  have hm := GNS.completed_local hμ hR
  have h₀ := he.wing_windows hg hr ho
  have hx := he.opened_windows hg hh hs hr ho hw
  have hl : IsOpen (g.sideBase U false) := (ho.wing false).sdiff isClosed_closure
  have hu : IsOpen (g.sideBase V true) := (ho.wing true).sdiff isClosed_closure
  have cl := (hr.wing false).frontier_diff (hw.left_curve.mono frontier_closure_subset)
  have cu := (hr.wing true).frontier_diff (hw.right_curve.mono frontier_closure_subset)
  have hfull := GNS.off_seam_exact hμ hR ((h₀.base.union h₀.right).union hl)
    (hx.base.union hx.right) (he.right_parts_seam hh hs hr hw) he.opened.right
  have hf : charge (GNS.vacuum R) (planeNet (completedGround hμ hR).net)
      g.joint (g.wing true) (g.sideBase U false) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (ht.symm hΩ hm h₀).1
    exact PulseWord.Algebra.chargeAt_mono _ _ _ (hm.isotone sdiff_subset)
  have hfirst := GNS.exact_union_of_frontier hμ hR
    (h₀.symm.first hl sdiff_subset) isOpen_empty (empty_subset _) cl hopp hfull
    (by rwa [union_empty]) hf
  rw [union_empty] at hfirst
  have h₁ := (h.split_right h₀.symm (ht.symm hΩ hm h₀) hl sdiff_subset cl hj hfirst).2
  have hw₁ := h₀.symm.rest hl sdiff_subset
  have hw₂ := hw₁.symm.rest hu sdiff_subset
  have hb := he.parts_seam hh hs hr hw
  have hb' := GNS.off_seam_exact hμ hR hw₂.base hx.base hb he.opened.base
  have h₂ := (h.split_right hw₁.symm (h₁.symm hΩ hm hw₁) hu sdiff_subset cu hfirst hb').2
  exact GNS.transfer_off_seam hw₂ hx hb
    (Gate.remainder_seam hs hw.left hw.left_curve hh.inlet)
    (Gate.remainder_seam hs hw.right hw.right_curve hh.outlet) h₂

end UniqueCFT
end
