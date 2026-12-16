module

public import UniqueCFT.Model.Loop.OpeningSplit
public import UniqueCFT.Model.Loop.DeepTransfer
import UniqueCFT.Lattice.Planar.SeamLimit

/-! Restoring a full unrecorded contact at the end of a gate.
After transferring the open condition, use a separated comparison
on the opposite side of the hole. The two orders of addition have
the same total charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse
open GNS.Spectrum Real Narrow Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V : Set ℂ} {g : Gate}

theorem restore_opening (h : FixedArmLimit hμ hR α t)
    (hg : g.Cuts ∅) (hh : g.Opens ∅ B U V) (hs : CurveCover g.seam)
    (hr : g.Regions) (ho : g.OpenSets)
    (he : Gate.OpeningDual (planeNet (completedGround hμ hR).net) g B U V)
    (hj : Exact (planeNet (completedGround hμ hR).net) g.joint)
    (hopp : Exact (planeNet (completedGround hμ hR).net) (g.joint ∪ g.wing true))
    (hw : GeneralWindows B U V)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.wing false) (g.wing true)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  have hx := he.opened_windows hg hh hs hr ho hw
  have hb := hh.hole_bound hr hw hx.base_bound
  have hd : Disjoint (g.openedBase B) g.hole :=
    disjoint_left.mpr fun _ hz h => hz.2 (subset_closure h)
  have dhv := hw.base_right.mono_left hh.hole
  refine h.shift_opening hw hx ho.hole hb hd dhv (hh.base_seam hr) he.opened.base
    he.full (h.split_opening hg hh hs hr ho he hj hopp hw ht) ?_
  have dxh := disjoint_union_left.mpr ⟨hd,hw.base_left.symm.mono_right hh.hole⟩
  have dxv := disjoint_union_left.mpr ⟨hx.base_right,hx.gap⟩
  have hf := cover_union (hw.base_curve.frontier_diff (hr.hole.mono frontier_closure_subset))
    hw.left_curve
  have hu := GNS.deep_exact he hh hr ho hw
  have ox := hx.base.union hx.left
  have hd' := h.deep_transfer ox ho.hole hx.right (hx.base_bound.union hx.left_bound)
    hx.right_bound hb dxh dxv dhv hf hr.hole hw.right_curve he.hole hu (hh.hole_gap hs ho)
  exact hd'.congr (.of_forall fun _ => rfl)
    (GNS.charge_deep hμ hR ox ho.hole hx.right hx.right_bound dxh dxv dhv
      hr.hole hw.right_curve hu)

end UniqueCFT.FixedArmLimit
end
