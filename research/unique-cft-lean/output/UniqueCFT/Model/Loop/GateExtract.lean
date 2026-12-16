module

public import UniqueCFT.Model.Loop.Extract
public import UniqueCFT.Model.Loop.GateSide

/-! Extracting both marked arms from their full local groups.
The unused parts of the groups are relinquished only after the mark
has been promoted. Their intermediate boundaries need no duality. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Set Real Narrow

variable {g : Gate} {P X Y Z : Set ℂ}

theorem Entropy.Sweep.Curve.OffSeam.disjoint_left (h : OffSeam X Y) (hx : IsOpen X)
    (hz : IsOpen Z) (hd : Disjoint Y Z) : Disjoint X Z := by
  have hi := subset_closure.trans (h.closure_le hx)
  have hj : closure Y ⊆ Zᶜ := closure_minimal (fun _ hy => Set.disjoint_left.mp hd hy)
    hz.isClosed_compl
  exact Set.disjoint_left.mpr fun _ h₁ h₂ => hj (hi h₁) h₂

namespace Entropy.Sweep.Curve.Gate

def side (g : Gate) (i : Bool) := g.ends i ∪ g.restore i

theorem Bounded.side (h : g.Bounded) (i : Bool) : Region (g.side i) :=
  (h.ends i).union (h.restore i)

namespace Cuts

variable (hg : g.Cuts P) (hw : g.Bounded) (hs : CurveCover g.seam)

include hg hs

theorem side_seam (i : Bool) : OffSeam (g.side i) (g.ends i) := by
  refine ⟨g.seam,hs,fun z hz => ⟨?_,fun h => .inl h⟩⟩
  exact fun h => h.elim id fun h' => (hg.pieces i h').resolve_right hz

include hw

theorem side_windows (hw' : Windows g.joint (g.ends false) (g.ends true)) :
    RecordedWindows ∅ g.joint (g.side false) (g.side true) := by
  have hl := hg.side_seam hs false
  have hr := hg.side_seam hs true
  have hu := hw.side false
  have hv := hw.side true
  exact ⟨.empty,hw.joint,hu,hv,empty_disjoint _,
    (hl.disjoint_left hu.isOpen hw.joint.isOpen hw'.base_left.symm).symm,
    (hr.disjoint_left hv.isOpen hw.joint.isOpen hw'.base_right.symm).symm,
    hl.disjoint_left hu.isOpen hv.isOpen
      (hr.disjoint_left hv.isOpen hw'.left hw'.gap.symm).symm⟩

end Cuts

theorem near_side (i : Bool) : g.near i ⊆ g.side i :=
  sdiff_subset.trans (subset_union_left.trans subset_union_right)

end Entropy.Sweep.Curve.Gate

namespace FixedArmLimit

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R}

theorem extract_marks (h : FixedArmLimit hμ hR α t)
    (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hw : g.Bounded)
    (he : g.GroupDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR))
    (hd : g.FarDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR) true)
    (hw' : Windows g.joint (g.ends false) (g.ends true))
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.ends false) (g.ends true)) :
    GNS.pinTransfer hμ hR t g.marks g.joint (g.near false) (g.near true) := by
  have h₀ : RecordedWindows ∅ g.joint (g.ends false) (g.ends true) :=
    ⟨.empty,hw.joint,hw.ends false,hw.ends true,empty_disjoint _,hw'.base_left,hw'.base_right,hw'.gap⟩
  have hf := hg.side_windows hw hs hw'
  have hp := GNS.pin_congr hμ hR h₀ hf (hg.side_seam hs false).symm (hg.side_seam hs true).symm
    ((GNS.pin_empty hμ hR h₀).mpr ht)
  have hm (i : Bool) : g.mark i ⊆ g.side i := (hg.mark_inside i).trans subset_union_right
  have hn (i : Bool) : g.near i ⊆ g.side i := Gate.near_side i
  have hl : Addition ∅ g.joint (g.near false) (g.side true) (g.mark false) :=
    ⟨⟨.empty,hw.joint,hw.near false,hw.side true,empty_disjoint _,
        hf.base_left.mono_right (hn false),hf.base_right,hf.gap.mono_left (hn false)⟩,hw.mark false,
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨disjoint_empty _,hf.base_left.symm.mono_left (hm false)⟩,hg.mark_near false⟩,
        hf.gap.mono_left (hm false)⟩⟩
  have h₁ := h.extract_near hl hf (hn false) (hm false)
    (GNS.exactRecorded_pure hμ hR he.joint)
    (by rw [empty_union]; exact he.first) (by rw [empty_union]; exact he.first_near) hp
  have h₂ := GNS.pin_swap hμ hR hl.recorded h₁
  have h₃ := hl.recorded.symm
  rw [empty_union] at h₂ h₃
  have hr := hg.second_side hw
  have h₄ := h.extract_near hr h₃ (hn true) (hm true) he.first he.both hd.inside h₂
  exact GNS.pin_swap hμ hR hr.recorded h₄

end FixedArmLimit
end UniqueCFT
end
