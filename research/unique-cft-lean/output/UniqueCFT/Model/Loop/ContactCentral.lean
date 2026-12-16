module

public import UniqueCFT.Model.Loop.ContactOpened
public import UniqueCFT.Model.Loop.ContactTight
public import UniqueCFT.Model.Loop.OuterPort
public import UniqueCFT.Model.Loop.JointRecord
public import UniqueCFT.Lattice.Loop.ContactRefinedBridge

/-!
At a first-round cut, all complete local windows and all prefixes of
the ordered list of windows have duality. The separated records at
the central quantum region use the same contractions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Bornology Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {a t : ℕ → ℝ} {R : WightmanFamily 2} {α : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}
    {L ρ : ℝ} (h : FixedArmLimit hμ hR α t)

include h

theorem tight_algebra (hL : L ∈ Icc (1/8:ℝ) 12) (hp : 0 < ρ) (hs : 200*ρ ≤ 1/32)
    (m : ℝ) (o : Bool) :
    OuterAlgebra (planeNet (completedGround hμ hR).net) (innerBase m L ρ o) := by
  let s := Reverse.provisional hL hp hs
  have hb : IsBounded (Tight.shape m L ρ o ∅) :=
    isBounded_iff_forall_norm_le.mpr ⟨20,fun _ hz => s.in_bound (Tight.shape_box hp hz)⟩
  have hn : (Tight.shape m L ρ o ∅).Nonempty :=
    ⟨_,Tight.base_shape hp (Tight.middle_base s m o)⟩
  have he := h.outer_algebra (Tight.shape_open m L ρ o ∅) hb hn (Tight.shape_inset s m o ∅)
  have ho := Tight.raw_open m L ρ o ∅
  have ht := Tight.shape_diff s m o ∅
  have hi : Tight.raw m L ρ o ∅ ⊆ Tight.shape m L ρ o ∅ := Tight.raw_shape hp
  simpa [Tight.raw] using
    he.of_fill ho hi ht (GNS.curve_fill hμ hR ho he.opened hi ht)

namespace Board

variable (b : Board)

theorem central_algebra (k : ℕ) :
    OuterAlgebra (planeNet (completedGround hμ hR).net) (b.tightRail.gate.inner.base k) := by
  rw [b.refined_base_eq,base]
  split
  · exact tight_algebra h ⟨b.lower,b.lower_le⟩ b.pos b.tiny _ _
  rw [outerBase,outerFrame,frame_disk]
  exact h.outer_algebra isOpen_ball isBounded_ball (nonempty_ball.mpr b.pos) (Inset.disk b.pos)

theorem central_regular (k : ℕ) :
    RegularUnions (planeNet (completedGround hμ hR).net) (b.tightRail.gate.inner.base k)
      (b.tightRail.gate.inner.piece false k) (b.tightRail.gate.inner.piece true k) := by
  rw [b.refined_base_eq,b.refined_piece_eq,b.refined_piece_eq]
  unfold base refined
  split
  · exact tight_regular_unions h ⟨b.lower,b.lower_le⟩ b.pos b.tiny _
  exact h.outer_regular b.pos _ _ _

theorem central_record (hr : b.tightRail.gate.Regions) :
    Gate.JointRecord (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      b.tightRail.gate.inner := by
  refine GNS.joint_record hμ hR b.tight_valid.cuts b.seam hr b.tight_valid.open_wing
    (fun k _ => b.inner_windows k) (fun k _ => b.central_algebra h k) ?_
  change 0 < b.count
  rw [count]
  split <;> decide

theorem group_dual (hr : b.tightRail.gate.Regions)
    (hm : MixedExact (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      (b.tightRail.gate.inner.joint ∪ b.tightRail.gate.inner.near false)
      (b.tightRail.gate.inner.mark false)) :
    Gate.GroupDual (planeNet (completedGround hμ hR).net) (GNS.diagonal hμ hR)
      b.tightRail.gate.inner := by
  obtain ⟨hc,hp⟩ := GNS.gate_exact (hμ := hμ) (hR := hR) b.tight_valid.cuts.inner
    (hr.boundary b.seam) (fun k _ => b.inner_windows k) (fun k _ => b.central_regular h k)
  have hh := b.central_record h hr
  exact ⟨hc,hp,hh.joint,hh.first,hm,hh.both⟩

end Board
end UniqueCFT.Entropy.Sweep.ArcLoop
end
