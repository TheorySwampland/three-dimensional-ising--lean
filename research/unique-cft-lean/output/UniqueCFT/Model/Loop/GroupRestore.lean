module

public import UniqueCFT.Model.Loop.OpeningSplit
public import UniqueCFT.Model.Loop.Group

/-! Return the kept wings together with their guards. Each such union
is covered by the corresponding local groups away from a rectifiable
seam. The subcontact is extracted on the actual intersection first. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Sweep.Curve Entropy.Pulse
open Narrow Real Set GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hR : IsWightmanReconstruction μ R} {B U V X Y : Set ℂ} {g : Gate}

theorem Entropy.Sweep.Curve.OffSeam.frontier (h : OffSeam X U) (hx : IsOpen X)
    (hu : IsOpen U) (hc : CurveCover (frontier U)) : CurveCover (frontier X) := by
  rw [hx.frontier_eq,h.closure_eq hx hu]
  apply (hc.union h.symm.small).mono
  rw [hu.frontier_eq]
  intro z hz
  by_cases hh : z ∈ U
  · exact .inr ⟨hh,hz.2⟩
  exact .inl ⟨hz.1,hh⟩

theorem Entropy.Sweep.Curve.Gate.Cuts.restore_open_windows (hg : g.Cuts ∅)
    (hr : g.Regions) (ho : g.OpenSets) (hj : IsOpen g.joint)
    (hb : Bornology.IsBounded g.joint) :
    Windows g.joint (g.restore false) (g.restore true) := by
  have hjg (i) : Disjoint g.joint (g.guard i) :=
    disjoint_left.mpr fun _ x y => hg.exterior i y (.inr x)
  have hsep (i) : Disjoint g.joint (g.restore i) := disjoint_union_right.mpr
    ⟨(hg.central i).symm.mono_right (hg.keep_inside i),hjg i⟩
  refine ⟨hj,(ho.keep false).union (ho.guard false),(ho.keep true).union (ho.guard true),hb,
    (hr.keep false).2.union (hr.guard false).2,(hr.keep true).2.union (hr.guard true).2,
    hsep false,hsep true,disjoint_union_left.mpr ⟨?_,?_⟩⟩
  · exact disjoint_union_right.mpr ⟨hg.disjoint.mono (hg.keep_inside _) (hg.keep_inside _),
      disjoint_left.mpr fun _ x y => hg.exterior true y (.inl (.inl (hg.keep_inside false x)))⟩
  exact disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ x y =>
    hg.exterior false x (.inl (.inr (hg.keep_inside true y))),hg.guards⟩

namespace FixedArmLimit

variable (h : FixedArmLimit hμ hR α t)
include h

theorem trim_contact (hw : Windows B X Y) (hw' : Windows B U V)
    (ht : Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B X Y)
    (hu : CurveCover (U \ X)) (hv : CurveCover (V \ Y))
    (cu : CurveCover (frontier U)) (cv : CurveCover (frontier V))
    (hb : Exact (planeNet (completedGround hμ hR).net) B)
    (he : Exact (planeNet (completedGround hμ hR).net) (B ∪ U))
    (hf : Exact (planeNet (completedGround hμ hR).net) (B ∪ V)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) B U V := by
  have eu : OffSeam (U ∩ X) U := ⟨_,hu,fun _ hz =>
    ⟨fun hh => hh.1,fun hh => ⟨hh,by_contra fun hn => hz ⟨hh,hn⟩⟩⟩⟩
  have ev : OffSeam (V ∩ Y) V := ⟨_,hv,fun _ hz =>
    ⟨fun hh => hh.1,fun hh => ⟨hh,by_contra fun hn => hz ⟨hh,hn⟩⟩⟩⟩
  have ou := hw'.left.inter hw.left
  have ov := hw'.right.inter hw.right
  have h₁ := GNS.off_seam_exact hμ hR (hw.base.union ou) (hw.base.union hw'.left)
    ((OffSeam.refl B).union eu) he
  have h₂ := GNS.off_seam_exact hμ hR (hw.base.union ov) (hw.base.union hw'.right)
    ((OffSeam.refl B).union ev) hf
  have ht' := h.subcontact hw ht ou ov inter_subset_right inter_subset_right
    (eu.frontier ou hw'.left cu) (ev.frontier ov hw'.right cv) hb h₁ h₂
  exact GNS.transfer_off_seam (hw.restrict ou ov inter_subset_right inter_subset_right)
    hw' (.refl _) eu ev ht'

theorem restore_group {D : Set ℂ → VonNeumannAlgebra (GNS.space R)}
    (hg : g.Cuts ∅) (hs : CurveCover g.seam) (hr : g.Regions) (ho : g.OpenSets)
    (he : Gate.GroupDual (planeNet (completedGround hμ hR).net) D g)
    (hrestore : ∀ i, Exact (planeNet (completedGround hμ hR).net) (g.joint ∪ g.restore i))
    (hw : ∀ k < g.count, Windows (g.base k) (g.piece false k) (g.piece true k))
    (ht : ∀ k < g.count, Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) (g.base k) (g.piece false k) (g.piece true k)) :
    Transfers (planeEntropy ν) (exp ∘ t) (GNS.vacuum R)
      (planeNet (completedGround hμ hR).net) g.joint (g.restore false) (g.restore true) := by
  have w := hg.collected_windows hs hw le_rfl
  have h₁ := h.group_transfer hg hs hw ht (fun k hk _ => he.group k hk) he.earlier
  have hs' (i : Bool) : CurveCover (g.restore i \ g.ends i) :=
    hs.mono fun _ hz => (hg.pieces i hz.1).resolve_left hz.2
  have hc (i : Bool) : CurveCover (frontier (g.restore i)) :=
    cover_union (hr.keep i).1 (hr.guard i).1
  exact h.trim_contact w (hg.restore_open_windows hr ho w.base w.base_bound) h₁
    (hs' false) (hs' true) (hc false) (hc true) he.joint (hrestore false) (hrestore true)

end FixedArmLimit
end UniqueCFT
end
