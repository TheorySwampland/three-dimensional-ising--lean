module

public import UniqueCFT.Entropy.Inner.Far.Fees
public import UniqueCFT.Entropy.Inner.Far.Group
public import UniqueCFT.Entropy.Inner.Far.Remote
public import UniqueCFT.Entropy.Inner.Rectangle.Opening
public import UniqueCFT.Entropy.Inner.Rectangle.Pin.Result
import Mathlib.Tactic.Linarith

/-! The two slots are opened simultaneously. A single choice of
guards and bands controls both wings until the recorded regions
are restored and the four straight-arm experiments remain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Partition Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {S : Finset ι → Finset ι → ℝ}
    {p : ι → ℂ} {g : Column} {r e : ℝ}

namespace Valid
variable (h : g.Valid)
include h

theorem guarded (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hc : g.Fees r T S p e) :
    ConditionalCut T S (clip T p (g.wing r true)) (clip T p (g.wing r false))
      (clip T p (g.J r)) (clip T p (g.keep r true)) (clip T p (g.keep r false))
      (clip T p (g.guard r true)) (clip T p (g.guard r false))
      (fun i => clip T p (g.band r true i)) (fun i => clip T p (g.band r false i)) e := by
  refine ⟨sub _ _ _,sub _ _ _,sub _ _ _,disjoint _ _ (g.wing_disjoint r true),
    disjoint _ _ (g.wing_joint r true),disjoint _ _ (g.wing_joint r false),?_,?_,
    disjoint _ _ (h.guards_disjoint hr),mono _ _ (fun _ hz => hz.1),mono _ _ (fun _ hz => hz.1),
    fun i => mono _ _ (g.band_keep r _ i),fun i => mono _ _ (g.band_keep r _ i),?_,?_,?_,?_,?_,?_⟩
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (h.guard_exterior hr true)
  · rw [← clip_union,← clip_union,← clip_compl]
    exact mono _ _ (h.guard_exterior hr false)
  · rw [← clip_union]
    exact hc (h.guard_fee hr true)
  · rw [← clip_union]
    exact hc (h.guard_fee hr false)
  · intro i
    rw [← clip_union,← clip_compl]
    exact hc (h.band_fee r true i)
  · intro i
    rw [← clip_union,← clip_compl]
    exact hc (h.band_fee r false i)
  · simp only [← clip_union,← clip_sdiff]
    exact hc (h.far_inside hr hφ)
  · simp only [← clip_union,← clip_sdiff]
    have hb := hc (h.far_outside hr hφ)
    exact ⟨hb.disjoint.symm,fun Z hZ => (info_symm _ _ _ _).trans_le (hb.bound Z hZ)⟩

theorem opened (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hl : Law T S) (hc : g.Fees r T S p e) :
    cmi (S ∅) (clip T p (g.U r)) (clip T p (g.B r)) (clip T p (g.outside r)) ≤
      cmi (S ∅) (clip T p (g.wing r true)) (clip T p (g.J r))
        (clip T p (g.wing r false)) + e := by
  have hx := mono T p (h.cut_active hr hφ)
  have hy := mono T p (h.cut_exterior hr hφ)
  have hd := disjoint T p (g.wing_disjoint r true)
  have he := hc (h.hole_fee hr hφ)
  rw [clip_compl,clip_union] at he
  have hu : Disjoint (g.U r) (g.B r) := disjoint_left.mpr fun _ hz hw => hz.1.2 hw.1.2
  have hv : Disjoint (g.outside r) (g.B r) :=
    disjoint_left.mpr fun _ hz hw => hz (Or.inl (Or.inr hw))
  have ho := opening hl (sub _ _ _) (sub _ _ _) (sub _ _ _) (mono T p (h.hole_B hr hφ))
    (hd.mono hx hy) (disjoint T p hu) (disjoint T p hv) he
  refine ho.trans (add_le_add ?_ le_rfl)
  apply move_condition (hl.submodular ∅ (Finset.empty_subset _)) hx hy _ _ hd
  · rw [← clip_sdiff]
    exact mono _ _ (fun _ hz => ⟨h.joint_B hr hφ hz,fun he => he.2 hz⟩)
  · rw [← clip_sdiff,← clip_union,← clip_union]
    exact mono _ _ (h.cut_cover r)

theorem trimmed (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hl : Law T S) (hc : g.Fees r T S p e) :
    cmi (S ∅) (clip T p (g.U r)) (clip T p (g.B r)) (clip T p (g.outside r)) ≤
      cmi (S ∅) (clip T p (g.fan r true)) (clip T p (g.J r))
        (clip T p (g.fan r false)) + 13*e := by
  have hu := h.opened hr hφ hl hc
  have ht := hl.conditional_cut (h.guarded hr hφ hc)
  rw [← clip_union,← clip_union] at ht
  have ha := (hl.submodular ∅ (Finset.empty_subset _)).cmi_mono (B := clip T p (g.J r))
    (mono T p (h.keep_fan hr hφ true)) (mono T p (h.keep_fan hr hφ false))
    (disjoint T p (h.fan_disjoint hr))
  linarith only [hu,ht,ha]

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
