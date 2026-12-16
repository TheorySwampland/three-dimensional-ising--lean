module

public import UniqueCFT.Entropy.Pulse.Variation.Window
import Mathlib.Tactic.Linarith

/-! Reserves for a regular inner box and a thick surrounding
rectangular annulus. The choice of the two widths may be made after
the local coordinates are fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation.Window

open Geometry.Pulse Geometry.Pulse.Short Geometry.Wedge Set

variable {d w W : ℝ} {g f : Profile} {A A' B : Set Point} (h : Window d g f A A' B)

private theorem box_mono {w W : ℝ} (he : w ≤ W) : Short.box w ⊆ Short.box W :=
  fun _ hz => ⟨⟨(neg_le_neg he).trans_lt hz.1.1,hz.1.2.trans_le he⟩,hz.2.1,hz.2.2.trans_le he⟩

include h

theorem core_le (_hw : w ∈ Ioo d (2*d)) (hw' : W ∈ Ioo (64*d) (128*d)) :
    develop (Short.box W \ closure (Short.box w)) ⊆ A ∩ Short.outside w :=
  subset_inter ((develop_mono (sdiff_subset.trans (box_mono hw'.2.le))).trans h.inside)
    (develop_mono fun _ hz => hz.2)

theorem core_nonempty (hw : w ∈ Ioo d (2*d)) (hw' : W ∈ Ioo (64*d) (128*d)) :
    (develop (Short.box W \ closure (Short.box w))).Nonempty := by
  let z : ℂ := ⟨0,2*d⟩
  have hd := h.small.pos
  have hW : 2*d < W := by linarith only [hd,hw'.1]
  have hv : 0 < W := (mul_pos two_pos hd).trans hW
  refine ⟨plane z,?_⟩
  change z ∈ plane ⁻¹' develop (Short.box W \ closure (Short.box w))
  rw [plane_develop,box_closed (hd.trans hw.1)]
  exact ⟨⟨⟨neg_lt_zero.mpr hv,hv⟩,mul_pos two_pos hd,hW⟩, fun hz => hw.2.not_ge hz.2.2⟩

theorem box_nonempty (hw : w ∈ Ioo d (2*d)) :
    (develop (Short.box w)).Nonempty := by
  let z : ℂ := ⟨0,d⟩
  have hd := h.small.pos
  have hv := hd.trans hw.1
  refine ⟨plane z,?_⟩
  change z ∈ plane ⁻¹' develop (Short.box w)
  rw [plane_develop]
  exact ⟨⟨neg_lt_zero.mpr hv,hv⟩,hd,hw.1⟩

theorem shrink (hw : w ∈ Ioo d (2*d)) : AffineRemote w g ∧ Small w f := by
  have hd := h.small.pos
  have hv := hd.trans hw.1
  refine ⟨⟨hv,h.remote.slope,fun x hx => h.remote.flat x ?_,
    fun z hz hu => h.remote.project z ?_ ?_⟩,
    ⟨hv,h.small.continuous,h.small.nonneg,fun x => (h.small.height x).trans ?_,
      fun x hx => (h.small.support x hx).trans ?_⟩⟩
  · linarith only [hx,hw.2,hd]
  · linarith only [hz,hw.2,hd]
  · linarith only [hu,hw.2,hd]
  · linarith only [hw.1]
  · linarith only [hw.1]

theorem smaller (hw : w ∈ Ioo d (2*d)) : B ⊆ leftover w g := by
  have hs : w ≤ 64*d := by linarith only [hw.2,h.small.pos]
  exact h.fixed.trans (inter_subset_inter Subset.rfl
    (develop_mono (compl_subset_compl.mpr (closure_mono (box_mono hs)))))

end UniqueCFT.Entropy.Pulse.Variation.Window
end
