module

public import UniqueCFT.Entropy.Inner.Far.RemoteAnchor
public import UniqueCFT.Entropy.Inner.Far.Barrier
import Mathlib.Tactic.Linarith

/-! A point in a disk or behind a retained transverse band is
separated from every remote point by one eighth of the disk radius.
The remote point is allowed to lie outside the physical column. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set

def adjacent (g : Column) (r : ℝ) (z : ℂ) : Prop :=
  ∃ i j, g.u i z ≤ 9*g.rad j/8 ∧ |g.v r i j z| ≤ 2*g.rad j

variable {g : Column} {i j a : Bool} {r : ℝ} {z w : ℂ}

namespace Valid

variable (h : g.Valid)
include h

theorem retained_adjacent (hz : z ∈ g.keep r a \ (g.band r a true ∪ g.band r a false)) :
    g.adjacent r z := by
  obtain ⟨i,j,hu,hv⟩ := retained_inner hz
  exact ⟨i,j,hu.le,by linarith only [hv,h.rad_pos j]⟩

theorem joint_adjacent (hz : z ∈ g.J r) : g.adjacent r z := by
  have hd (i j : Bool) (hi : z ∈ g.disk r i j) : g.adjacent r z := by
    obtain ⟨ha,hb,hc⟩ := disk_bounds h hi
    exact ⟨i,j,by linarith only [ha,h.rad_pos j],by rw [abs_of_pos hb]; exact hc.le⟩
  rcases hz with (hz|hz)|hz|hz <;> exact hd _ _ hz

theorem local_box (hr : r ∈ Icc g.N (2*g.N)) (hu : g.u i z ≤ g.N)
    (hv : |g.v r i j z| ≤ g.N/4) : z ∈ g.box r := by
  obtain ⟨ha,hb⟩ := h.anchor_bounds i
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  obtain ⟨hx,hy⟩ := abs_le.mp (h.near_level hr hv)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [ha,hl,h.far_end,h.order_end,h.scale]
  · linarith only [hb,hh,h.far_end,h.scale]
  · rw [H]
    linarith only [hx,h.far_end,h.order_end,h.scale]
  · rw [H]
    linarith only [hy,h.far_end,h.order_end,h.scale,hr.2]

theorem adjacent_box (hr : r ∈ Icc g.N (2*g.N)) (hz : g.adjacent r z) : z ∈ g.box r := by
  obtain ⟨i,j,hu,hv⟩ := hz
  have hs := (h.rad_bounds j).2
  exact h.local_box hr (hu.trans (by linarith only [hs,h.scale]))
    (hv.trans (by linarith only [hs,h.scale]))

theorem far_local (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.wing r a \ g.keep r a) (hu : g.u i w ≤ 9*g.rad j/8)
    (hv : |g.v r i j w| ≤ 2*g.rad j) : g.rad j ≤ 8*dist z w := by
  by_contra! hd
  have hs := (h.rad_bounds j).2
  have h₁ : g.u i z < 5*g.rad j/4 := by
    linarith only [hu,(abs_le.mp (g.u_dist i z w)).2,hd]
  have h₂ : |g.v r i j z| ≤ g.N/10 := by
    have hh := (abs_sub_abs_le_abs_sub _ _).trans (g.v_dist r i j z w)
    linarith only [hv,hh,hd,hs,h.scale]
  have hx : g.u i z ≤ g.N/10 := by linarith only [h₁,hs,h.scale]
  have hb := h.local_box hr (hx.trans (by linarith only [h.scale]))
    (h₂.trans (by linarith only [h.scale]))
  obtain ⟨k,hk,hk'⟩ := h.far_box_anchor hr hφ hz hb i
  have h₃ : |g.v r i k z| ≤ g.N/10 := by
    rw [v_abs]
    have ht := (Complex.abs_im_le_norm (z - g.tip r i k)).trans hk'
    rw [Complex.sub_im,tip] at ht
    linarith only [ht,h₁,hs,h.scale]
  obtain ⟨_,rfl⟩ := h.different_tip hr hx h₂ hx h₃
  exact h₁.not_ge hk

theorem far_adjacent (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.wing r a \ g.keep r a) (hw : g.adjacent r w) :
    ∃ i j, g.ρ ≤ 8*dist z w ∧ ‖z-g.tip r i j‖ ≤ 26*dist z w ∧
      ‖w-g.tip r i j‖ ≤ 26*dist z w := by
  obtain ⟨i,j,hu,hv⟩ := hw
  have hd := h.far_local hr hφ hz hu hv
  have ha := g.tip_distance r i j w
  have hb := dist_triangle z w (g.tip r i j)
  rw [dist_eq_norm z (g.tip r i j),dist_eq_norm w (g.tip r i j)] at hb
  exact ⟨i,j,(h.rad_bounds j).1.trans hd,by linarith only [ha,hb,hu,hv,hd],
    by linarith only [ha,hu,hv,hd,h.rad_pos j]⟩

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
