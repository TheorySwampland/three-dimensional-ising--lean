module

public import UniqueCFT.Entropy.Inner.Far.RemoteLocal
import Mathlib.Tactic.Linarith

/-! If the outer wing is vertically remote then either tip works.
Otherwise the horizontal segment between the wings crosses one of the
two anchors. If the remote point is outside the column the separation
is at least N, regardless of which side is shorter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set

variable {g : Column} (h : g.Valid) {r : ℝ} {z w : ℂ}
include h

theorem upper_box (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.wing r true) :
    z ∈ g.box r := h.middle_box hr hz.1

theorem wing_y (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.wing r true) :
    |z.im| ≤ g.N := h.inner_level hr hz.2.1 (h.upper_box hr hz)

theorem tip_bound (hr : r ∈ Icc g.N (2*g.N)) (i j : Bool) : ‖g.tip r i j‖ ≤ 2*g.L := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hx : |g.anchor i| ≤ g.L :=
    abs_le.mpr ⟨(h.anchor_bounds i).1,(h.anchor_bounds i).2.trans h.order_end⟩
  simp only [tip,abs_neg]
  linarith only [hx,h.level_bound hr i j,h.scale,h.far_end,h.order_end]

theorem vertical_mem (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.wing r true)
    (hd : dist z w < 8*g.L) : w.im ∈ Ioo (-g.H) (g.H-r/3) := by
  obtain ⟨hh,hl⟩ := abs_le.mp (im_dist z w)
  obtain ⟨ha,hb⟩ := abs_le.mp (h.wing_y hr hz)
  rw [H]
  exact ⟨by linarith only [ha,hl,hd,h.scale,h.far_end,h.order_end],
    by linarith only [hb,hh,hd,hr.2,h.scale,h.far_end,h.order_end]⟩

theorem off_box (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.wing r true)
    (hw : w ∉ g.box r) : g.N ≤ dist z w := by
  by_contra! hd
  have hy := h.vertical_mem hr hz (hd.trans (by linarith only [h.scale,h.far_end,h.order_end]))
  have hx : -z.re ∈ Ioo (-g.L) g.L' := (show z ∈ g.middle from hz.1).1
  obtain ⟨ha,hb⟩ := abs_le.mp (re_dist z w)
  exact hw ⟨⟨by linarith only [hx.1,hd,ha,h.scale,h.far_end,h.order_end],
    by linarith only [hx.2,hd,hb,h.scale,h.far_end]⟩,hy⟩

theorem across_anchor (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.wing r true)
    (hw : w ∈ g.wing r false) (hd : dist z w < 8*g.L) :
    ∃ i, g.u i z ≤ dist z w ∧ g.u i w ≤ dist z w := by
  have hx : -z.re ∈ Ioo (-g.L) g.L' := (show z ∈ g.middle from hz.1).1
  obtain ⟨ha,hb⟩ := abs_le.mp (re_dist z w)
  rcases le_or_gt (-w.re) (-g.L) with hl|hl
  · refine ⟨false,?_⟩
    simp only [u,anchor,Bool.false_eq_true,↓reduceIte,abs_le]
    exact ⟨⟨by linarith only [hx.1,hl,ha],by linarith only [hl,ha]⟩,
      ⟨by linarith only [hx.1,ha],by linarith only [hx.1,hl,ha]⟩⟩
  rcases le_or_gt g.L' (-w.re) with hu|hu
  · refine ⟨true,?_⟩
    simp only [u,anchor,↓reduceIte,abs_le]
    exact ⟨⟨by linarith only [hu,hb],by linarith only [hx.2,hu,hb]⟩,
      ⟨by linarith only [hx.2,hu,hb],by linarith only [hx.2,hb]⟩⟩
  have hbox : w ∈ g.box r :=
    ⟨⟨by linarith only [hl,h.length_pos],by linarith only [hu,h.end_pos]⟩,h.vertical_mem hr hz hd⟩
  have hv := h.inner_level hr hw.2.1 hbox
  exact (show w ∉ g.middle from hw.1) ⟨⟨hl,hu⟩,by linarith only [hv,h.scale]⟩ |>.elim

theorem across_inside (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.wing r true \ g.keep r true) (hw : w ∈ g.wing r false) :
    ∃ i j, g.ρ ≤ 8*dist z w ∧ ‖z-g.tip r i j‖ ≤ 26*dist z w := by
  rcases le_or_gt (8*g.L) (dist z w) with hd|hd
  · refine ⟨false,false,by linarith only [hd,h.depth_le,h.far_end,h.order_end,h.scale],?_⟩
    refine (norm_sub_le _ _).trans ?_
    linarith only [hd,h.tip_bound hr false false,
      h.box_norm (h.scale.le.trans hr.1) (h.upper_box hr hz.1),h.length_pos]
  obtain ⟨i,hi,_⟩ := h.across_anchor hr hz.1 hw hd
  obtain ⟨j,h₁,h₂⟩ := h.far_box_anchor hr hφ hz (h.upper_box hr hz.1) i
  exact ⟨i,j,by linarith only [h₁,hi,(h.rad_bounds j).1,h.depth_pos],
    by linarith only [hi,h₂,g.u_nonneg i z]⟩

theorem across_outside (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.wing r true) (hw : w ∈ g.wing r false \ g.keep r false) :
    ∃ i j, g.ρ ≤ 8*dist z w ∧ ‖z-g.tip r i j‖ ≤ 26*dist z w := by
  rcases le_or_gt (8*g.L) (dist z w) with hd|hd
  · refine ⟨false,false,by linarith only [hd,h.depth_le,h.far_end,h.order_end,h.scale],?_⟩
    refine (norm_sub_le _ _).trans ?_
    linarith only [hd,h.tip_bound hr false false,
      h.box_norm (h.scale.le.trans hr.1) (h.upper_box hr hz),h.length_pos]
  obtain ⟨i,hz',hw'⟩ := h.across_anchor hr hz hw.1 hd
  by_cases hb : w ∈ g.box r
  · obtain ⟨j,h₁,h₂⟩ := h.far_box_anchor hr hφ hw hb i
    refine ⟨i,j,by linarith only [h₁,hw',(h.rad_bounds j).1,h.depth_pos],?_⟩
    rw [← dist_eq_norm]
    apply (dist_triangle _ w _).trans
    rw [dist_eq_norm w]
    linarith only [h₂,hw',g.u_nonneg i w]
  · have hx := h.off_box hr hz hb
    refine ⟨i,false,by linarith only [hx,h.depth_le,h.scale],?_⟩
    refine (g.tip_distance r i false z).trans ?_
    rw [v_abs]
    linarith only [hz',hx,abs_sub z.im (g.level r i false),
      h.wing_y hr hz,h.level_bound hr i false,h.scale]

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
