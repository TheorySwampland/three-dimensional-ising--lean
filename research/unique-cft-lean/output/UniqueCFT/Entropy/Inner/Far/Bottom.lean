module

public import UniqueCFT.Entropy.Inner.Far.Top
public import UniqueCFT.Entropy.Loop.Column.Drop
import Mathlib.Tactic.Linarith

/-! Geometry for the bottom contribution. The upper truncation
descends at the same speed as the lower graph. The fixed shift thus
keeps both later windows inside the original finite column. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Real Set Metric

variable {g : Column} {r s : ℝ} {z w : ℂ}

theorem box_anti (g : Column) : Antitone g.box := by
  intro a b hab z hz
  exact ⟨hz.1,hz.2.1,by linarith only [hab,hz.2.2]⟩

theorem V_anti (g : Column) : Antitone g.V := by
  intro a b hab z hz
  have ht : z.im ≤ -b/3 + g.φ (-z.re) := hz.2
  exact ⟨g.box_anti hab hz.1,show z.im ≤ -a/3 + g.φ (-z.re) by linarith only [hab,ht]⟩

namespace Valid

variable (h : g.Valid)
include h

theorem P_anti : Antitone g.P :=
  fun _ _ he => sdiff_subset_sdiff (g.box_anti he) (shifted_mono h.angle he le_rfl)

theorem box_norm (hr : 0 ≤ r) (hz : z ∈ g.box r) : ‖z‖ ≤ 13*g.L := by
  have hx : |z.re| ≤ 3*g.L := abs_le.mpr
    ⟨by linarith only [hz.1.2,h.order_end],by linarith only [hz.1.1]⟩
  have hy : |z.im| ≤ g.H := abs_le.mpr ⟨hz.2.1.le,by linarith only [hr,hz.2.2]⟩
  unfold H at hy
  linarith only [Complex.norm_le_abs_re_add_abs_im z,hx,hy]

theorem point_below (hr : 0 ≤ r) (hx : -z.re ≤ 3*g.L') (hy : z.im < -(g.N/100)) :
    z ∈ shifted g.β r 0 := by
  refine h.shifted_iff.mpr fun θ hθ => ?_
  have hc := mul_le_mul hx (h.tangent_le hθ) (h.tangent_nonneg hθ)
    (show 0 ≤ 3*g.L' by linarith only [h.end_pos])
  rw [add_zero]
  exact lt_of_lt_of_le (by linarith only [hy,hc,h.slope_span,h.scale])
    (h.rayLine_floor hr hθ (-z.re))

theorem P_floor (hr : 0 ≤ r) (hz : z ∈ g.P r) : -(g.N/100) ≤ z.im :=
  le_of_not_gt fun he => hz.2 (h.point_below hr hz.1.1.2.le he)

theorem V_ceiling (hr : g.N ≤ r) (hw : w ∈ g.V r) : w.im ≤ -(g.N/4) := by
  have hh : w.im ≤ -r/3 + g.φ (-w.re) := hw.2
  linarith only [hh,hr,(h.range (-w.re)).2,h.scale]

theorem P_V_sep (hr : g.N ≤ r) (hz : z ∈ g.P r) (hw : w ∈ g.V r) :
    g.N/1000 ≤ dist z w := by
  have hv : z.im - w.im ≤ dist z w := by
    rw [dist_eq_norm,← Complex.sub_im]
    exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  linarith only [hv,h.P_floor (h.scale.le.trans hr) hz,h.V_ceiling hr hw,h.scale]

theorem P_V_disjoint (hr : g.N ≤ r) : Disjoint (g.P r) (g.V r) := by
  apply disjoint_left.mpr
  intro z hz hw
  have he := h.P_V_sep hr hz hw
  rw [dist_self] at he
  linarith only [he,h.scale]

theorem contains (r : ℝ) : g.D r ∪ g.U r ⊆ g.P r := by
  have hh : shifted g.β r 0 ⊆ g.top r 0 :=
    fun _ hz => Or.inl (Or.inl hz)
  rintro z (hd|hu)
  · exact ⟨hd.1,fun hz => hd.2 (h.top_mono r h.depth_pos.le (hh hz))⟩
  exact ⟨hu.1.1.1,fun hz => hu.1.2 (hh hz)⟩

theorem later_box (hz : z ∈ g.box (r + 12*g.ρ)) :
    up (4*g.ρ) + z ∈ g.box r := by
  simp only [box, mem_ofPred_eq, up, Complex.add_re, Complex.add_im, zero_add]
  exact ⟨hz.1,by linarith only [hz.2.1,h.depth_pos],by linarith only [hz.2.2]⟩

theorem later_V (hz : z ∈ g.V (r + 12*g.ρ)) :
    up (4*g.ρ) + z ∈ g.V r := by
  refine ⟨h.later_box hz.1,?_⟩
  have ht : z.im ≤ -(r + 12*g.ρ)/3 + g.φ (-z.re) := hz.2
  simp only [bottom,mem_ofPred_eq,Complex.add_im,Complex.add_re,up,zero_add]
  linarith only [ht]

theorem later_D (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∈ g.P (r + 12*g.ρ)) :
    up (4*g.ρ) + z ∈ g.D r := by
  refine ⟨h.later_box hz.1,?_⟩
  intro hw
  have hv : z ∈ shifted g.β r 0 := by
    have hh := h.top_cover hr hw
    simp only [shifted,mem_ofPred_eq,add_sub_cancel_left] at hh
    simpa only [shifted,mem_ofPred_eq,show up 0 = 0 from rfl,sub_zero] using hh
  exact hz.2 (shifted_mono h.angle (le_add_of_nonneg_right
    (by linarith only [h.depth_pos] : 0 ≤ 12*g.ρ)) le_rfl hv)

theorem column_pair :
    Sweep.Column.Pair g.N (2*g.N) (12*g.ρ) (up (4*g.ρ)) g.U g.D g.P g.V :=
  ⟨by linarith only [h.scale],by linarith only [h.depth_pos],fun r _ => g.window_P r,
    fun r _ => h.window_V r,fun _ hr => h.P_V_disjoint hr.1,h.P_anti.antitoneOn _,g.V_anti.antitoneOn _,
    fun r _ => g.window_U r,fun r _ => g.window_D r,fun r _ => h.contains r,
    fun _ hr _ => h.later_D hr,fun _ _ _ => h.later_V⟩

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
