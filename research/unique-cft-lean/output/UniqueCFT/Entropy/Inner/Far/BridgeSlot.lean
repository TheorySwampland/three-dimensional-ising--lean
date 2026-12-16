module

public import UniqueCFT.Entropy.Inner.Far.BridgeDisk
import Mathlib.Tactic.Linarith

/-! The deep slot has a margin proportional to the distance to
its nearer endpoint. This controls the cost over all dyadic scales,
including the two different endpoint radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set
open UniqueCFT.Entropy.Sweep.Column (Proximity)

variable {g : Column} (h : g.Valid) {r : ℝ} {i : Bool} {z w : ℂ}
include h

theorem slot_depth (hz : z ∈ g.slot r i) (j : Bool) : g.ρ ≤ g.v r i j z := by
  refine (h.rad_bounds j).1.trans ?_
  cases j
  · linarith only [hz.2.2,h.rad_pos false]
  · linarith only [hz.2.1,h.rad_pos true]

theorem slot_near (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.slot r i) (hd : dist z w < min (g.v r i true z) (g.v r i false z)/100) :
    w ∈ g.B r := by
  have hu := (abs_le.mp (g.u_dist i z w)).1
  have ht := (abs_le.mp (g.v_dist r i true z w)).2
  have hb := (abs_le.mp (g.v_dist r i false z w)).2
  have h₀ := min_le_left (g.v r i true z) (g.v r i false z)
  have h₁ := min_le_right (g.v r i true z) (g.v r i false z)
  refine h.bridge_inside hr hφ (i := i)
    (by linarith only [dist_nonneg (x := z) (y := w),h₀,ht,hd])
    (by linarith only [dist_nonneg (x := z) (y := w),h₁,hb,hd]) ?_
  rcases le_total (g.v r i true w) (g.v r i false w) with he|he
  · rw [min_eq_left he]
    linarith only [hu,ht,h₀,hz.1,hd,dist_nonneg (x := z) (y := w)]
  · rw [min_eq_right he]
    linarith only [hu,hb,h₁,hz.1,hd,dist_nonneg (x := z) (y := w)]

theorem slot_B (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) (i : Bool) :
    g.slot r i ⊆ g.B r := by
  intro z hz
  refine h.slot_near hr hφ hz ?_
  rw [dist_self]
  exact div_pos (h.depth_pos.trans_le (le_min (h.slot_depth hz true) (h.slot_depth hz false)))
    (by norm_num)

theorem hole_B (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) : g.Hole r ⊆ g.B r :=
  sdiff_subset.trans (union_subset (h.slot_B hr hφ false) (h.slot_B hr hφ true))

theorem slot_proximity (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) (i : Bool) :
    Proximity (g.slot r i) (g.B r)ᶜ {g.tip r i true,g.tip r i false}
      (20*g.L) (g.ρ/10^7) (10^8) := by
  intro z hz
  let x := min (g.v r i true z) (g.v r i false z)
  have hx : g.ρ ≤ x := le_min (h.slot_depth hz true) (h.slot_depth hz false)
  have hu : x ≤ g.N := (min_le_left _ _).trans
    ((le_add_of_nonneg_right (h.depth_pos.le.trans (h.slot_depth hz false))).trans (h.v_total hr i z).2)
  obtain ⟨j,hj⟩ : ∃ j : Bool, g.v r i j z = x := by
    rcases le_total (g.v r i true z) (g.v r i false z) with ht|ht
    · exact ⟨true,(min_eq_left ht).symm⟩
    · exact ⟨false,(min_eq_right ht).symm⟩
  have hd : ‖z - g.tip r i j‖ ≤ 2*x := by
    refine (g.tip_distance r i j z).trans ?_
    rw [hj,abs_of_nonneg (h.depth_pos.le.trans hx),two_mul]
    exact add_le_add hz.1 le_rfl
  refine ⟨g.tip r i j,by cases j <;> simp,
    by linarith only [hd,hu,h.scale,h.far_end,h.order_end],fun w hw => ?_⟩
  have hw' : x/100 ≤ dist z w := le_of_not_gt fun ht => hw (h.slot_near hr hφ hz ht)
  exact max_le (by linarith only [hx,hw',h.depth_pos]) (by linarith only [hd,hx,hw',h.depth_pos])

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
