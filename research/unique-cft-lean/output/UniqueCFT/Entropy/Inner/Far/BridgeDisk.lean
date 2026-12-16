module

public import UniqueCFT.Entropy.Inner.Far.BridgeInterior
import Mathlib.Tactic.Linarith

/-! The smaller tangent disk at the upper cut lies in the original
round cap. The lower disk lies strictly above the quadratic floor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set

variable {g : Column} (h : g.Valid) {r : ℝ}
include h

theorem disk_B (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) (i j : Bool) :
    g.disk r i j ⊆ g.B r := by
  intro z hz
  obtain ⟨hx,hy,hh⟩ := disk_bounds h hz
  have hu := (mem_disk h).mp hz
  have hl := (h.v_total hr i z).1
  have ht := hx.trans_le (h.rad_bounds j).2
  have hbox : g.u i z ≤ 2*g.N := by linarith only [ht,h.scale]
  cases j
  · change g.v r i false z < 2*(g.N/1000) at hh
    have hw : g.N/8 ≤ g.v r i true z := by linarith only [hl,h.scale,hh]
    refine ⟨⟨h.bridge_box hr hbox (by linarith only [hw,h.scale]) hy.le,
      h.deep_top hr (i := i) ?_⟩,h.clear_bottom hφ (i := i) ?_⟩
    · have hb := mul_le_of_le_one_left (g.u_nonneg i z) h.beta_small
      linarith only [h.depth_le,h.scale,hw,ht,hb]
    · change _ < 2*(g.N/1000)*g.v r i false z at hu
      linarith only [hu,mul_pos h.scale hy,sq_nonneg (g.v r i false z)]
  · change g.v r i true z < 2*g.ρ at hh
    have hw : g.N/8 ≤ g.v r i false z := by linarith only [hl,h.scale,hh,h.depth_le]
    refine ⟨⟨h.bridge_box hr hbox hy.le (by linarith only [hw,h.scale]),h.cap_top (i := i) ?_⟩,?_⟩
    · change _ < 2*g.ρ*g.v r i true z at hu
      linarith only [hu,mul_pos h.depth_pos hy]
    · change g.N/8 ≤ z.im - -r/3 at hw
      exact not_le.mpr (by linarith only [hw,h.scale,(h.range (-z.re)).2] :
        -r/3 + g.φ (-z.re) < z.im)

theorem joint_B (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) :
    g.J r ⊆ g.B r :=
  union_subset (union_subset (h.disk_B hr hφ false true) (h.disk_B hr hφ false false))
    (union_subset (h.disk_B hr hφ true true) (h.disk_B hr hφ true false))

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
