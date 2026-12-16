module

public import UniqueCFT.Entropy.Inner.Far.BridgeBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The physical depth between the endpoints of either cut stays
comparable to N. Near each anchor the chosen floor is exactly the
quadratic based at that anchor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Real

variable {g : Column} {r : ℝ} {z : ℂ} {i : Bool}

theorem u_nonneg (g : Column) (i : Bool) (z : ℂ) : 0 ≤ g.u i z := abs_nonneg _

theorem anchor_gap (g : Column) (z : ℂ) :
    g.L + g.L' ≤ g.u false z + g.u true z := by
  have hx := le_abs_self ((-z.re) - g.anchor false)
  have hy := neg_le_abs ((-z.re) - g.anchor true)
  simp only [u,anchor,Bool.false_eq_true,↓reduceIte] at hx hy ⊢
  linarith only [hx,hy]

namespace Valid

variable (h : g.Valid)
include h

theorem anchor_bounds (i : Bool) : g.anchor i ∈ Icc (-g.L) g.L' := by
  have he : -g.L ≤ g.L' := by linarith only [h.length_pos,h.end_pos]
  cases i
  · exact ⟨le_rfl,he⟩
  · exact ⟨he,le_rfl⟩

theorem height_bounds (hr : r ∈ Icc g.N (2*g.N)) (i : Bool) :
    g.height r i ∈ Icc (-g.N/1000) 0 := by
  have h₀ := h.height_line hr i (θ := 0) ⟨le_rfl,h.half_range.1.le⟩
  refine ⟨?_,by simpa [rayLine] using h₀⟩
  cases i
  · change -g.N/1000 ≤ 0
    linarith only [h.scale]
  · have hb : g.β/2 ∈ Icc 0 (g.β/2) := ⟨h.half_range.1.le,le_rfl⟩
    have hl := h.rayLine_floor (h.scale.le.trans hr.1) hb g.L'
    change -g.N/1000 ≤ rayLine r (g.β/2) g.L'
    linarith only [hl,mul_le_mul_of_nonneg_left (h.tangent_le hb) h.end_pos.le,h.slope_span]

theorem v_total (hr : r ∈ Icc g.N (2*g.N)) (i : Bool) (z : ℂ) :
    g.v r i true z + g.v r i false z ∈ Icc (g.N/4) g.N := by
  obtain ⟨ha,hb⟩ := h.height_bounds hr i
  simp only [v,level,Bool.false_eq_true,↓reduceIte,mem_Icc]
  constructor <;> linarith only [ha,hb,h.scale,hr.1,hr.2,h.depth_le,h.depth_pos]

theorem floor_le (hφ : g.φ = g.floorCurve) (i : Bool) (z : ℂ) :
    g.φ (-z.re) ≤ g.u i z ^ 2 / (4*g.N) := by
  rw [hφ,floorCurve]
  apply (min_le_right _ _).trans
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) h.scale.le)
  apply pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _))
  cases i
  · exact min_le_left _ _
  · exact min_le_right _ _

theorem floor_eq (hφ : g.φ = g.floorCurve) (hu : g.u i z ≤ g.N/10) :
    g.φ (-z.re) = g.u i z ^ 2 / (4*g.N) := by
  have he : min (g.u false z) (g.u true z) = g.u i z := by
    cases i
    · apply min_eq_left
      linarith only [g.anchor_gap z,h.far_end,h.order_end,h.scale,hu]
    · apply min_eq_right
      linarith only [g.anchor_gap z,h.far_end,h.order_end,h.scale,hu]
  rw [hφ,floorCurve]
  change min _ ((min (g.u false z) (g.u true z))^2 / (4*g.N)) = _
  rw [he,min_eq_right]
  rw [div_le_iff₀ (mul_pos (by norm_num) h.scale)]
  linarith only [pow_le_pow_left₀ (g.u_nonneg i z) hu 2,sq_nonneg g.N]

theorem bridge_box (hr : r ∈ Icc g.N (2*g.N)) (hx : g.u i z ≤ 2*g.N)
    (hy : 0 ≤ g.v r i true z) (hb : 0 ≤ g.v r i false z) : z ∈ g.box r := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨ha,hc⟩ := h.anchor_bounds i
  have hh := (h.height_bounds hr i).2
  simp only [v,level,Bool.false_eq_true,↓reduceIte] at hy hb
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h.far_end,h.order_end,h.scale,ha,hl]
  · linarith only [h.far_end,h.scale,hc,hu]
  · rw [H]
    linarith only [h.far_end,h.order_end,h.scale,hb,hr.2]
  · rw [H]
    linarith only [h.far_end,h.order_end,h.scale,hy,hr.2,hh,h.depth_le]

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
