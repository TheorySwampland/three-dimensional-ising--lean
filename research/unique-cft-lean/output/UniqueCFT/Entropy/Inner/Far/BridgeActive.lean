module

public import UniqueCFT.Entropy.Inner.Far.BridgeSlot
import Mathlib.Tactic.Linarith

/-! A strict lower bound on depth at each retained endpoint. The
upper comparison uses the larger of the two tangent caps. The lower
comparison uses the prescribed quadratic floor. Both inequalities hold
on the vertical through the anchor as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set Real

variable {g : Column} (h : g.Valid) {r : ℝ} {i j : Bool} {z : ℂ}

private theorem touching (g : Column) (r : ℝ) (i : Bool) (hβ : 0 < g.β) :
    ∃ θ ∈ Icc 0 (g.β/2), g.height r i = rayLine r θ (g.anchor i) := by
  cases i
  · exact ⟨0,⟨le_rfl,(half_pos hβ).le⟩,by simp [height,rayLine]⟩
  · exact ⟨g.β/2,⟨(half_pos hβ).le,le_rfl⟩,rfl⟩

include h

theorem shifted_depth (hz : z ∈ shifted g.β r g.ρ) (i : Bool) :
    2*g.ρ - g.β*g.u i z < g.v r i true z := by
  obtain ⟨θ,hθ,he⟩ := touching g r i h.aperture.1
  have hs := h.shifted_iff.mp hz θ hθ
  have hu : g.anchor i - (-z.re) ≤ g.u i z := by
    rw [u,abs_sub_comm]
    exact le_abs_self _
  have hx := mul_le_mul hu (h.tangent_le hθ) (h.tangent_nonneg hθ) (g.u_nonneg i z)
  change _ < g.height r i + 3*g.ρ - z.im
  rw [rayLine] at he hs
  linarith only [he,hs,hx]

private theorem force_index (hs : g.u i z ≤ 3*g.ρ/2) (hb : z ∈ g.bump r g.ρ j) : j = i := by
  have hh : g.u j z < 7*g.ρ := (bump_extent j hb).1
  cases i <;> cases j <;> first | rfl | linarith only [hs,hh,g.anchor_gap z,
    h.order_end,h.far_end,h.scale,h.depth_le]

theorem top_depth (hz : z ∈ g.top r g.ρ) (hu : g.u i z ≤ 3*g.ρ/2) :
    0 < g.v r i true z ∧ (g.ρ ≤ g.u i z → g.ρ/10000 ≤ g.v r i true z) := by
  have hc (h₁ : z ∈ g.bump r g.ρ i) :
      0 < g.v r i true z ∧ (g.ρ ≤ g.u i z → g.ρ/10000 ≤ g.v r i true z) := by
    have he := (h.mem_bump h.depth_pos.le).mp h₁
    have ht : 0 < g.v r i true z := pos_of_mul_pos_right
      ((add_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt he) (by linarith only [h.depth_pos])
    refine ⟨ht,fun hv => le_of_mul_le_mul_left ?_ h.depth_pos⟩
    linarith only [he,sq_nonneg (g.v r i true z),pow_le_pow_left₀ h.depth_pos.le hv 2,
      sq_nonneg g.ρ]
  rcases hz with (hz|hz)|hz
  · have ha := h.shifted_depth hz i
    have hb := mul_le_mul h.aperture.2 hu (g.u_nonneg i z) (by norm_num)
    exact ⟨by linarith only [ha,hb,h.depth_pos],fun _ => by linarith only [ha,hb,h.depth_pos]⟩
  · exact hc ((h.force_index hu hz) ▸ hz)
  · exact hc ((h.force_index hu hz) ▸ hz)

theorem bottom_depth (hφ : g.φ = g.floorCurve) (hz : z ∉ g.bottom r)
    (hu : g.u i z ≤ 3*g.rad false/2) :
    0 < g.v r i false z ∧
      (g.rad false ≤ g.u i z → g.rad false/10000 ≤ g.v r i false z) := by
  have he : -r/3 + g.φ (-z.re) < z.im := not_le.mp hz
  have hw := (h.rad_bounds false).2
  rw [h.floor_eq hφ (by linarith only [hu,hw,h.scale] : g.u i z ≤ g.N/10)] at he
  have hg : g.u i z^2 / (4*g.N) < g.v r i false z := by
    change _ < z.im - -r/3
    linarith only [he]
  have hp : 0 < 4*g.N := mul_pos (by norm_num) h.scale
  refine ⟨(div_nonneg (sq_nonneg _) hp.le).trans_lt hg,fun hd => ?_⟩
  refine le_trans ?_ hg.le
  rw [le_div_iff₀ hp]
  apply le_trans _ (pow_le_pow_left₀ (h.rad_pos false).le hd 2)
  change g.N/1000/10000 * (4*g.N) ≤ (g.N/1000)^2
  linarith only [sq_nonneg g.N]

theorem box_active_depth (_hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (i j : Bool) {z : ℂ} (hz : z ∈ (g.D r ∪ g.V r)ᶜ) (hx : z ∈ g.box r)
    (hu : g.u i z ≤ 3*g.rad j/2) :
    0 < g.v r i j z ∧ (g.rad j ≤ g.u i z → g.rad j/10000 ≤ g.v r i j z) := by
  cases j
  · exact h.bottom_depth hφ (r := r) (fun he => hz (Or.inr ⟨hx,he⟩)) hu
  · exact h.top_depth (by by_contra he; exact hz (Or.inl ⟨hx,he⟩) : z ∈ g.top r g.ρ) hu

theorem active_depth (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (i j : Bool) {z : ℂ} (hz : z ∈ (g.D r ∪ g.V r)ᶜ) (hn : |z.im| ≤ g.N)
    (hu : g.u i z ≤ 3*g.rad j/2) :
    0 < g.v r i j z ∧ (g.rad j ≤ g.u i z → g.rad j/10000 ≤ g.v r i j z) := by
  refine h.box_active_depth hr hφ i j hz ?_ hu
  obtain ⟨hl,hh⟩ := abs_le.mp hu
  obtain ⟨ha,hb⟩ := h.anchor_bounds i
  obtain ⟨hy,hx⟩ := abs_le.mp hn
  have he := (h.rad_bounds j).2
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [hl,ha,he,h.order_end,h.far_end,h.scale]
  · linarith only [hh,hb,he,h.far_end,h.scale]
  · rw [H]
    linarith only [hy,h.order_end,h.far_end,h.scale]
  · rw [H]
    linarith only [hx,h.order_end,h.far_end,h.scale,hr.2]

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
