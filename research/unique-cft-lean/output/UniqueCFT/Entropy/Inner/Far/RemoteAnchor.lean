module

public import UniqueCFT.Entropy.Inner.Far.Cut
public import UniqueCFT.Entropy.Inner.Far.BridgeActive
import Mathlib.Tactic.Linarith

/-! At a remote point in the column, each anchor gives a usable tip.
The distance to that tip is at most three times the horizontal offset.
For this estimate the lower bound on the upper depth is needed even
outside the active tangent disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid

open Set

variable {g : Column} (h : g.Valid) {i j a : Bool} {r : ℝ} {z : ℂ}
include h

private theorem foreign_bump (ht : z ∈ g.bump r g.ρ j) (hx : g.u i z < g.N) : j = i := by
  have he : g.u j z < 7*g.ρ := (bump_extent j ht).1
  cases i <;> cases j <;> first | rfl | linarith only [he,hx,g.anchor_gap z,
    h.order_end,h.far_end,h.scale,h.depth_le]

theorem depth_lower (hr : r ∈ Icc g.N (2*g.N)) (hz : z ∉ g.D r ∪ g.V r)
    (hb : z ∈ g.box r) (i j : Bool) : -g.u i z ≤ g.v r i j z := by
  cases j
  · have hf : -r/3 + g.φ (-z.re) < z.im := lt_of_not_ge fun ht => hz (Or.inr ⟨hb,ht⟩)
    change -g.u i z ≤ z.im - -r/3
    linarith only [hf,(h.range (-z.re)).1,g.u_nonneg i z]
  · rcases lt_or_ge (g.u i z) g.N with hu|hu
    · have ht : z ∈ g.top r g.ρ := Classical.byContradiction fun he => hz (Or.inl ⟨hb,he⟩)
      have hh {k : Bool} (hk : z ∈ g.bump r g.ρ k) : -g.u i z ≤ g.v r i true z := by
        have h₁ : z ∈ g.bump r g.ρ i := (h.foreign_bump hk hu) ▸ hk
        change _ ≤ g.height r i + 3*g.ρ-z.im
        linarith only [g.u_nonneg i z,(bump_extent i h₁).2]
      rcases ht with (ht|ht)|ht
      · linarith only [h.shifted_depth ht i,h.depth_pos,
          mul_le_of_le_one_left (g.u_nonneg i z) h.beta_small]
      · exact hh ht
      · exact hh ht
    · have ht : z ∈ g.top r g.ρ := Classical.byContradiction fun he => hz (Or.inl ⟨hb,he⟩)
      have hh := h.shifted_iff.mp (h.top_cover hr ht) 0 ⟨le_rfl,h.half_range.1.le⟩
      simp only [rayLine,Real.cos_zero,div_one,sub_self,mul_zero,Real.tan_zero,zero_add] at hh
      change _ ≤ g.height r i + 3*g.ρ-z.im
      linarith only [hh,hu,(h.height_bounds hr i).1,h.depth_le,h.scale]

theorem remote_alternative (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.wing r a \ g.keep r a) (hb : z ∈ g.box r) (i j : Bool) :
    5*g.rad j/4 < g.u i z ∨ 3*g.rad j/2 < g.v r i j z := by
  rcases le_or_gt (g.u i z) (5*g.rad j/4) with hu|hu
  · have he := (h.box_active_depth hr hφ i j hz.1.2.1 hb
      (by linarith only [hu,h.rad_pos j])).1
    exact Or.inr (lt_of_not_ge fun hh => wing_beyond hz ⟨hu,by rwa [abs_of_pos he]⟩)
  · exact Or.inl hu

theorem far_box_anchor (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hz : z ∈ g.wing r a \ g.keep r a) (hb : z ∈ g.box r) (i : Bool) :
    ∃ j : Bool, 5*g.rad j/4 ≤ g.u i z ∧ ‖z - g.tip r i j‖ ≤ 3*g.u i z := by
  have hh (j : Bool) (hu : g.v r i j z ≤ 2*g.u i z) :
      ‖z - g.tip r i j‖ ≤ 3*g.u i z := by
    refine (g.tip_distance r i j z).trans ?_
    have hw : |g.v r i j z| ≤ 2*g.u i z := abs_le.mpr
      ⟨by linarith only [h.depth_lower hr hz.1.2.1 hb i j,g.u_nonneg i z],hu⟩
    linarith only [hw]
  have hk := hz.1.2.2.2 i
  simp only [slot,mem_ofPred_eq,not_and_or,not_le,min_lt_iff] at hk
  rcases hk with (hl|hl)|(hl|hl)
  · exact ⟨true,by rcases h.remote_alternative hr hφ hz hb i true with h₁|h₁ <;>
      linarith only [hl,h₁,h.rad_pos true],hh true (by linarith only [hl,g.u_nonneg i z])⟩
  · exact ⟨false,by rcases h.remote_alternative hr hφ hz hb i false with h₁|h₁ <;>
      linarith only [hl,h₁,h.rad_pos false],hh false (by linarith only [hl,g.u_nonneg i z])⟩
  · have hu := (h.remote_alternative hr hφ hz hb i true).resolve_right hl.asymm
    exact ⟨true,hu.le,hh true (by linarith only [hl,hu,h.rad_pos true])⟩
  · have hu := (h.remote_alternative hr hφ hz hb i false).resolve_right hl.asymm
    exact ⟨false,hu.le,hh false (by linarith only [hl,hu,h.rad_pos false])⟩

end UniqueCFT.Entropy.Sweep.Inner.Far.Column.Valid
end
