module

public import UniqueCFT.Entropy.Splice.Guard
import Mathlib.Tactic.Linarith

/-! Away from the swept set and the two fixed conditions, the
central strip is empty close to the tangencies. On the left the
unused region is confined below a quadratic graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart

def free (g : Bend) (r : ℝ) := (g.active ∪ g.filled r ∪ g.flip (g.filled r))ᶜ

variable {g : Bend} {z : ℂ} {r b : ℝ}

theorem free_rev (hz : z ∈ free g r) : g.rev z ∈ free g r := by
  rintro ((ha|hb)|hd)
  · have hh : z ∈ g.flip g.active := ha
    rw [g.flip_active] at hh
    exact hz (Or.inl (Or.inl hh))
  · exact hz (Or.inr hb)
  change g.rev (g.rev z) ∈ g.filled r at hd
  rw [Layout.rev_rev] at hd
  exact hz (Or.inl (Or.inr hd))

theorem free_out (hz : z ∈ free g r) : r ≤ dist z (pole r) :=
  le_of_not_gt fun ht => hz (Or.inl (Or.inr (Or.inr ht)))

theorem free_avoid (hz : z ∈ free g r) :
    z ∉ g.active ∪ g.plate ∪ g.flip g.plate := by
  rintro ((ha|hb)|hd)
  · exact hz (Or.inl (Or.inl ha))
  · exact hz (Or.inl (Or.inr (Or.inl hb)))
  exact hz (Or.inr (Or.inl hd))

theorem free_middle (hz : z ∈ free g r) (hx : 0 < z.re) (hx' : z.re < g.X)
    (hl : -g.d/2 ≤ z.im) (hh : z.im ≤ g.d/2) : False := by
  rcases le_total (-g.Y/2) z.im with h|h
  · exact free_avoid hz (g.middle hx hx' h hh)
  apply free_avoid (free_rev hz)
  apply g.middle (sub_pos.mpr hx') (sub_lt_self _ hx)
  · change _ ≤ -g.Y-z.im
    linarith only [h]
  change -g.Y-z.im ≤ _
  linarith only [hl,g.high]

namespace Guard

variable (h : Guard g r b)
include h

theorem outside (hz : z ∈ free g r) : 0 ≤ z.re^2 + z.im^2 + 2*r*z.im := by
  rw [← pole_dist,sub_nonneg]
  exact (sq_le_sq₀ h.reserve.pos.le dist_nonneg).mpr (free_out hz)

theorem bottom (hz : z ∈ free g r) (hx : z.re ∈ Ioo 0 g.X) (hy : -r ≤ z.im) :
    -g.d/2 ≤ z.im := by
  by_contra! ha
  have h₁ := mul_nonneg (sub_nonneg.mpr hy) (neg_nonneg.mpr
    (show z.im ≤ 0 by linarith only [ha,g.radius]))
  have h₂ := pow_le_pow_left₀ hx.1.le hx.2.le 2
  have h₃ := mul_lt_mul_of_pos_left ha h.reserve.pos
  linarith only [h.outside hz,h₁,h₂,h₃,h.deep,sq_nonneg g.X]

theorem no_center (hz : z ∈ free g r) (hn : ‖z‖ < r/2)
    (hx : z.re ∈ Ioo 0 g.X) : False := by
  obtain ⟨hl,hh⟩ := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt hn)
  have hu := h.bottom (free_rev hz) ⟨sub_pos.mpr hx.2,sub_lt_self _ hx.1⟩
    (show -r ≤ -g.Y-z.im by linarith only [h.thickness,hh,g.short,g.radius])
  change -g.d/2 ≤ -g.Y-z.im at hu
  exact free_middle hz hx.1 hx.2
    (h.bottom hz hx (by linarith only [hl,h.reserve.pos])) (by linarith only [hu,g.high])

private theorem margin (hz : z ∈ free g r) (hx : z.re ≤ 0) (hy : 0 < z.im) :
    g.X^2 ≤ 1048576*z.re^2 + r*z.im/32 := by
  rcases lt_or_ge z.re (-11*g.d/2) with he|he
  · have h₁ : g.X ≤ 1024*(-z.re) := by linarith only [he,h.wide,g.radius]
    have h₂ := pow_le_pow_left₀ g.wide.le h₁ 2
    linarith only [h₂,mul_pos h.reserve.pos hy]
  have hu : g.d/2 < z.im :=
    lt_of_not_ge fun ht => free_avoid hz (g.edge.outside z he hx hy.le ht)
  linarith only [mul_lt_mul_of_pos_left hu h.reserve.pos,h.deep,sq_nonneg z.re]

theorem curvature_bound (hz : z ∈ free g r) (hx : z.re ≤ 0)
    (ht : 0 < height r (z-pole r)) :
    height r (z-pole r) < curvature * gap r (z-pole r) := by
  have hh := gap_pos ht
  rw [shifted_gap] at hh
  rw [shifted_height,shifted_gap,curvature]
  rcases le_or_gt z.im 0 with hy|hy
  · linarith only [hh,mul_nonpos_of_nonneg_of_nonpos h.reserve.pos.le hy]
  have hu := h.outside (free_rev hz)
  change 0 ≤ (g.X-z.re)^2 + (-g.Y-z.im)^2 + 2*r*(-g.Y-z.im) at hu
  have hv := pow_le_pow_left₀ g.high.le
    (show g.Y ≤ g.X by linarith only [g.short,g.narrow,g.radius]) 2
  linarith only [hu,hv,hh,h.margin hz hx hy,mul_pos h.reserve.pos g.high,
    sq_nonneg (g.X+z.re),sq_nonneg (g.Y-z.im),sq_nonneg z.im,sq_nonneg z.re]

end Guard
end UniqueCFT.Entropy.Sweep.Splice
end
