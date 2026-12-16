module

public import UniqueCFT.Geometry.Collar.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two auxiliary radii in a cut can be chosen from a fixed
interval before the relative thickness is sent to zero. Only the
small transverse strip at the cut is enlarged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Metric Set

structure Size (s r t η u ρ δ : ℝ) : Prop extends Valid s r t η, Sector t u where
  width_pos : 0 < ρ
  gap_pos : 0 < δ
  depth : r-ρ+δ < s
  radial_small : 64*ρ ≤ u*r
  angle_small : 64*ρ ≤ η*r
  buffer_small : 64*δ ≤ ρ
  curvature : 64*r*δ ≤ ρ^2

variable {s r t η u ρ δ : ℝ} {z : ℂ}

namespace Size
variable (g : Size s r t η u ρ δ)
include g

theorem tiny : 64*ρ ≤ r :=
  g.radial_small.trans (mul_le_of_le_one_left g.pos.le g.u_le)

theorem lower_radial (hr : r-ρ-δ ≤ ‖z‖) (hx : |across t u z| ≤ 2*ρ) :
    r-2*ρ < along t u z := by
  have hn : 0 < r-ρ-δ := by linarith only [g.tiny,g.width_pos,g.buffer_small]
  have hd := pow_le_pow_left₀ hn.le hr 2
  have hs := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hs
  have hy : (r-2*ρ)^2 < along t u z ^ 2 := by
    have hc : 32*r*δ ≤ ρ^2 := by linarith only [g.curvature,sq_nonneg ρ]
    linarith only [hs,hd,g.radial z,mul_le_mul_of_nonneg_left g.tiny g.width_pos.le,
      hc,sq_nonneg (ρ+δ),sq_pos_of_pos g.width_pos]
  rcases lt_or_ge (r-2*ρ) (along t u z) with hh|hh
  · exact hh
  have hy' : along t u z < -(r-2*ρ) := by
    by_contra! h
    nlinarith only [hy,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr h)]
  have h₁ := mul_lt_mul_of_pos_left hy' g.vertical
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 g.horizontal.le
  have h₃ := mul_le_mul_of_nonneg_right g.t_le g.width_pos.le
  have h₄ := mul_le_mul_of_nonneg_right g.u_le g.width_pos.le
  linarith only [h₁,h₂,h₃,h₄,g.radial_small,g.vertical_coord z,abs_nonneg z.im,g.width_pos]

theorem upper_radial (hr : ‖z‖ < r) : along t u z < r := by
  have hn := pow_lt_pow_left₀ hr (norm_nonneg _) (by decide : (2:ℕ) ≠ 0)
  have hh : along t u z ^ 2 < r^2 := by
    linarith only [g.radial z,hn,sq_nonneg (across t u z)]
  exact (le_abs_self _).trans_lt (sq_lt_sq₀ (abs_nonneg _) g.pos.le |>.mp
    (by rwa [sq_abs]))

theorem high_cut (hr : ‖z‖ ≤ r+δ) (hx : ρ ≤ |across t u z|) : along t u z < r := by
  have hn := pow_le_pow_left₀ (norm_nonneg _) hr 2
  have hh := pow_le_pow_left₀ g.width_pos.le hx 2
  rw [sq_abs] at hh
  have hy : along t u z ^ 2 < r^2 := by
    linarith only [g.radial z,hn,hh,g.curvature,sq_pos_of_pos g.width_pos,
      mul_le_mul_of_nonneg_right (show δ ≤ r by
        linarith only [g.buffer_small,g.tiny,g.width_pos]) g.gap_pos.le]
  exact (le_abs_self _).trans_lt (sq_lt_sq₀ (abs_nonneg _) g.pos.le |>.mp
    (by rwa [sq_abs]))

theorem strip (hr : r-ρ ≤ ‖z‖) (ht : ‖z‖ < r) (hx : |across t u z| ≤ 2*ρ) :
    |along t u z-(r-ρ)| < ρ := by
  rw [abs_lt]
  constructor
  · linarith only [g.lower_radial ((sub_le_self _ g.gap_pos.le).trans hr) hx]
  linarith only [g.upper_radial ht]

theorem buffer (hr : r-ρ-δ ≤ ‖z‖) (ht : ‖z‖ ≤ r+δ)
    (hx : |across t u z| ∈ Icc ρ (2*ρ)) :
    |along t u z-(r-ρ)| < ρ := by
  rw [abs_lt]
  constructor
  · linarith only [g.lower_radial hr hx.2]
  linarith only [g.high_cut ht hx.1]

end Size
end UniqueCFT.Geometry.Collar.Band
end
