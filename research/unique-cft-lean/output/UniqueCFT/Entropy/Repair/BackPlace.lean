module

public import UniqueCFT.Geometry.Repair.BackBound
public import UniqueCFT.Entropy.Splice.Inward.Place
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In the tangent frame at the second anchor the short sweep is
observed after removing a lower patch and retaining it in the plate.
All estimates allow a common target aperture and a moving physical
reserve radius in a compact interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.BackPlace

open Set Metric Geometry.RepairArc Sweep.Anchor Sweep.Splice

def anchor (g : Bend) : ℂ := ⟨g.X,-g.Y⟩

def patch (g : Bend) := ball (0:ℂ) (g.d/2) ∩ ball (pole (7/4)) (7/4)

def map (g : Bend) (z : ℂ) := back (anchor g) (bend (anchor g-z))

def active (g : Bend) := map g '' (g.active \ patch g)

def plate (g : Bend) (ρ : ℝ) := map g '' (g.filled ρ ∪ patch g)

def radius (g : Bend) (ρ : ℝ) := backRadius (anchor g) ρ

structure Controls (g : Bend) (β b ρ : ℝ) : Prop where
  opening : g.Opening (4*β)
  range : g.T ∈ Icc 4 8
  large : 10^6*β ≤ b
  small : b ≤ 1/16
  reserve : ρ ∈ Icc (1/4000) (1/1000)

variable {g : Bend} {β b ρ : ℝ} {z : ℂ}

theorem anchor_im (g : Bend) : (anchor g).im ≤ 0 := neg_nonpos.mpr g.high.le

theorem patch_box (g : Bend) : patch g ⊆ g.box := by
  intro z hz
  have hx := abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz.1))
  have hy := abs_lt.mp ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.mp hz.1))
  exact ⟨by linarith only [hx.1,g.radius],by linarith only [hx.2,g.wide,g.radius],
    by linarith only [hy.1,g.radius],(pole_below hz.2).2.2⟩

namespace Controls

variable (h : Controls g β b ρ)

include h

theorem angle : 0 < β := by linarith only [h.opening.positive]

theorem aperture : 0 < b := by linarith only [h.large,h.angle]

theorem angle_small : β ≤ 1/16000000 := by linarith only [h.large,h.small]

theorem width : g.X ≤ 24*β := by
  have ha : 0 ≤ g.α := by linarith only [h.angle,h.opening.angle]
  rw [g.span]
  refine (mul_le_mul_of_nonneg_left (Real.sin_le ha) g.total.le).trans ?_
  linarith only [h.opening.angle,mul_le_mul_of_nonneg_right h.range.2 ha]

theorem depth : g.d ≤ β/8 := by
  linarith only [h.opening.gap,mul_le_mul_of_nonneg_right h.range.2 h.opening.positive.le]

theorem small_box (hz : z ∈ g.box) : ‖z‖ ≤ 25*β := by
  have hx : |z.re| ≤ g.X + 6*g.d :=
    abs_le.mpr ⟨by linarith only [hz.1,g.wide,g.radius],hz.2.1⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [abs_of_neg hz.2.2.2]
  linarith only [hx,h.depth,h.width,hz.2.2.1]

theorem anchor_norm : ‖anchor g‖ ≤ 1/10 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |g.X| + |(-g.Y)| ≤ _
  rw [abs_neg,abs_of_pos g.high,abs_of_pos g.wide]
  linarith only [g.short,h.width,h.depth,h.angle_small]

theorem pos : 0 < ρ := lt_of_lt_of_le (by norm_num) h.reserve.1

theorem reserve_disk : g.Reserve ρ :=
  ⟨h.pos,by linarith only [h.reserve.2,h.range.1]⟩

theorem radius_bounds : radius g ρ ∈ Icc (1/8000) (1/500) := by
  have hi := backRadius_bounds h.anchor_norm h.pos (h.reserve.2.trans (by norm_num))
  exact ⟨(by linarith only [h.reserve.1] : (1:ℝ)/8000 ≤ ρ/2).trans hi.1,
    hi.2.trans (by linarith only [h.reserve.2])⟩

theorem radius_pos : 0 < radius g ρ := lt_of_lt_of_le (by norm_num) h.radius_bounds.1

theorem radius_scale : 125*β ≤ b*radius g ρ := by
  linarith only [h.large,mul_le_mul_of_nonneg_left h.radius_bounds.1 h.aperture.le]

theorem box_height (hz : z ∈ g.box) : (anchor g-z).im < 3 := by
  rw [Complex.sub_im]
  linarith only [hz.2.2.1,anchor_im g,h.depth,h.angle_small]

theorem relates (hz : z ∈ g.box) :
    Relates (backScale (anchor g)) (backCoeff (anchor g)) z (map g z) :=
  back_relates ((anchor_im g).trans_lt (by norm_num)) (h.box_height hz)

theorem inside (hz : z ∈ g.box) :
    dist (map g z) (pole (radius g ρ)) < radius g ρ ↔ dist z (pole ρ) < ρ := by
  have hh := back_inside h.anchor_norm h.pos (h.reserve.2.trans (by norm_num)) (h.box_height hz)
  rw [edge_dist,edge_dist,sub_neg,sub_neg] at hh
  rw [← sq_lt_sq₀ dist_nonneg h.radius_pos.le,← sq_lt_sq₀ dist_nonneg h.pos.le]
  exact hh

end Controls
end UniqueCFT.Entropy.Repair.BackPlace
end
