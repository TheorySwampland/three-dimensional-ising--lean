module

public import UniqueCFT.Entropy.Repair.Warp.Order
public import UniqueCFT.Entropy.Repair.StartDisk
public import UniqueCFT.Entropy.Repair.LowerDisk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two physical conditioning regions agree on the image of the
window. Both circular tests use the same local chart, including the
scale of the microscopic lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Metric Sweep Sweep.Anchor Geometry Geometry.RepairArc Geometry.RepairRadius
open BackPlace (Controls)

structure Section (g : Bend) (r R s x β b ρ a : ℝ) : Prop where
  control : Controls g β b ρ
  small : r ∈ Icc (2:ℝ) 4
  large : R ∈ Icc (2:ℝ) 4
  sum : g.T = R+r
  first : s = RepairRadius.small r
  last : x = outer (1-cos g.α) R r
  range : s ∈ Icc (11/12:ℝ) (13/12)
  margin : 17/24 ≤ x-2*s
  width : 10000*β ≤ a

def center (s γ N : ℝ) (z : ℂ) := Geometry.CapGraph.turn (-γ) z +
  N • (⟨-(s*sin γ),-(s*(1-cos γ))⟩ : ℂ)

theorem center_scale (s γ N : ℝ) (z : ℂ) :
    center s γ N (N • z) = N • RepairArc.chart s γ z := by
  rw [center,chart_eq,smul_add,Geometry.CapGraph.turn,Geometry.CapGraph.turn,mul_smul_comm]

theorem center_dist (s γ N : ℝ) (z w : ℂ) :
    dist (center s γ N z) (center s γ N w) = dist z w := by
  rw [center,center,dist_add_right]
  exact (rotation (Circle.exp (- -γ))).dist_map z w

theorem center_measurable (s γ N : ℝ) : Measurable (center s γ N) :=
  ((Geometry.CapGraph.continuous_turn.comp (continuous_const.prodMk continuous_id)).add
    continuous_const).measurable

variable {g : Bend} {β b ρ a N r R s x : ℝ} {z : ℂ}

theorem edge_lower (hr : 0 < r) :
    edge r z < 0 ↔ z ∈ ball (pole r) r := by
  rw [edge_dist,sub_neg,sq_lt_sq₀ dist_nonneg hr.le]
  rfl

theorem edge_upper (hr : 0 < r) :
    0 < edge r z ↔ r < dist z (pole r) := by
  rw [edge_dist,sub_pos,sq_lt_sq₀ hr.le dist_nonneg]
  rfl

theorem edge_scale (hn : 0 < N) (r : ℝ) (z : ℂ) :
    edge (N*r) (N • z) = N^2 * edge r z := by
  simp only [edge,norm_smul,Real.norm_of_nonneg hn.le,Complex.smul_im,smul_eq_mul]
  ring

namespace Section

variable (h : Section g r R s x β b ρ a)
include h

theorem r_pos : 0 < r := lt_of_lt_of_le (by norm_num) h.small.1
theorem R_pos : 0 < R := lt_of_lt_of_le (by norm_num) h.large.1
theorem s_pos : 0 < s := lt_of_lt_of_le (by norm_num) h.range.1
theorem inner : 0 < x-2*s := lt_of_lt_of_le (by norm_num) h.margin
theorem x_pos : 0 < x := by linarith only [h.inner,h.s_pos]

theorem interval : r ∈ g.interval := by
  rw [Bend.interval,h.sum]
  exact ⟨by linarith only [h.small.1,h.large.2],by linarith only [h.small.2,h.large.1]⟩

theorem angle : g.α ∈ Icc (0:ℝ) 1 :=
  ⟨by linarith only [h.control.angle,h.control.opening.angle],
    by linarith only [h.control.angle_small,h.control.opening.angle]⟩

theorem cosine : 1-cos g.α ≤ 1/100 := by
  have hl : g.α ≤ 1/32 := by linarith only [h.control.opening.angle,h.control.opening.small]
  linarith only [one_sub_sq_div_two_le_cos (x := g.α),pow_le_pow_left₀ h.angle.1 hl 2]

theorem old_bound (hz : z ∈ g.zone) : ‖g.localAt r z‖ ≤ 15*β := by
  have hs : sin g.α ≤ 3*β := (sin_le h.angle.1).trans (by linarith only [h.control.opening.angle])
  have hx : |(g.localAt r z).re| ≤ 13*β := by
    rw [abs_le]
    have hl := g.local_min hz r
    have hu := g.local_max hz r
    rw [h.sum,add_sub_cancel_right] at hu
    have hm := mul_le_mul h.small.2 hs g.sine.le (by norm_num)
    have hn := mul_le_mul h.large.2 hs g.sine.le (by norm_num)
    constructor
    · linarith only [hl,h.control.depth,hm,h.control.angle]
    linarith only [hu,h.control.depth,hn,h.control.angle]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by
    linarith only [hx,g.local_height hz h.interval,h.control.depth,h.control.angle])

theorem old_small (hz : z ∈ g.zone) : ‖g.localAt r z‖ ≤ 1/2 :=
  (h.old_bound hz).trans (by linarith only [h.control.angle_small])

theorem relation (hz : z ∈ g.zone) :
    Relates (denom r g.α) (coefficient r g.α) (g.localAt r z)
      (RepairArc.chart s (theta r g.α) (bend z)) := by
  have hy : z.im < 3 := by
    linarith only [(abs_le.mp (g.zone_range hz).2.2).2,h.control.depth,h.control.angle_small]
  rw [← old_chart,h.first]
  exact chart_bend h.small h.angle hy

theorem new_bound (hz : z ∈ g.zone) : ‖RepairArc.chart s (theta r g.α) (bend z)‖ ≤ 30*β :=
  ((h.relation hz).size (low_denom h.r_pos.le _) (coefficient_small h.small h.cosine)
    (h.old_small hz)).trans (by linarith only [h.old_bound hz])

theorem classify (hz : z ∈ g.zone) :
    smallRegion s x (RepairArc.chart s (theta r g.α) (bend z)) ↔
      oldRegion r R (g.localAt r z) := by
  have he := RepairArc.region h.small h.large h.cosine (h.old_small hz) (h.relation hz)
  rwa [←h.first,←h.last] at he

theorem small_zero (hz : z ∈ g.zone) (he : edge r (g.localAt r z) = 0) :
    edge s (RepairArc.chart s (theta r g.α) (bend z)) = 0 := by
  have hd : 0 < denom r g.α := denom_pos _ h.angle
  have hu : s*(denom r g.α+2*r*(coefficient r g.α).im) = r := by
    rw [h.first,small_rule,RepairRadius.small,div_mul_cancel₀ _ (by have := h.r_pos; positivity)]
  have hm := (h.relation hz).transform hu
  rw [he,mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ((h.relation hz).regular hd)))

theorem large_zero (hz : z ∈ g.zone) (he : edge (-R) (g.localAt r z) = 0) :
    edge x (RepairArc.chart s (theta r g.α) (bend z)) = 0 := by
  have hd : 0 < denom r g.α := denom_pos _ h.angle
  have hu : x*(denom r g.α+2*(-R)*(coefficient r g.α).im) = -R := by
    rw [show denom r g.α+2*(-R)*(coefficient r g.α).im =
      -(2*R*(coefficient r g.α).im-denom r g.α) by ring,h.last,outer,← large_rule,
      mul_neg,div_mul_cancel₀ _ (large_pos h.large h.small h.cosine).ne']
  have hm := (h.relation hz).transform hu
  rw [he,mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right
    (pow_ne_zero _ (norm_ne_zero_iff.mpr ((h.relation hz).regular hd)))

end Section
end UniqueCFT.Entropy.Repair.Warp
end
