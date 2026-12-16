module

public import UniqueCFT.Entropy.Loop.Anchor.Shoulder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complete two-shoulder reference has the prescribed front on
the shared window, including the portions outside the swept layer. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor.Bend

open Set Real MeasureTheory Shoulder Shoulder.Fillet

structure Opening (g : Bend) (β : ℝ) : Prop where
  positive : 0 < β
  small : β ≤ 1/32
  angle : g.α = 3*β/4
  gap : 256*g.d ≤ g.T*β

variable {g : Bend} {r β : ℝ} {z : ℂ}

theorem Opening.range (h : g.Opening β) : β ∈ Ioc 0 (1/2:ℝ) :=
  ⟨h.positive,by linarith only [h.small]⟩

theorem Opening.separation (h : g.Opening β) : 7*β/32 ≤ sin β - sin g.α := by
  have ht : 0 ≤ g.α := by rw [h.angle]; linarith only [h.positive]
  have he := pow_le_pow_left₀ h.positive.le h.small 2
  have hu := mul_le_mul_of_nonneg_right he h.positive.le
  linarith only [sin_ge_sub_cube h.positive.le,hu,sin_le ht,h.angle,h.positive]

theorem Opening.left_limit (h : g.Opening β) (hr : r ∈ g.interval) (hz : z ∈ g.zone) :
    -(g.localAt r z).re < r*sin β := by
  have hh := mul_le_mul_of_nonneg_left h.separation (g.positive hr).le
  have hk := mul_lt_mul_of_pos_right hr.1 h.positive
  have hℓ : -(r*sin g.α) - 7*g.d ≤ (g.localAt r z).re := by
    obtain ⟨hx,_,hy⟩ := g.zone_range hz
    have h₁ := mul_le_mul_of_nonneg_left hx g.cosine.le
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hy).2 g.sine.le
    have ht : sin g.α ≤ 1/2 := by
      exact (sin_le (by linarith only [h.angle,h.positive])).trans
        (by linarith only [h.angle,h.small])
    rw [local_re]
    linarith only [h₁,h₂,mul_le_of_le_one_left g.radius.le (cos_le_one g.α),
      mul_le_mul_of_nonneg_right ht g.radius.le]
  linarith only [hh,hk,hℓ,h.gap]

theorem Opening.right_limit (h : g.Opening β) (hr : r ∈ g.interval) (hz : z ∈ g.zone) :
    (g.localAt r z).re < (g.T-r)*sin β := by
  have hv := h.left_limit (g.opposite hr) (g.zone_rev hz)
  rwa [local_rev,Complex.neg_re,neg_neg] at hv

theorem Opening.horizontal (h : g.Opening β) (hr : r ∈ g.interval) (hz : z ∈ g.zone) :
    |(g.localAt r z).re| < g.T/16 := by
  have ht := (sin_le h.positive.le).trans h.small
  have hh := mul_le_mul_of_nonneg_right hr.2.le (axis_angle_sin h.range).le
  have hk := mul_le_mul_of_nonneg_right (g.opposite hr).2.le (axis_angle_sin h.range).le
  rw [abs_lt]
  constructor
  · linarith only [h.left_limit hr hz,hh,mul_le_mul_of_nonneg_left ht g.total.le,g.total]
  linarith only [h.right_limit hr hz,hk,mul_le_mul_of_nonneg_left ht g.total.le,g.total]

theorem second_height (hr : r ∈ g.interval) (hz : z ∈ g.zone) :
    |(g.localAt r z).im| < g.T-r := by
  have ht := g.local_touch (g.zone_rev hz) (g.opposite hr)
  rwa [local_rev,Complex.neg_im,abs_neg] at ht

theorem second_dist (g : Bend) (r : ℝ) (z : ℂ) :
    dist (-g.localAt r z) (pole (g.T-r)) = dist (g.rev z) (pole (g.T-r)) := by
  rw [← g.local_rev,g.local_dist]

def reference (g : Bend) (β r : ℝ) :=
  g.localAt r ⁻¹' joint r β (g.T-r) β

theorem Opening.reference (h : g.Opening β) (hr : r ∈ g.interval) :
    g.Common r (g.reference β r) := by
  refine ⟨(joint_measurableSet _ _ _ _).preimage (g.measurable_localAt _),?_⟩
  intro z hz he
  have h₁ := g.positive hr
  have h₂ := g.positive (g.opposite hr)
  rw [Bend.reference,mem_preimage]
  rcases he.1.lt_or_gt with hp|hp
  · have hx : (g.localAt r z).re < 0 := by
      rw [g.local_pivot]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hp) g.sine
    rw [left_test h₁ h₂ h.range hx (h.left_limit hr hz) (g.local_touch hz hr)
      (second_height hr hz),local_dist,g.front_left hp.le]
  have hx : 0 < (g.localAt r z).re := by
    rw [g.local_pivot]; exact mul_pos (sub_pos.mpr hp) g.sine
  rw [right_test h₁ h₂ h.range hx (h.right_limit hr hz) (g.local_touch hz hr)
    (second_height hr hz),second_dist,g.front_right hp]
  exact ⟨le_of_lt,fun hv => hv.lt_of_ne he.2.2.symm⟩

end UniqueCFT.Entropy.Sweep.Anchor.Bend
end
