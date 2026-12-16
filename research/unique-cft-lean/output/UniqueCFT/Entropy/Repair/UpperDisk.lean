module

public import UniqueCFT.Entropy.Repair.UpperLocal
public import UniqueCFT.Geometry.Repair.Branch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single exterior support disk works for the entire transformed
upper probe. The tangency angle depends only on the physical radii
and on the bend. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.RepairArc Geometry.RepairRadius Set Real Metric Sweep.Anchor

variable {g : Bend} {ρ R r β : ℝ}

theorem upper_disk (hg : g.Opening (4*β)) (ht : g.T = R+r)
    (hr : r ∈ Icc (2:ℝ) 4) (hR : R ∈ Icc (2:ℝ) 4)
    (hρ : ρ ∈ Ioc 0 (1/1000)) :
    let x := outer (1-cos g.α) R r
    ∃ θ ∈ Icc 0 (100*β), ∀ z, g.rev z ∈ ball (pole ρ) ρ →
      RepairArc.chart (small r) (theta r g.α) (bend z) ∈
        ball (pole x + (x+1/10) • asComplex (normal θ)) (1/10) := by
  have ha : g.α ∈ Icc (0:ℝ) (1/32) := by
    rw [hg.angle]
    constructor <;> linarith only [hg.positive,hg.small]
  have hb : 1-cos g.α ≤ 1/100 := by
    linarith only [one_sub_sq_div_two_le_cos (x := g.α),pow_le_pow_left₀ ha.1 ha.2 2]
  have hr' : 0 ≤ r := by linarith only [hr.1]
  have hR' : 0 ≤ R := by linarith only [hR.1]
  have hd := low_denom hr' g.α
  have hc := coefficient_small hr hb
  have hc' : 0 ≤ (coefficient r g.α).re := by
    change 0 ≤ (1+r/3)*sin g.α/3
    exact div_nonneg (mul_nonneg (by positivity) g.sine.le) (by norm_num)
  have hs := large_pos hR hr hb
  have hx : 1 ≤ outer (1-cos g.α) R r := by
    rw [outer,← large_rule,le_div_iff₀ hs,one_mul,large_rule]
    have hm := sub_nonneg.mpr (cos_le_one g.α)
    linarith only [hR.1,show 0 ≤ 2*(R+r)/3*(1+r/3)*(1-cos g.α) by positivity]
  have he : outer (1-cos g.α) R r * (2*R*(coefficient r g.α).im-denom r g.α) = R := by
    rw [outer,← large_rule,div_mul_cancel₀ _ hs.ne']
  obtain ⟨θ,hθ,hw⟩ := upper_local ht hR ha hd hc hc' hx he hρ
  refine ⟨θ,⟨hθ.1,by linarith only [hθ.2,hg.angle,hg.positive]⟩,fun z hz => ?_⟩
  have hy : z.im < 3 := by
    have hh : -2*ρ < -g.Y-z.im := (pole_below hz).2.1
    linarith only [hh,g.high,hρ.2]
  exact hw z hz _ (chart_bend hr ⟨ha.1,by linarith only [ha.2]⟩ hy)

end UniqueCFT.Entropy.Repair
end
