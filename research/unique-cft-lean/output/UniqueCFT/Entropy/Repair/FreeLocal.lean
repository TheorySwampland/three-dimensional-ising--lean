module

public import UniqueCFT.Entropy.Repair.FreeMargin
import Mathlib.Tactic.Linarith

/-! The complement of the bent plates is controlled from the
second endpoint outside one third of its physical radius.
Closer points admit an inverse in the small original chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open Geometry.Collar.Chart Geometry.RepairRadius
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ : ℝ} {z u v : ℂ}

theorem free_far (h : Controls g β b ρ) (hz : z ∈ free g ρ) :
    radius g ρ ≤ dist (back (anchor g) z) (pole (radius g ρ)) := by
  apply le_of_not_gt
  intro hl
  have hh := h.base hl
  rw [← last_back] at hh
  obtain ⟨w,hw,he⟩ := hh
  have hu := (back_isometry (anchor g)).injective he
  exact hz (.inr (hu ▸ hw))

theorem distant (h : Controls g β b ρ)
    (he : radius g ρ < dist z (pole (radius g ρ))) (hn : radius g ρ/3 ≤ ‖z‖) :
    z ∈ wake (radius g ρ) b := by
  have h₁ : 0 < ‖z‖ := (by linarith only [h.radius_pos] : 0 < radius g ρ/3).trans_le hn
  have h₂ : radius g ρ ≤ 3*‖z‖ := by linarith only [hn]
  have h₃ := mul_le_mul_of_nonneg_right h₂ h₁.le
  refine ⟨above h.radius_pos he,?_,?_⟩
  · have hu := mul_le_mul_of_nonneg_left (Complex.im_le_norm z) h.radius_pos.le
    rw [Bent.height_eq,curvature,Bent.gap_eq]
    linarith only [hu,h₃,sq_pos_of_pos h₁]
  rw [Bent.gap_eq]
  have hu := mul_le_mul_of_nonneg_left (Complex.re_le_norm z) (mul_pos h.aperture h.radius_pos).le
  have hv := mul_le_mul_of_nonneg_right h.small (mul_pos h.radius_pos h₁).le
  linarith only [hu,hv,h₃,sq_pos_of_pos h₁]

theorem near_small (h : Controls g β b ρ)
    (hn : ‖back (anchor g) z‖ < radius g ρ/3) : ‖z‖ ≤ 1/2 := by
  have ht := (back_divisor h.anchor_norm).1
  have hh : ‖bend (anchor g)‖ ≤ 1/4 := by
    change ‖anchor g / divisor (anchor g)‖ ≤ _
    rw [norm_div,div_le_iff₀ (by linarith only [ht] : 0 < ‖divisor (anchor g)‖)]
    linarith only [ht,h.anchor_norm]
  rw [back,norm_mul,Circle.norm_coe,one_mul] at hn
  linarith only [hn,h.radius_bounds.2,hh,norm_le_norm_sub_add z (bend (anchor g))]

theorem near_pull (hs : ‖z‖ ≤ 1/2) :
    ‖unbend z‖ ≤ 1 ∧ bend (unbend z) = z := by
  have hh := (neg_le_abs _).trans ((Complex.abs_im_le_norm z).trans hs)
  refine ⟨?_,(Bent.inverse_right (by linarith only [hh] : -3 < z.im)).2⟩
  have hc := norm_sub_norm_le (1:ℂ) (Complex.I*z/3)
  rw [norm_one,norm_div,norm_mul,Complex.norm_I,one_mul,show ‖(3:ℂ)‖ = 3 by norm_num] at hc
  rw [unbend,norm_div,div_le_iff₀ (by linarith only [hc,hs] : 0 < ‖1-Complex.I*z/3‖)]
  linarith only [hc,hs]

theorem near_relates (g : Bend) (hu : ‖u‖ ≤ 1) :
    Relates (backScale (anchor g)) (backCoeff (anchor g)) (g.rev u)
      (back (anchor g) (bend u)) := by
  have hi : (anchor g-g.rev u).im < 3 := by
    rw [anchor_sub,Layout.rev_rev]
    linarith only [hu,Complex.im_le_norm u]
  have he := back_relates ((BackPlace.anchor_im g).trans_lt (by norm_num)) hi
  rwa [anchor_sub,Layout.rev_rev] at he

theorem near_rev (h : Controls g β b ρ) (hu : ‖u‖ ≤ 1)
    (hn : ‖back (anchor g) (bend u)‖ < radius g ρ/3) : ‖g.rev u‖ < ρ/2 := by
  have hr : radius g ρ ≤ 5*ρ/4 := by
    have hd := (back_denom h.anchor_norm h.pos.le (h.reserve.2.trans (by norm_num))).1
    rw [radius,backRadius,div_le_iff₀ (by linarith only [hd])]
    linarith only [mul_le_mul_of_nonneg_left hd h.pos.le]
  let w := back (anchor g) (bend u)
  let D := backScale (anchor g)
  let c := backCoeff (anchor g)
  have h₁ : ‖w‖ * D < 11*ρ/24 := by
    have he : D ≤ 11/10 := (backScale_bounds h.anchor_norm).2
    linarith only [hn,hr,mul_le_mul_of_nonneg_left he (norm_nonneg w)]
  have h₂ : ‖w‖ * ‖c‖ ≤ 1/100 := by
    have he : ‖c‖ ≤ 1/2 := backCoeff_bound h.anchor_norm
    linarith only [hn,h.radius_bounds.2,mul_le_mul_of_nonneg_left he (norm_nonneg w)]
  have he : w * ((D:ℂ)+c*(g.rev u)) = g.rev u := near_relates g hu
  have hh := mul_le_mul_of_nonneg_left (norm_add_le (D:ℂ) (c*(g.rev u))) (norm_nonneg w)
  rw [← norm_mul,he,Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ D from (backScale_pos h.anchor_norm).le),norm_mul] at hh
  linarith only [hh,h₁,mul_le_mul_of_nonneg_right h₂ (norm_nonneg (g.rev u)),h.pos]

end UniqueCFT.Entropy.Repair.Warp
end

