module

public import UniqueCFT.Lattice.Loop.Splice.Inward.Inside
import Mathlib.Tactic.Linarith

/-! At the inward contact the entire small apron is filled, up to
the original disk rim. Its upper arc has radius at least that of
the supporting disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice.Inward.Track

open Anchor Set Metric Geometry.Collar.Chart

variable (p : Track) {z : ℂ}

theorem apron_above (hz : z ∈ apron p.s p.d) :
    2*p.s*z.im < z.re^2+z.im^2 := by
  have he : p.s < dist z (-pole p.s) := lt_of_not_ge (mt mem_closedBall.mpr hz.2)
  have hd := pow_lt_pow_left₀ he (p.rad.trans_le p.upper).le (by decide : (2:ℕ) ≠ 0)
  linarith only [upper_sq z p.s,hd]

theorem apron_pocket (hz : z ∈ apron p.s p.d) (hr : p.r < dist z (pole p.r)) :
    z ∈ p.pocket := by
  have hn : ‖z‖ < p.d := mem_ball_zero_iff.mp hz.1
  have hx := (Complex.abs_re_le_norm z).trans_lt hn
  have hy := (Complex.abs_im_le_norm z).trans_lt hn
  have hs : p.s < dist z (-pole p.s) := lt_of_not_ge (mt mem_closedBall.mpr hz.2)
  have h₁ := lower_dist z p.r (by linarith only [(abs_lt.mp hy).1,p.local_width,p.width,p.depth])
  have h₂ := upper_dist z p.s (by linarith only [(abs_lt.mp hy).2,p.local_width,p.width,p.depth,p.upper])
  have h₃ : |z.im| < |z.re| :=
    abs_lt.mpr ⟨by linarith only [h₁,hr],by linarith only [h₂,hs]⟩
  have h₄ := above p.rad hr
  have h₅ : height p.r (z-pole p.r) < curvature * Geometry.Collar.Chart.gap p.r (z-pole p.r) := by
    rw [shifted_height,shifted_gap]
    have h₆ := p.apron_above hz
    have h₇ : 2*p.r*z.im < z.re^2+z.im^2 := by
      rcases le_total 0 z.im with h|h
      · linarith only [h₆,mul_le_mul_of_nonneg_right p.upper h]
      have he := (abs_nonneg _).trans_lt h₃
      have hp := sq_pos_of_pos he
      rw [sq_abs] at hp
      linarith only [hp,mul_nonpos_of_nonneg_of_nonpos p.rad.le h,sq_nonneg z.im]
    unfold curvature
    linarith only [h₇,sq_nonneg z.re,sq_nonneg z.im]
  rcases lt_or_ge 0 z.re with h|h
  · refine .inl ⟨h₄,h₅,?_⟩
    rw [shifted_gap,Complex.sub_re,show (pole p.r).re = 0 from rfl,sub_zero]
    rw [abs_of_pos h] at hx h₃
    have he := pow_le_pow_left₀ (abs_nonneg _) h₃.le 2
    rw [sq_abs] at he
    linarith only [he,mul_lt_mul_of_pos_right hx h,
      mul_le_mul_of_nonneg_right p.local_width h.le,mul_pos p.depth h]
  refine .inr (trail_mem ⟨h₄,h₅,?_⟩ ?_)
  · rw [shifted_gap]
    rw [abs_of_nonpos h] at h₃
    have he : z.re < 0 := by linarith only [h₃,abs_nonneg z.im]
    linarith only [mul_neg_of_pos_of_neg p.length he,sq_nonneg z.re,sq_nonneg z.im]
  rw [← dist_eq_norm]
  linarith only [h₁,(abs_lt.mp hy).2,hx,p.local_width,p.width,p.outer,p.depth]

theorem apron_center (hz : z ∈ apron p.s p.d) (hn : z ∉ rim p.r) :
    z ∈ p.center := by
  rcases lt_or_gt_of_ne (show dist z (pole p.r) ≠ p.r from mt mem_sphere.mpr hn) with he|he
  · exact .inl (mem_ball.mpr he)
  exact .inr ⟨p.apron_pocket hz he,hz⟩

end UniqueCFT.Entropy.Sweep.Splice.Inward.Track
end
