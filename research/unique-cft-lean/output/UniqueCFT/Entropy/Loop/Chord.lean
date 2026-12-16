module

public import UniqueCFT.Entropy.Loop.Annulus
import Mathlib.Tactic.LinearCombination

/-! A point within the moving disk at two angles, over a sweep of at
most three quarters of a turn, is also in every intermediate disk.
This is the geometric condition behind the angular mixed differences. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Metric Set

variable {d r a b θ : ℝ} {z : ℂ}

def projection (z : ℂ) (θ : ℝ) : ℝ := z.re * cos θ + z.im * sin θ

theorem distance_sq (z : ℂ) (d θ : ℝ) :
    dist z (orbit d θ) ^ 2 = ‖z‖ ^ 2 + d ^ 2 - 2 * d * projection z θ := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, orbit_re, orbit_im, projection]
  linear_combination d ^ 2 * sin_sq_add_cos_sq θ

theorem chord_sq (hd : 0 < d) (a b : ℝ) :
    dist (orbit d a) (orbit d b) ^ 2 = 2 * d ^ 2 * (1 - cos (b - a)) := by
  rw [distance_sq, orbit_norm hd, projection, orbit_re, orbit_im, cos_sub]
  ring

theorem Gap.close (h : Gap d r) (hu : b - a ≤ π + π / 2)
    (ha : dist z (orbit d a) < r) (hb : dist z (orbit d b) < r) :
    b - a < π / 2 := by
  have ht : dist (orbit d a) (orbit d b) < 2 * r := by
    linarith [dist_triangle_left (orbit d a) (orbit d b) z, dist_comm z (orbit d a)]
  have hs := (sq_lt_sq₀ dist_nonneg (mul_pos two_pos h.pos).le).mpr ht
  rw [chord_sq h.large] at hs
  by_contra! hn
  have hc := cos_nonpos_of_pi_div_two_le_of_le hn hu
  linarith only [hs, h.spaced, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hc]

theorem Gap.near_iff (h : Gap d r) :
    dist z (orbit d θ) < r ↔ ‖z‖ ^ 2 + d ^ 2 - r ^ 2 < 2 * d * projection z θ := by
  rw [← sq_lt_sq₀ dist_nonneg h.pos.le, distance_sq]
  constructor <;> intro hh <;> linarith

private theorem interpolate (z : ℂ) (d a θ b : ℝ) :
    sin (b - a) * (2 * d * projection z θ) =
      sin (b - θ) * (2 * d * projection z a) + sin (θ - a) * (2 * d * projection z b) := by
  simp only [sin_sub, projection]
  ring

private theorem weights (ha : a < θ) (hb : θ < b) (hc : b - a < π / 2) :
    0 < sin (b - θ) ∧ 0 < sin (θ - a) ∧ 0 < sin (b - a) ∧
      sin (b - a) ≤ sin (b - θ) + sin (θ - a) := by
  have h₁ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr hb) (by linarith [pi_pos])
  have h₂ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr ha) (by linarith [pi_pos])
  have h₃ := sin_pos_of_pos_of_lt_pi (sub_pos.mpr (ha.trans hb)) (by linarith [pi_pos])
  refine ⟨h₁, h₂, h₃, ?_⟩
  rw [show b - a = (b - θ) + (θ - a) by ring, sin_add]
  exact add_le_add (mul_le_of_le_one_right h₁.le (cos_le_one _))
    (mul_le_of_le_one_left h₂.le (cos_le_one _))

/-- Convexity of the hit interval for the sweep of a fixed point. -/
theorem Gap.intermediate (h : Gap d r) (hu : b - a ≤ π + π / 2)
    (ha : dist z (orbit d a) < r) (hb : dist z (orbit d b) < r)
    (hθ : θ ∈ Icc a b) : dist z (orbit d θ) < r := by
  rcases hθ.1.eq_or_lt with h₁ | h₁
  · rwa [← h₁]
  rcases hθ.2.eq_or_lt with h₂ | h₂
  · rwa [h₂]
  obtain ⟨hp, hq, hs, hw⟩ := weights h₁ h₂ (h.close hu ha hb)
  have hz : 0 ≤ ‖z‖ ^ 2 + d ^ 2 - r ^ 2 := by
    linarith only [sq_nonneg ‖z‖, h.spaced, sq_nonneg d]
  rw [h.near_iff, ← mul_lt_mul_iff_right₀ hs, interpolate]
  apply (mul_le_mul_of_nonneg_right hw hz).trans_lt
  rw [add_mul]
  exact add_lt_add (mul_lt_mul_of_pos_left (h.near_iff.mp ha) hp)
    (mul_lt_mul_of_pos_left (h.near_iff.mp hb) hq)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
