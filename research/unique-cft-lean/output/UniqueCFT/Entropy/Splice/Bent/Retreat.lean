module

public import UniqueCFT.Entropy.Splice.Bent.Cone
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sufficient condition on the old exterior. The margin from
five radii to four absorbs the change of the distant cutoff.
No avoidance of the pole by the old exterior is necessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Anchor Set Metric Geometry.Collar.Chart
open Geometry.RepairArc Geometry.RepairRadius

variable {g g₀ : Bend} {z : ℂ} {r b : ℝ}

theorem refuge_mono (hd : g₀.d ≤ g.d) (ht : g.T ≤ g₀.T) :
    refuge g r b ⊆ refuge g₀ r b := by
  rintro z (⟨hw,hr⟩|hz)
  · refine Or.inl ⟨hw,?_⟩
    rcases hr with hx|⟨hx,hc⟩|hy
    · exact Or.inl (by linarith only [hx,hd])
    · exact Or.inr (Or.inl ⟨hx,translated_cap.mpr
        (pole_mono g.total (translated_cap.mp hc) ht)⟩)
    · exact Or.inr (Or.inr hy)
  exact Or.inr hz

namespace Bent

theorem bottom (hr : 0 < r) (hd : divisor z ≠ 0) (hy : z.im < -5*r/4) :
    (bend z - pole (small r)).im < -small r/4 := by
  have hq : z.im^2 ≤ ‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    linarith only [sq_nonneg z.re]
  have ha := mul_le_mul_of_nonpos_right
    (show z.im ≤ -r by linarith only [hy,hr]) (show z.im ≤ 0 by linarith only [hy,hr])
  have hi : (bend z).im < -5 * small r / 4 := by
    rw [← mul_lt_mul_iff_left₀ (weight_pos hd),
      ← mul_lt_mul_iff_left₀ (show 0 < 1+2*r/3 by positivity),imag hd]
    rw [show -5 * small r / 4 * weight z * (1 + 2*r/3) =
      -5 * (small r * (1 + 2*r/3)) / 4 * weight z by ring,
      small_id hr,weight_formula]
    linarith only [ha,hq,hy,sq_nonneg ‖z‖,mul_nonneg hr.le (sq_nonneg ‖z‖)]
  simp only [Complex.sub_im,pole]
  linarith only [hi]

private theorem distant_height (hr : 0 < r) (hl : r ≤ 1/1000)
    (hy : -5*r/4 ≤ z.im) (hz : 5*r < ‖z-pole r‖) :
    15*r^2 * weight z < height r (z-pole r) := by
  have hu : 24*r^2 < height r (z-pole r) := by
    rw [height_norm]
    linarith only [(sq_lt_sq₀ (by positivity) (norm_nonneg _)).mpr hz]
  have ht : 0 < height r (z-pole r) := lt_of_le_of_lt (by positivity) hu
  have hs := pow_le_pow_left₀ hr.le hl 2
  have hd : weight z ≤ 6/5 + height r (z-pole r) := by
    rw [weight_formula,height_eq]
    linarith only [hy,hl,mul_le_mul_of_nonneg_left hy hr.le,hs,sq_nonneg ‖z‖]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd (show 0 ≤ 15*r^2 by positivity))
  linarith only [hu,ht,mul_le_mul_of_nonneg_right hs ht.le,sq_nonneg r]

theorem distant (hr : 0 < r) (hl : r ≤ 1/1000) (hd : divisor z ≠ 0)
    (hy : -5*r/4 ≤ z.im) (hz : 5*r < ‖z-pole r‖) :
    4*small r < ‖bend z - pole (small r)‖ := by
  have hc := distant_height hr hl hy hz
  have ht : 0 < 1+2*r/3 := by positivity
  have hh : 15*(small r)^2 < height (small r) (bend z-pole (small r)) := by
    rw [← mul_lt_mul_iff_left₀ (weight_pos hd),← mul_lt_mul_iff_left₀ ht,
      ← mul_lt_mul_iff_left₀ ht,right_height hr hd,
      show 15*small r^2 * weight z * (1+2*r/3) * (1+2*r/3) =
        15*(small r * (1+2*r/3))^2 * weight z by ring,small_id hr]
    exact hc.trans_le (le_mul_of_one_le_right
      (lt_of_le_of_lt (by have := weight_pos hd; positivity) hc).le
      (by linarith only [hr]))
  rw [height_norm] at hh
  rw [← sq_lt_sq₀ (mul_nonneg (by norm_num) (pos hr).le) (norm_nonneg _)]
  linarith only [hh]

theorem small_left (hT : 4 ≤ g.T) (hd : divisor z ≠ 0) (hq : 0 < ‖z‖^2)
    (hx : z.re < -g.d/8) : bend z - pole r ∈ retreat g r := by
  rcases le_or_gt z.im (‖z‖^2/6) with hy|hy
  · exact Or.inr (Or.inl ⟨left hd (by linarith only [hx,g.radius]),(deep_cap hT hd hq hy).2⟩)
  apply Or.inl
  simp only [Complex.sub_re,pole,sub_zero]
  rw [← mul_lt_mul_iff_left₀ (weight_pos hd),real hd]
  have hw : weight z ≤ 1 := by rw [weight_formula]; linarith only [hy]
  exact hx.trans_le (by
    simpa only [mul_one] using mul_le_mul_of_nonpos_left hw
      (show -g.d/8 ≤ 0 by linarith only [g.radius]))

theorem pole_exception (hr : 0 < r) (hd : divisor z = 0) :
    bend z ∈ Metric.sphere (pole (small r)) (small r) := by
  have he : bend z = 0 := by change z/divisor z = 0; rw [hd,div_zero]
  rw [he,mem_sphere,← sq_eq_sq₀ dist_nonneg (pos hr).le,← sub_eq_zero,pole_dist]
  simp

end Bent

theorem bent_refuge (hT : 4 ≤ g.T) (hr : 0 < r) (hl : r ≤ 1/1000) :
    bend '' bentRefuge g r b ⊆ refuge g (small r) (bentWidth r b) := by
  rintro _ ⟨z,hz,rfl⟩
  rcases hz with ⟨hw,hz⟩|he
  · by_cases hd : divisor z = 0
    · exact Or.inr (Bent.pole_exception hr hd)
    refine Or.inl ⟨Bent.wake_transfer hr hd hw,?_⟩
    have hq := gap_pos hw.1
    rw [Bent.gap_eq] at hq
    rcases hz with hx|⟨hx,hc⟩|hy|hu
    · exact Bent.small_left hT hd hq hx
    · exact Or.inr (Or.inl ⟨Bent.left hd hx,(Bent.cap_below hT (pole_below hc).2.2).2⟩)
    · exact Or.inr (Or.inr (Or.inl (Bent.bottom hr hd hy)))
    · exact Or.inr (Or.inr ((lt_or_ge z.im (-5*r/4)).imp
        (Bent.bottom hr hd) (fun hy => Bent.distant hr hl hd hy hu)))
  exact Or.inr (Bent.sphere hr he)

end UniqueCFT.Entropy.Sweep.Splice
end
