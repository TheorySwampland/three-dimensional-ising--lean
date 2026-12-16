module

public import UniqueCFT.Geometry.Sector.Transfer.InvertProfile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The transformed perturbation vanishes on one side of the new
vertex. On the other side the minimum agrees with the original
parabola. The sign of the original panel covers both orientations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer.Panel

open Wedge
variable (p : Panel)

theorem inverseQ_lower (r : ℝ) : p.inverseC ≤ p.inverseQ r := by
  rw [p.inverseQ_eq]
  exact (Fits.roof p.inverseT_pos _ _).lower r

theorem inversePair_lower (r : ℝ) : p.inverseC ≤ p.inversePair r :=
  le_min (p.inverseQ_lower r) (p.inverseQ_lower (-r))

theorem inverseChange_nonneg (r : ℝ) : 0 ≤ p.inverseChange r :=
  mul_nonneg p.ht.le (sq_nonneg _)

theorem inverseChange_le (r : ℝ) : p.inverseChange r ≤ p.t := by
  exact mul_le_of_le_one_right p.ht.le
    (pow_le_one₀ (le_max_left ..) (max_le zero_le_one (min_le_right ..)))

theorem inverseZ_pos : 0 < p.s * p.inverseZ := by
  rw [p.inverseZ_eq]
  exact div_pos (mul_pos p.ht p.hm) p.inverseT_pos

theorem inverseZ_lt : p.m * (p.s * p.inverseZ) < 1 := by
  rw [p.inverseZ_eq, ← mul_div_assoc, div_lt_one p.inverseT_pos, inverseT]
  linarith only [p.hc]

theorem inverseChange_left {r : ℝ} (hr : p.s * (r - p.inverseZ) ≤ 0) :
    p.inverseChange r = 0 := by
  rw [mul_sub] at hr
  exact p.inverseChange_zero ((mul_le_mul_of_nonneg_left
    (sub_nonpos.mp hr) p.hm.le).trans p.inverseZ_lt.le)

theorem inversePair_right {r : ℝ} (hr : 0 ≤ p.s * (r - p.inverseZ)) :
    p.inversePair r = p.inverseQ r := by
  rw [mul_sub] at hr
  have h : 0 < p.s*r := p.inverseZ_pos.trans_le (sub_nonneg.mp hr)
  have hp := mul_pos (mul_pos p.ht p.hm) h
  rw [inversePair, Pi.inf_apply]
  apply min_eq_left
  rw [inverseR, inverseQ, inverseQ, neg_sq, mul_neg]
  linarith only [hp]

private theorem inverse_floor {r : ℝ} (hr : 1 < p.m * (p.s*r)) :
    p.inverseC ≤ p.c * r^2 := by
  have hm := pow_le_pow_left₀ zero_le_one hr.le 2
  rw [one_pow, mul_pow, mul_pow, p.sq, one_mul] at hm
  have ht : p.t ≤ p.inverseT * r^2 := by
    rw [inverseT, add_mul, mul_assoc]
    exact (le_mul_of_one_le_right p.ht.le hm).trans
      (le_add_of_nonneg_left (mul_nonneg p.hc.le (sq_nonneg _)))
  rw [inverseC, div_le_iff₀ p.inverseT_pos, mul_assoc, mul_comm (r^2)]
  exact mul_le_mul_of_nonneg_left ht p.hc.le

theorem inversePair_change_lower (r : ℝ) :
    p.inverseC ≤ (p.inversePair - p.inverseChange) r := by
  rcases le_or_gt (p.m * (p.s*r)) 1 with h|h
  · rw [Pi.sub_apply, p.inverseChange_zero h, sub_zero]
    exact p.inversePair_lower r
  have hr : r ≠ 0 := by rintro rfl; norm_num at h
  rw [(p.inversePair_frame.sub p.inverseChange_frame).eq _ hr]
  exact (p.inverse_floor h).trans ((mul_comm _ _).le.trans
    (mul_le_mul_of_nonneg_left (p.lower_change p.tent_le_pair _) (sq_nonneg _)))

theorem inverse_corners :
    EitherCorners p.inverseC p.inverseT p.inverseZ (p.inversePair - p.inverseChange)
      (p.inverseQ - p.inverseChange) p.inversePair p.inverseQ := by
  have hl : p.inversePair ≤ p.inverseQ := inf_le_left
  have hu : p.inverseQ ≤ parabola p.inverseT p.inverseZ p.inverseC := p.inverseQ_eq.le
  have h₁ : Fits p.inverseC p.inverseT p.inverseZ (p.inversePair - p.inverseChange) :=
    ⟨(p.inversePair_frame.sub p.inverseChange_frame).target, p.inversePair_change_lower,
      fun r => (sub_le_self _ (p.inverseChange_nonneg r)).trans ((hl.trans hu) r)⟩
  have h₂ : Fits p.inverseC p.inverseT p.inverseZ (p.inverseQ - p.inverseChange) :=
    ⟨(p.inverseQ_frame.sub p.inverseChange_frame).target, fun r =>
      (p.inversePair_change_lower r).trans (sub_le_sub (hl r) le_rfl),
      fun r => (sub_le_self _ (p.inverseChange_nonneg r)).trans (hu r)⟩
  apply either_of_sign p.hs h₁ h₂
    ⟨p.inversePair_frame.target, p.inversePair_lower, hl.trans hu⟩
    ⟨p.inverseQ_frame.target, p.inverseQ_lower, hu⟩
  · intro r hr
    simp only [Pi.sub_apply, p.inverseChange_left hr, sub_zero, and_self]
  · intro r hr
    simp only [Pi.sub_apply, p.inversePair_right hr, and_self]

end UniqueCFT.Geometry.Sector.Transfer.Panel
end
