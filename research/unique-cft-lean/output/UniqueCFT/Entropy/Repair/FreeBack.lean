module

public import UniqueCFT.Entropy.Repair.FreeLocal
import Mathlib.Tactic.Linarith

/-! At the reversed endpoint the real part of the denominator
coefficient has the favorable sign. The small imaginary correction
is absorbed by the quadratic margin in the original chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Metric Sweep Sweep.Anchor Sweep.Splice Geometry.RepairArc
open Geometry.Collar.Chart Geometry.RepairRadius
open BackPlace (anchor radius Controls)

variable {g : Bend} {β b ρ : ℝ} {z u v : ℂ}

private theorem normal_bound (h : Controls g β b ρ) (hg : Guard g ρ b)
    (hz : v ∈ Splice.free g ρ) (hx : v.re ≤ 0) :
    2*radius g ρ*(backScale (anchor g)*v.im - (backCoeff (anchor g)).im*‖v‖^2) ≤
      4*10^7 * ‖v‖^2 := by
  have hr : radius g ρ ≤ 2*ρ :=
    (backRadius_bounds h.anchor_norm h.pos (h.reserve.2.trans (by norm_num))).2
  have ht : 2*radius g ρ * backScale (anchor g) ≤ 6*ρ := by
    linarith only [hr,h.pos,mul_le_mul_of_nonneg_left
      (backScale_bounds h.anchor_norm).2 h.radius_pos.le]
  have hh : 2*radius g ρ * backScale (anchor g) * v.im ≤ 3*10^7 * ‖v‖^2 := by
    rcases le_total v.im 0 with hy|hy
    · exact (mul_nonpos_of_nonneg_of_nonpos
        (mul_pos (mul_pos two_pos h.radius_pos) (backScale_pos h.anchor_norm)).le hy).trans
        (by positivity)
    linarith only [free_margin hg hz hx,mul_le_mul_of_nonneg_right ht hy]
  have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans
    (backCoeff_bound h.anchor_norm))).1
  have he : -1 ≤ 2*radius g ρ*(backCoeff (anchor g)).im := by
    linarith only [mul_le_mul_of_nonneg_left hi h.radius_pos.le,h.radius_bounds.2]
  linarith only [hh,mul_le_mul_of_nonneg_right he (sq_nonneg ‖v‖),sq_nonneg ‖v‖]

theorem on_back (h : Controls g β b ρ) (hg : Guard g ρ b)
    (hz : v ∈ Splice.free g ρ) (hx : v.re ≤ 0)
    (he : radius g ρ < dist z (pole (radius g ρ)))
    (hc : Relates (backScale (anchor g)) (backCoeff (anchor g)) v z) :
    z ∈ wake (radius g ρ) b := by
  have hd := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hc.regular (backScale_pos h.anchor_norm)))
  have hi : z.re ≤ 0 := by
    apply le_of_mul_le_mul_right _ hd
    rw [zero_mul,hc.real]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (backScale_pos h.anchor_norm).le hx)
      (mul_nonpos_of_nonpos_of_nonneg (backCoeff_re (show 0 ≤ (anchor g).re from g.wide.le))
        (sq_nonneg _))
  have ht := above h.radius_pos he
  refine ⟨ht,?_,lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonneg_of_nonpos h.aperture.le (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos two_pos h.radius_pos).le hi))) (gap_pos ht)⟩
  have hp := gap_pos ht
  rw [Bent.gap_eq] at hp
  have hv := mul_pos hp hd
  rw [hc.norm] at hv
  apply lt_of_mul_lt_mul_right _ hd.le
  rw [Bent.height_eq,Bent.gap_eq,curvature,add_mul,mul_assoc (2*radius g ρ),
    mul_assoc (10^8:ℝ),hc.norm,hc.imag]
  linarith only [normal_bound h hg hz hx,hv]

end UniqueCFT.Entropy.Repair.Warp
end

