module

public import UniqueCFT.Entropy.Repair.BackPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The transformed plate is covered by the short and long sides of
the model disk. On the exposed part of the original box the squared
distance to the anchor is at most twice the squared abscissa. This
also absorbs the horizontal error of the fractional coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.BackPlace.Controls

open Set Metric Geometry.RepairArc Sweep.Anchor Sweep.Splice Geometry.Collar.Chart

variable {g : Bend} {β b ρ : ℝ} {z : ℂ} (h : Controls g β b ρ)
include h

theorem exposed_size (hz : z ∈ g.box)
    (he : radius g ρ < dist (map g z) (pole (radius g ρ))) :
    ‖z‖^2 ≤ 2*z.re^2 := by
  have hh : ρ ≤ dist z (pole ρ) :=
    le_of_not_gt fun ht => he.not_gt ((h.inside hz).mpr ht)
  have hy : -z.im ≤ ρ := by
    linarith only [hz.2.2.1,h.depth,h.angle_small,h.reserve.1]
  have hf := mul_le_mul_of_nonneg_right hy (neg_nonneg.mpr hz.2.2.2.le)
  rw [Complex.sq_norm,Complex.normSq_apply]
  linarith only [hf,pole_dist z ρ,pow_le_pow_left₀ h.pos.le hh 2]

theorem denom_pos (hz : z ∈ g.box) :
    0 < ‖(backScale (anchor g):ℂ) + backCoeff (anchor g)*z‖^2 :=
  sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ((h.relates hz).regular (backScale_pos h.anchor_norm)))

theorem capacity (hz : z ∈ g.box)
    (he : radius g ρ < dist (map g z) (pole (radius g ρ))) :
    height (radius g ρ) (map g z-pole (radius g ρ)) <
      curvature*gap (radius g ρ) (map g z-pole (radius g ρ)) := by
  have hh := gap_pos (above h.radius_pos he)
  rw [shifted_gap] at hh
  have hu : (map g z).im ≤ ‖map g z‖^2 := by
    apply le_of_mul_le_mul_right _ (h.denom_pos hz)
    rw [(h.relates hz).imag,(h.relates hz).norm]
    have hi := (abs_le.mp ((Complex.abs_im_le_norm _).trans
      (backCoeff_bound h.anchor_norm))).1
    linarith only [mul_nonpos_of_nonneg_of_nonpos (backScale_pos h.anchor_norm).le hz.2.2.2.le,
      mul_le_mul_of_nonneg_right hi (sq_nonneg ‖z‖),sq_nonneg ‖z‖]
  rw [Complex.sq_norm,Complex.normSq_apply] at hu
  rw [shifted_height,shifted_gap,curvature]
  linarith only [hh,mul_le_mul_of_nonneg_left hu h.radius_pos.le,
    mul_le_mul_of_nonneg_right h.radius_bounds.2 hh.le]

theorem front (hz : z ∈ g.box) (hx : 0 < z.re)
    (he : radius g ρ < dist (map g z) (pole (radius g ρ))) :
    map g z ∈ stream (radius g ρ) b := by
  have hw : z.re ≤ 25*β := (Complex.re_le_norm _).trans (h.small_box hz)
  have hk : ‖z‖^2 ≤ 50*β*z.re := by
    linarith only [h.exposed_size hz he,mul_le_mul_of_nonneg_right hw hx.le]
  have hv : z.re/2 ≤ backScale (anchor g)*z.re + (backCoeff (anchor g)).re*‖z‖^2 := by
    have hi := (abs_le.mp ((Complex.abs_re_le_norm _).trans
      (backCoeff_bound h.anchor_norm))).1
    linarith only [mul_le_mul_of_nonneg_right (backScale_one (anchor_im g)) hx.le,
      mul_le_mul_of_nonneg_right hi (sq_nonneg ‖z‖),hk,
      mul_le_mul_of_nonneg_right h.angle_small hx.le,hx]
  refine ⟨above h.radius_pos he,h.capacity hz he,?_⟩
  rw [shifted_gap,Complex.sub_re,pole,sub_zero,
    show (map g z).re^2+(map g z).im^2 = ‖map g z‖^2 by
      rw [Complex.sq_norm,Complex.normSq_apply]; ring]
  apply lt_of_mul_lt_mul_right _ (h.denom_pos hz).le
  rw [mul_assoc 2, mul_assoc b, mul_assoc (2*radius g ρ),
    (h.relates hz).norm,(h.relates hz).real]
  linarith only [hk,mul_le_mul_of_nonneg_left hv (mul_pos h.aperture h.radius_pos).le,
    mul_le_mul_of_nonneg_right h.radius_scale hx.le,mul_pos h.angle hx]

theorem rear (hz : z ∈ g.box) (hx : z.re ≤ 0)
    (he : radius g ρ < dist (map g z) (pole (radius g ρ))) :
    map g z ∈ wake (radius g ρ) b := by
  have hi : (map g z).re ≤ 0 := by
    apply le_of_mul_le_mul_right _ (h.denom_pos hz)
    rw [zero_mul,(h.relates hz).real]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (backScale_pos h.anchor_norm).le hx)
      (mul_nonpos_of_nonpos_of_nonneg (backCoeff_re (show 0 ≤ (anchor g).re from g.wide.le))
        (sq_nonneg _))
  have ht := above h.radius_pos he
  exact ⟨ht,h.capacity hz he,lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos zero_le_two
    (mul_nonpos_of_nonneg_of_nonpos h.aperture.le (mul_nonpos_of_nonneg_of_nonpos
      (mul_pos two_pos h.radius_pos).le hi))) (gap_pos ht)⟩

theorem active_subset : active g ⊆ stream (radius g ρ) b ∪ Inward.rim (radius g ρ) := by
  rintro _ ⟨z,hz,rfl⟩
  have hb := g.active_box hz.1
  have he : radius g ρ ≤ dist (map g z) (pole (radius g ρ)) :=
    le_of_not_gt fun ht => disjoint_left.mp h.reserve_disk.near hz.1 (.inr ((h.inside hb).mp ht))
  exact he.eq_or_lt.elim (fun he => .inr he.symm) (fun he => .inl (h.front hb hz.1.1.1.1 he))

theorem cover : plate g ρ ⊆ stream (radius g ρ) b ∪ wake (radius g ρ) b ∪
    Inward.disk (radius g ρ) ∪ Inward.rim (radius g ρ) := by
  rintro _ ⟨z,hz,rfl⟩
  rcases lt_trichotomy (dist (map g z) (pole (radius g ρ))) (radius g ρ) with he|he|he
  · exact .inl (.inr he)
  · exact .inr he
  have hb : z ∈ g.box := by
    rcases hz with (hz|hz)|hz
    · exact hz.1
    · have hu : (anchor g-z).im < 3 := by
        rw [Complex.sub_im]
        linarith only [(pole_below hz).2.1,h.reserve.2,anchor_im g]
      have hh := back_inside h.anchor_norm h.pos (h.reserve.2.trans (by norm_num)) hu
      rw [edge_dist,edge_dist,sub_neg,sub_neg] at hh
      exact False.elim (((sq_lt_sq₀ dist_nonneg h.radius_pos.le).mp
        (hh.mpr ((sq_lt_sq₀ dist_nonneg h.pos.le).mpr hz))).not_ge he.le)
    exact patch_box g hz
  exact .inl (.inl ((lt_or_ge 0 z.re).imp
    (fun hx => h.front hb hx he) (fun hx => h.rear hb hx he)))

end UniqueCFT.Entropy.Repair.BackPlace.Controls
end
