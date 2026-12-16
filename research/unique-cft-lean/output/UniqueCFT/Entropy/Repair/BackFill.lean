module

public import UniqueCFT.Entropy.Repair.BackCover
public import UniqueCFT.Entropy.Repair.Back
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The inverse image of the entire lower gap fits in the retained
patch. The correction to the normal coordinate exceeds one third of
the squared distance, enough for the disk of radius seven quarters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.BackPlace

open Set Metric Geometry.RepairArc Sweep.Anchor Sweep.Splice

variable {g : Bend} {β b ρ d : ℝ} {w z : ℂ} {V : Set ℂ}

theorem map_inj (hz : (anchor g-z).im < 3) (hw : (anchor g-w).im < 3)
    (he : map g z = map g w) : z = w := by
  have h : (anchor g-z)/divisor (anchor g-z) = (anchor g-w)/divisor (anchor g-w) :=
    (back_isometry (anchor g)).injective he
  rw [div_eq_div_iff (divisor_ne hz) (divisor_ne hw),divisor,divisor] at h
  linear_combination -h

theorem apron_height (hw : w ∈ Inward.apron 10000 d) :
    20000*w.im < ‖w‖^2 := by
  have he : (10000:ℝ) < dist w (-pole 10000) := not_le.mp (mt mem_closedBall.mpr hw.2)
  have hh := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 10000) dist_nonneg).mpr he
  rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.neg_re,Complex.neg_im,pole] at hh
  rw [Complex.sq_norm,Complex.normSq_apply]
  dsimp only at hh
  linarith only [hh]

namespace Controls

variable (h : Controls g β b ρ)
include h

theorem base : Inward.disk (radius g ρ) ⊆ plate g ρ := by
  have he := back_ball h.anchor_norm h.pos h.reserve.2
  rw [image_image,image_image] at he
  change ball (pole (backRadius (anchor g) ρ)) (backRadius (anchor g) ρ) ⊆ _
  rw [← he]
  exact image_mono (subset_union_right.trans subset_union_left)

theorem plate_height (hz : z ∈ g.filled ρ ∪ patch g) : (anchor g-z).im < 3 := by
  rcases hz with (hz|hz)|hz
  · exact h.box_height hz.1
  · rw [Complex.sub_im]
    linarith only [(pole_below hz).2.1,h.reserve.2,anchor_im g]
  exact h.box_height (patch_box g hz)

theorem disjoint : Disjoint (active g) (plate g ρ) := by
  apply disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
  have hh := map_inj (h.plate_height hw) (h.box_height (g.active_box hz.1)) he
  subst w
  exact hz.2 (hw.resolve_left (disjoint_left.mp h.reserve_disk.near hz.1))

theorem patch_inside (hc : Relates (backScale (anchor g)) (backCoeff (anchor g)) z w)
    (hw : w ∈ Inward.apron 10000 d) :
    z ∈ ball (pole (7/4)) (7/4) := by
  have hd := backScale_pos h.anchor_norm
  have hp := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hc.regular hd))
  have hi := mul_lt_mul_of_pos_right (apron_height hw) hp
  rw [mul_assoc,hc.imag,hc.norm] at hi
  rw [back_edge (by norm_num),edge]
  apply lt_of_mul_lt_mul_left _ hd.le
  have hn := sq_nonneg ‖z‖
  linarith only [hi,hn,mul_le_mul_of_nonneg_right (backScale_bounds h.anchor_norm).2 hn,
    mul_le_mul_of_nonneg_right (backCoeff_im (anchor_im g)) hn]

theorem apron_subset (hd : d ≤ g.d/100) :
    Inward.apron 10000 d ⊆ map g '' patch g := by
  intro w hw
  let D := backScale (anchor g)
  let c := backCoeff (anchor g)
  have hD := backScale_pos h.anchor_norm
  have hn : ‖w‖ < d := mem_ball_zero_iff.mp hw.1
  have hf : 1/2 ≤ ‖1-c*w‖ := by
    have ht := norm_sub_norm_le (1:ℂ) (c*w)
    rw [norm_one,norm_mul] at ht
    have he : ‖c‖ ≤ 1 := (backCoeff_bound h.anchor_norm).trans (by norm_num)
    linarith only [ht,mul_le_of_le_one_left (norm_nonneg w) he,hn,hd,h.depth,h.angle_small]
  have hp : 1-c*w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hf)
  let z := (D:ℂ)*w/(1-c*w)
  have hz : ‖z‖ < g.d/2 := by
    unfold z
    rw [norm_div,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ D from hD.le),div_lt_iff₀ (norm_pos_iff.mpr hp)]
    have hu : D ≤ 11/10 := (backScale_bounds h.anchor_norm).2
    linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg w),hn,hd,
      mul_le_mul_of_nonneg_left hf g.radius.le,g.radius]
  have hc : Relates D c z w := by
    have he : z * (1-c*w) = (D:ℂ)*w := div_mul_cancel₀ _ hp
    unfold Relates
    linear_combination -he
  have ht : z ∈ patch g := ⟨mem_ball_zero_iff.mpr hz,h.patch_inside hc hw⟩
  have hr : Relates D c z (map g z) := h.relates (patch_box g ht)
  exact ⟨z,ht,mul_right_cancel₀ (hc.regular hD)
    (Eq.trans (show map g z * ((D:ℂ)+c*z) = z from hr)
      (show w * ((D:ℂ)+c*z) = z from hc).symm)⟩

theorem fill (hd : d ≤ g.d/100) :
    (stream (radius g ρ) b ∪ wake (radius g ρ) b) ∩ Inward.apron 10000 d ⊆ plate g ρ :=
  inter_subset_right.trans ((h.apron_subset hd).trans (image_mono subset_union_right))

theorem place (hd : 0 < d) (hs : d ≤ g.d/100)
    (hv : V ⊆ wake (radius g ρ) b ∪ Inward.rim (radius g ρ))
    (ho : Disjoint V (plate g ρ)) :
    Inward.Place (radius g ρ) b 10000 d (active g) (plate g ρ) V :=
  ⟨h.radius_pos,h.aperture,h.small,by norm_num,hd,h.base,h.fill hs,h.active_subset,hv,
    h.cover,h.disjoint,ho⟩

end Controls
end UniqueCFT.Entropy.Repair.BackPlace
end
